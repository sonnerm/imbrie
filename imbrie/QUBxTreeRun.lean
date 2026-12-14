import imbrie.QUBxTree
import imbrie.QPFacts

/-! # QUBxTreeRun · clauses (a) and (b) for the actual trees of upstream's canonical run

Round QA against upstream (2026-12-07), package **QUBx**. Log: `imbrie/QU_Bx_log.md` §§2–3. Port of our
`QPT2TreeRun` (worktree `mblproof-i1`) onto upstream's objects; the canonical corollary reads
upstream's `QPFacts.run_inv` (`FC.LegalRunHyp`).

**Headline** (`good_run`, `good_runTrees`). Along the rule's run with the (ZN) pass `RP.gpassZ` from
any start whose grades are positive (`StartPos`, the clause (J0) of `WellFormed`), for every floor
`g ≤ a′` (`P.ashell`, the crowding floor of the shells) and every step `j`, the trees of every
ordinary record, pending record and positive atom of the state (`QUBxTree.runTreesW`) satisfy:

* **masses are grades** (`mord`, `mpend`, `matom`);
* **(a) chronology** (`AT.Chron`): every word has a creation clock `<` the current clock, and the
  seed and every colleague (principal and connectors) of a word of clock `c` have all their words at
  clocks `< c` (CP2-T §5.1's same-scale antichain, in the strong form a count needs);
* **(b) the colleague floor** (`AT.Fl`): every colleague of a word of clock `c` has mass
  `≥ a′_c ≥ g c` (CP2-T §5 l.423–428);
* **the shape of the grammar** (`AT.Sh`): leaves of mass `≥ 1`, at least one colleague per word, at
  most two connectors per colleague.

Hypotheses: `P.Valid` and `StartPos` only (no smallness, no sample condition): (a) and (b) are facts of
the pass's definition. On the canonical run (`good_runTrees`): `FC.LegalRunHyp` (fields `valid` and,
through `QPFacts.run_inv`, `GInv` at step `0`) on the unit box.

**Paper.** CP2-T §5 (l.423–428), §5.1 (l.490–502); BX 05 S7 (masses add), S11 (TAKEN there). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QUBxTree

namespace QUBxTreeRun

open AT

/-! ## Chains -/

theorem mass_gChain : ∀ l : List Gen, (gChain l).mass = (l.map fun g => g.pr.mass + g.cs.mass).sum
  | [] => rfl
  | g :: gs => by simp [gChain, AT.mass, mass_gChain gs]

theorem mass_cChain : ∀ l : List AT, (cChain l).mass = (l.map AT.mass).sum
  | [] => rfl
  | y :: ys => by simp [cChain, AT.mass, mass_cChain ys]

theorem chron_gChain {b : ℕ} : ∀ l : List Gen, (∀ g ∈ l, Chron b g.pr ∧ Chron b g.cs) →
    Chron b (gChain l)
  | [], _ => trivial
  | g :: gs, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      chron_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem chron_cChain {b : ℕ} : ∀ l : List AT, (∀ y ∈ l, Chron b y) → Chron b (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), chron_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem fl_gChain {g : ℕ → ℕ} {c : ℕ} : ∀ l : List Gen,
    (∀ x ∈ l, g c ≤ x.pr.mass + x.cs.mass ∧ Fl g c x.pr ∧ Fl g c x.cs) → Fl g c (gChain l)
  | [], _ => trivial
  | x :: xs, h => ⟨(h x (by simp)).1, (h x (by simp)).2.1, (h x (by simp)).2.2,
      fl_gChain xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem fl_cChain {g : ℕ → ℕ} {c : ℕ} : ∀ l : List AT, (∀ y ∈ l, Fl g c y) → Fl g c (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), fl_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem sh_gChain : ∀ l : List Gen, (∀ x ∈ l, Sh .coef x.pr ∧ Sh (.conns 2) x.cs) →
    Sh .gens (gChain l)
  | [], _ => trivial
  | x :: xs, h => ⟨(h x (by simp)).1, (h x (by simp)).2,
      sh_gChain xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem sh_cChain : ∀ (k : ℕ) (l : List AT), l.length ≤ k → (∀ y ∈ l, Sh .coef y) →
    Sh (.conns k) (cChain l)
  | _, [], _, _ => by simp [cChain, Sh]
  | 0, _ :: _, hl, _ => by simp at hl
  | k + 1, y :: ys, hl, h => ⟨h y (by simp),
      sh_cChain k ys (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem gChain_ne : ∀ l : List Gen, l ≠ [] → gChain l ≠ .gnil
  | [], h => absurd rfl h
  | _ :: _, _ => by simp [gChain]

/-! ## Membership facts of the pass -/

variable {L : ℕ} (P : Params)

theorem mem_sel {X : State L} {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    P.a X.k ≤ (X.ord.entry i).grade ∧ (X.ord.entry i).grade < P.b X.k := by
  unfold Weak.sel at hi
  split_ifs at hi with h
  · exact (Set.Finite.mem_toFinset h).1 hi
  · simp at hi

theorem accIx_mem {X : State L} (a : Weak.AccIx P X) :
    a.1.1 ∈ Weak.short P X ∧ a.1.2 ∈ Weak.acc P X a.1.1 := by
  have h := a.2
  simp only [Weak.accSet, Finset.mem_biUnion, Finset.mem_image] at h
  obtain ⟨i, hi, t, ht, he⟩ := h
  rw [← he]; exact ⟨hi, ht⟩

theorem accIx_sel {X : State L} (a : Weak.AccIx P X) : a.1.1 ∈ Weak.sel P X :=
  (Finset.mem_filter.1 (accIx_mem P a).1).1

theorem accIx_shells {X : State L} (a : Weak.AccIx P X) : a.1.2 ∈ Weak.shells X a.1.1 :=
  (Finset.mem_filter.1 (accIx_mem P a).2).1

theorem accIx_conn_pos {X : State L} (a : Weak.AccIx P X) {j : X.aIdx} (hj : j ∈ a.1.2.conns) :
    (X.atom j).IsPos :=
  by
    have h := PX.conns_mem (accIx_shells P a) hj
    unfold Weak.conn PV.Frame.conn State.posSet at h
    exact (Finset.mem_filter.mp h).2.1


/-! ## Masses of the new nodes -/

section Pass
variable {Y : GState L} (T : Trees Y)

theorem mass_prinT (hm : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade) (i : Y.st.ord.idx) :
    (prinT P T i).mass = Weak.reset P Y.st i := by
  unfold prinT
  split_ifs with hc
  · rfl
  · simp only [AT.mass, hm, Weak.reset_of_not_crowded P Y.st hc]

theorem mass_genOf (hm : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade)
    (ha : ∀ j, (T.atom j).mass = (Y.st.atom j).grade) (a : Weak.AccIx P Y.st) :
    (genOf P T a).pr.mass + (genOf P T a).cs.mass = Weak.tGrade P Y.st a.1.1 a.1.2 := by
  simp only [genOf, mass_prinT P T hm, mass_cChain, List.map_map, Weak.tGrade]
  congr 1
  congr 1
  apply List.map_congr_left
  intro j _
  simp [ha]

theorem mass_gensOf (hm : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade)
    (ha : ∀ j, (T.atom j).mass = (Y.st.atom j).grade) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    (gensOf P T w).mass = ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2 := by
  simp only [gensOf, mass_gChain, List.map_ofFn]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ofFn_inj.2
  funext i
  simp [Function.comp_def, mass_genOf P T hm ha]

theorem mass_seedT (hm : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade) (s : Weak.Seed P Y.st) :
    (seedT P T s).mass = (Y.st.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp [seedT, AT.mass, hm]

theorem mass_wordT (hm : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade)
    (ha : ∀ j, (T.atom j).mass = (Y.st.atom j).grade) (w : Weak.Word P Y.st) :
    (wordT P T w).mass = Weak.wGrade P Y.st w := by
  simp only [wordT, AT.mass, mass_seedT P T hm, mass_gensOf P T hm ha, Weak.wGrade]

end Pass

/-! ## The invariant -/

/-- **The invariant of the trees of a state**: masses are grades; (a) every word has a clock `< b`
and chronology holds; (b) the colleague floor `g`; the shape of the grammar (positive atoms only for
atoms: bare atoms and tables are never connectors). -/
structure Good (g : ℕ → ℕ) (b : ℕ) {Y : GState L} (T : Trees Y) : Prop where
  mord : ∀ i, (T.ord i).mass = (Y.st.ord.entry i).grade
  mpend : ∀ q, (T.pend q).mass = (Y.st.pend.entry q).grade
  matom : ∀ j, (T.atom j).mass = (Y.st.atom j).grade
  cord : ∀ i, (T.ord i).Chron b
  cpend : ∀ q, (T.pend q).Chron b
  catom : ∀ j, (T.atom j).Chron b
  ford : ∀ i c, (T.ord i).Fl g c
  fpend : ∀ q c, (T.pend q).Fl g c
  fatom : ∀ j c, (T.atom j).Fl g c
  sord : ∀ i, (T.ord i).Sh .coef
  spend : ∀ q, (T.pend q).Sh .coef
  satom : ∀ j, (Y.st.atom j).IsPos → (T.atom j).Sh .coef

section PassGood
variable {Y : GState L} (T : Trees Y) {g : ℕ → ℕ}

theorem one_le_of_sel (hP : P.Valid) {i : Y.st.ord.idx} (hi : i ∈ Weak.sel P Y.st) :
    1 ≤ (Y.st.ord.entry i).grade :=
  le_trans hP.one_le_a0 (le_trans (hP.a_mono.monotone (Nat.zero_le _)) (mem_sel P hi).1)

theorem gen_good (hP : P.Valid) (hg : g Y.st.k ≤ P.ashell Y.st.k) (h : Good g Y.st.k T)
    (a : Weak.AccIx P Y.st) :
    ((genOf P T a).pr.Chron Y.st.k ∧ (genOf P T a).cs.Chron Y.st.k) ∧
    (g Y.st.k ≤ (genOf P T a).pr.mass + (genOf P T a).cs.mass ∧
      (genOf P T a).pr.Fl g Y.st.k ∧ (genOf P T a).cs.Fl g Y.st.k) ∧
    ((genOf P T a).pr.Sh .coef ∧ (genOf P T a).cs.Sh (.conns 2)) := by
  have hsel := accIx_sel P a
  have hn := (mem_sel P hsel).1
  have hres : P.ashell Y.st.k ≤ Weak.reset P Y.st a.1.1 := Weak.ashell_le_reset' P Y.st hP hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [genOf, prinT]; split_ifs
    · trivial
    · exact h.cord _
  · exact chron_cChain _ fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact h.catom j
  · rw [mass_genOf P T h.mord h.matom]
    exact hg.trans (hres.trans (Weak.reset_le_tGrade P Y.st _ _))
  · simp only [genOf, prinT]; split_ifs
    · trivial
    · exact h.ford _ _
  · exact fl_cChain _ fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact h.fatom j _
  · simp only [genOf, prinT]; split_ifs
    · exact (hP.one_le_ashell _).trans hres
    · exact h.sord _
  · refine sh_cChain 2 _ (by simpa using ShellIx.conns_length a.1.2) fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact h.satom j (accIx_conn_pos P a hj)

theorem gens_good (hP : P.Valid) (hg : g Y.st.k ≤ P.ashell Y.st.k) (h : Good g Y.st.k T)
    {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) (hm : 1 ≤ m) :
    (gensOf P T w).Chron Y.st.k ∧ (gensOf P T w).Fl g Y.st.k ∧ (gensOf P T w).Sh .gens ∧
      gensOf P T w ≠ .gnil := by
  have hall : ∀ x ∈ (List.ofFn w).map (genOf P T), ∃ a, x = genOf P T a := by
    intro x hx; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact ⟨a, rfl⟩
  refine ⟨chron_gChain _ fun x hx => ?_, fl_gChain _ fun x hx => ?_, sh_gChain _ fun x hx => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := hall x hx; exact (gen_good P T hP hg h a).1
  · obtain ⟨a, rfl⟩ := hall x hx; exact (gen_good P T hP hg h a).2.1
  · obtain ⟨a, rfl⟩ := hall x hx; exact (gen_good P T hP hg h a).2.2
  · apply gChain_ne
    intro he
    have : (List.ofFn w).length = 0 := by simpa using congrArg List.length he
    simp at this; omega

theorem seed_good (hP : P.Valid) (h : Good g Y.st.k T) (s : Weak.Seed P Y.st) :
    (seedT P T s).Chron Y.st.k ∧ (∀ c, (seedT P T s).Fl g c) ∧ (seedT P T s).Sh .coef := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact ⟨h.cord i, h.ford i, h.sord i⟩
  · exact ⟨h.cord i, h.ford i, h.sord i⟩
  · exact ⟨h.cord i, h.ford i, h.sord i⟩
  · refine ⟨trivial, fun _ => trivial, ?_⟩
    exact one_le_of_sel P hP (Finset.mem_filter.1 hv.1).1
  · exact ⟨h.cord i, h.ford i, h.sord i⟩

theorem word_good (hP : P.Valid) (hg : g Y.st.k ≤ P.ashell Y.st.k) (h : Good g Y.st.k T)
    (w : Weak.Word P Y.st) :
    (wordT P T w).mass = Weak.wGrade P Y.st w ∧ (wordT P T w).Chron (Y.st.k + 1) ∧
      (∀ c, (wordT P T w).Fl g c) ∧ (wordT P T w).Sh .coef := by
  obtain ⟨g1, g2, g3, g4⟩ := gens_good P T hP hg h w.2.1.2 w.2.2.1
  obtain ⟨s1, s2, s3⟩ := seed_good P T hP h w.2.1.1
  exact ⟨mass_wordT P T h.mord h.matom w, ⟨Nat.lt_succ_self _, s1, g1⟩, fun _ => ⟨s2 _, g2⟩,
    ⟨s3, g3, g4⟩⟩

theorem good_pass (hP : P.Valid) (hg : g Y.st.k ≤ P.ashell Y.st.k) (h : Good g Y.st.k T) :
    Good g (Y.st.k + 1) (passTrees P T) where
  mord := by
    rintro (i | w)
    · exact h.mord i.1
    · exact (word_good P T hP hg h w.1).1
  mpend := by
    rintro ((q | i | w | w) | z)
    · exact h.mpend q
    · rfl
    · exact (word_good P T hP hg h w.1).1
    · show (T.pend w.seed).mass + (gensOf P T w.shells).mass = QWord.grade w
      rw [h.mpend, mass_gensOf P T h.mord h.matom]; rfl
    · show (Y.st.ord.entry z.seed).grade + (gensOf P T z.shells).mass = ZWord.grade z
      rw [mass_gensOf P T h.mord h.matom]; rfl
  matom := by
    rintro (j | i)
    · exact h.matom j
    · exact h.mord i.1
  cord := by
    rintro (i | w)
    · exact (h.cord i.1).mono _ (Nat.le_succ _)
    · exact (word_good P T hP hg h w.1).2.1
  cpend := by
    rintro ((q | i | w | w) | z)
    · exact (h.cpend q).mono _ (Nat.le_succ _)
    · trivial
    · exact (word_good P T hP hg h w.1).2.1
    · exact ⟨Nat.lt_succ_self _, h.cpend _, (gens_good P T hP hg h w.shells w.2.2.1).1⟩
    · exact ⟨Nat.lt_succ_self _, trivial, (gens_good P T hP hg h z.shells z.2.2.1).1⟩
  catom := by
    rintro (j | i)
    · exact (h.catom j).mono _ (Nat.le_succ _)
    · exact (h.cord i.1).mono _ (Nat.le_succ _)
  ford := by
    rintro (i | w) c
    · exact h.ford i.1 c
    · exact (word_good P T hP hg h w.1).2.2.1 c
  fpend := by
    rintro ((q | i | w | w) | z) c
    · exact h.fpend q c
    · trivial
    · exact (word_good P T hP hg h w.1).2.2.1 c
    · exact ⟨h.fpend _ _, (gens_good P T hP hg h w.shells w.2.2.1).2.1⟩
    · exact ⟨trivial, (gens_good P T hP hg h z.shells z.2.2.1).2.1⟩
  fatom := by
    rintro (j | i) c
    · exact h.fatom j c
    · exact h.ford i.1 c
  sord := by
    rintro (i | w)
    · exact h.sord i.1
    · exact (word_good P T hP hg h w.1).2.2.2
  spend := by
    rintro ((q | i | w | w) | z)
    · exact h.spend q
    · exact one_le_of_sel P hP i.2
    · exact (word_good P T hP hg h w.1).2.2.2
    · exact ⟨h.spend _, (gens_good P T hP hg h w.shells w.2.2.1).2.2⟩
    · exact ⟨one_le_of_sel P hP z.seed_sel, (gens_good P T hP hg h z.shells z.2.2.1).2.2⟩
  satom := by
    rintro (j | i) hj
    · exact h.satom j hj
    · exact h.sord i.1

end PassGood

/-! ## The step, the start, the run -/

theorem good_step {g : ℕ → ℕ} {b : ℕ} {Z : GState L} (d : GData Z) {T : Trees Z} (h : Good g b T) :
    Good g b (stepTrees d T) where
  mord := by
    rintro (i | q)
    · exact h.mord i
    · exact h.mpend q.1
  mpend q := h.mpend q.1
  matom := by
    rintro (j | τ)
    · exact h.matom j.1
    · rfl
  cord := by
    rintro (i | q)
    · exact h.cord i
    · exact h.cpend q.1
  cpend q := h.cpend q.1
  catom := by
    rintro (j | τ)
    · exact h.catom j.1
    · trivial
  ford := by
    rintro (i | q) c
    · exact h.ford i c
    · exact h.fpend q.1 c
  fpend q c := h.fpend q.1 c
  fatom := by
    rintro (j | τ) c
    · exact h.fatom j.1 c
    · trivial
  sord := by
    rintro (i | q)
    · exact h.sord i
    · exact h.spend q.1
  spend q := h.spend q.1
  satom := by
    rintro (j | τ) hj
    · exact h.satom j.1 hj
    · obtain ⟨p, x, α, I0, hk⟩ := hj
      exact absurd hk (by simp [GData.out, GData.outSt, StrongData.out])

/-- The grades of the start are positive (the clause (J0) of `WellFormed`). -/
structure StartPos (Y0 : GState L) : Prop where
  ord : ∀ i, 1 ≤ (Y0.st.ord.entry i).grade
  pend : ∀ q, 1 ≤ (Y0.st.pend.entry q).grade
  pos : ∀ j, (Y0.st.atom j).IsPos → 1 ≤ (Y0.st.atom j).grade

theorem good_start {g : ℕ → ℕ} (Y0 : GState L) (h0 : StartPos Y0) (b : ℕ) :
    Good g b (startTrees Y0) where
  mord _ := rfl
  mpend _ := rfl
  matom _ := rfl
  cord _ := trivial
  cpend _ := trivial
  catom _ := trivial
  ford _ _ := trivial
  fpend _ _ := trivial
  fatom _ _ := trivial
  sord i := h0.ord i
  spend q := h0.pend q
  satom j hj := h0.pos j hj

section Run
variable (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L) (R0 : PP.Reg)

/-- **The invariant along the rule's (ZN) run from any start with positive grades**, for every floor
`g ≤ a′` (`P.ashell`). Hypotheses: `P.Valid` and `StartPos Y0` only. -/
theorem good_run (hP : P.Valid) {g : ℕ → ℕ} (hg : ∀ k, g k ≤ P.ashell k) (h0 : StartPos Y0) :
    ∀ j, Good g (Y0.st.k + j) (runTreesW P par D gate Y0 R0 j) := by
  intro j
  induction j with
  | zero => exact good_start Y0 h0 _
  | succ j ih =>
    have hk := runStW_clock P par D gate Y0 R0 j
    have ih' : Good g (runStW P par D gate Y0 R0 j).1.st.k (runTreesW P par D gate Y0 R0 j) := by
      rw [hk]; exact ih
    have := good_pass P (runTreesW P par D gate Y0 R0 j) hP (hg _) ih'
    rw [hk] at this
    exact good_step _ this

end Run


/-! ## The canonical run -/

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The start of the canonical run has positive grades on the unit box (`GInv` at step `0`, from
upstream's `QPFacts.run_inv`). -/
theorem startPos_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) :
    StartPos (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)) := by
  have hG := (QPFacts.run_inv h hω L 0).1
  have hJ := hG.wf.j0
  exact ⟨fun i => (hJ.ord i).2.1, fun q => (hJ.pend q).2.1,
    fun j ⟨p, x, α, I0, hk⟩ => by
      have := (hJ.pos j p x α I0 hk).1
      simpa [Atom.grade, hk] using this⟩

/-- **(a), (b), masses and shape along upstream's canonical run** (`QPRun.RuleFam.runAt`, PX clock
`j + 1`): the trees of the state after `j` steps satisfy `Good a′ (j + 1)`. Hypotheses:
`FC.LegalRunHyp` and the unit box. -/
theorem good_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    Good (F.Pr γ ω).ashell (j + 1) (runTrees F γ ω L j) := by
  have := good_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (SH.withRq_valid F.bp h.valid)
    (fun _ => le_rfl) (startPos_canon h hω L) j
  have hk : (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.k = 1 := rfl
  rw [hk, Nat.add_comm] at this
  exact this

end Canon

end QUBxTreeRun
