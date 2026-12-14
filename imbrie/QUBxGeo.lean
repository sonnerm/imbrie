import imbrie.QUBxTree
import imbrie.QUBxTreeRun

/-! # QUBxGeo · clause (d), the creation geometry of the colleagues, along upstream's run

Round QA against upstream (2026-12-07), package **QUBx**. Log: `imbrie/QU_Bx_log.md` §6.

**Paper statement.** CP2-T §5 l.430–448 (the type count (5.1) from one anchor): the colleague's
anchor lies in the word's creation interval; the colleague's booking has length `≤ C_ph C_A L` and
contains the anchor; CP2-T §5 l.423–426 (`C_A = q_+ + 2`: a colleague's paid mass is below `C_A L`).

**Proved here** (`geo_run`, `geo_runTrees`): along the rule's (ZN) run, for every colleague node
`gcons d iv x pr cs` of every word `word c … W …` of every tree (`QUBxTree.AT.Geo`):
* the anchor `x = x_g` lies in the colleague's booking `iv = I(Σ_t)` ((J2) of `WellFormed`);
* `iv ⊆ W`, the word's creation booking (by the definition of `wBook`, `ext`);
* `|iv| ≤ C_ph · mass` (the length screen W6: only accepted shells enter words);
* `mass < b_c + 2 a_c` (`P_g ≤ p_g < b_c`, at most two connectors, positive atoms below `a_c`:
  (J4) of `WellFormed`).
Hypotheses: `P.Valid`, the start's positivity, and `WellFormed` of the state before every pass (on the
canonical run: `FC.LegalRunHyp` and the unit box, through `QPFacts.run_inv`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QUBxTree QUBxTreeRun

namespace QUBxGeo

open AT

variable {L : ℕ}

theorem sitesN_mono {X : State L} {B B' : Finset (Fin X.part.n)} (h : B ⊆ B') :
    sitesN X B ⊆ sitesN X B' :=
  Finset.image_subset_image (Finset.biUnion_subset_biUnion_of_subset_left _ h)

theorem card_sitesN (X : State L) (B : Finset (Fin X.part.n)) :
    (sitesN X B).card = (X.part.phys B).card :=
  Finset.card_image_of_injective _ Fin.val_injective

theorem mem_sitesN {X : State L} {B : Finset (Fin X.part.n)} {x : Fin L}
    (h : x ∈ X.part.phys B) : (x : ℕ) ∈ sitesN X B :=
  Finset.mem_image_of_mem _ h

theorem geo_gChain {Cph : ℝ} {ub : ℕ → ℕ} {c : ℕ} {W : Finset ℕ} : ∀ l : List Gen,
    (∀ g ∈ l, g.x ∈ g.iv ∧ g.iv ⊆ W ∧ (g.iv.card : ℝ) ≤ Cph * (g.pr.mass + g.cs.mass) ∧
      g.pr.mass + g.cs.mass < ub c ∧ Geo Cph ub c W g.pr ∧ Geo Cph ub c W g.cs) →
    Geo Cph ub c W (gChain l)
  | [], _ => trivial
  | g :: gs, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h g (by simp)
    exact ⟨h1, h2, h3, h4, h5, h6, geo_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem geo_cChain {Cph : ℝ} {ub : ℕ → ℕ} {c : ℕ} {W : Finset ℕ} : ∀ l : List AT,
    (∀ y ∈ l, Geo Cph ub c W y) → Geo Cph ub c W (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), geo_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **The geometric invariant of the trees of a state.** -/
structure GoodGeo (Cph : ℝ) (ub : ℕ → ℕ) {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i c W, Geo Cph ub c W (T.ord i)
  pend : ∀ q c W, Geo Cph ub c W (T.pend q)
  atom : ∀ j c W, Geo Cph ub c W (T.atom j)

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y) {ω : Disorder} {o : ℤ}

/-- The paid mass of a shell is below `b_k + 2 a_k`. -/
theorem tGrade_lt (hP : P.Valid) (hW : J4 P Y.st) (a : Weak.AccIx P Y.st) :
    Weak.tGrade P Y.st a.1.1 a.1.2 < P.b Y.st.k + 2 * P.a Y.st.k := by
  have hsel := accIx_sel P a
  obtain ⟨hlo, hhi⟩ := mem_sel P hsel
  have hres := Weak.reset_le_grade P Y.st hP hlo
  have hconn : ∀ j ∈ a.1.2.conns, (Y.st.atom j).grade < P.a Y.st.k := by
    intro j hj
    obtain ⟨p, x, α, I0, hk⟩ := accIx_conn_pos P a hj
    have := hW.pos j p x α I0 hk
    simpa [Atom.grade, hk] using this
  have hlen := ShellIx.conns_length a.1.2
  have hsum : (a.1.2.conns.map fun j => (Y.st.atom j).grade).sum + 1 ≤ 2 * P.a Y.st.k := by
    generalize a.1.2.conns = l at hconn hlen
    match l, hconn, hlen with
    | [], _, _ => simp; have := hP.one_le_a0; have := hP.a_mono.monotone (Nat.zero_le Y.st.k); omega
    | [j], h, _ => simp; have := h j (by simp); omega
    | [j, j'], h, _ => simp; have := h j (by simp); have := h j' (by simp); omega
    | _ :: _ :: _ :: _, _, h => simp at h
  unfold Weak.tGrade
  omega

theorem gen_geo (hP : P.Valid) (hX : WellFormed P ω o Y.st) {g : ℕ → ℕ} (h : Good g Y.st.k T)
    (hG : GoodGeo P.Cph (fun c => P.b c + 2 * P.a c) T) (a : Weak.AccIx P Y.st)
    {W : Finset ℕ} (hW : sitesN Y.st (Weak.tBook Y.st a.1.1 a.1.2) ⊆ W) :
    (genOf P T a).x ∈ (genOf P T a).iv ∧ (genOf P T a).iv ⊆ W ∧
      ((genOf P T a).iv.card : ℝ) ≤ P.Cph * ((genOf P T a).pr.mass + (genOf P T a).cs.mass) ∧
      (genOf P T a).pr.mass + (genOf P T a).cs.mass < P.b Y.st.k + 2 * P.a Y.st.k ∧
      Geo P.Cph (fun c => P.b c + 2 * P.a c) Y.st.k W (genOf P T a).pr ∧
      Geo P.Cph (fun c => P.b c + 2 * P.a c) Y.st.k W (genOf P T a).cs := by
  have hm := mass_genOf P T h.mord h.matom a
  have hacc : Weak.Accepted P Y.st a.1.1 a.1.2 := (Finset.mem_filter.1 (QUBxTreeRun.accIx_mem P a).2).2
  refine ⟨?_, hW, ?_, ?_, ?_, ?_⟩
  · apply mem_sitesN
    have h1 := (hX.j2.ord a.1.1).2.1
    exact Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left h1
  · simp only [genOf] at hm ⊢
    rw [card_sitesN]
    have : ((genOf P T a).pr.mass + (genOf P T a).cs.mass : ℝ) =
        (Weak.tGrade P Y.st a.1.1 a.1.2 : ℝ) := by exact_mod_cast hm
    simp only [genOf] at this
    rw [this]
    exact hacc
  · rw [hm]; exact tGrade_lt P hP hX.j4 a
  · simp only [genOf, prinT]; split_ifs
    · trivial
    · exact hG.ord _ _ _
  · exact geo_cChain _ fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact hG.atom j _ _

theorem gens_geo (hP : P.Valid) (hX : WellFormed P ω o Y.st) {g : ℕ → ℕ} (h : Good g Y.st.k T)
    (hG : GoodGeo P.Cph (fun c => P.b c + 2 * P.a c) T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st)
    {W : Finset ℕ} (hW : ∀ k, sitesN Y.st (Weak.tBook Y.st (w k).1.1 (w k).1.2) ⊆ W) :
    Geo P.Cph (fun c => P.b c + 2 * P.a c) Y.st.k W (gensOf P T w) := by
  apply geo_gChain
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
  exact gen_geo P T hP hX h hG (w k) (hW k)

theorem tBook_sub_wBook (w : Weak.Word P Y.st) (k : Fin w.1) :
    sitesN Y.st (Weak.tBook Y.st (w.2.1.2 k).1.1 (w.2.1.2 k).1.2) ⊆
      sitesN Y.st (Weak.wBook P Y.st w) :=
  sitesN_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
    (fun i => Weak.tBook Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2) (Finset.mem_univ k))
    Finset.subset_union_right)

theorem geo_pass (hP : P.Valid) (hX : WellFormed P ω o Y.st) {g : ℕ → ℕ} (h : Good g Y.st.k T)
    (hG : GoodGeo P.Cph (fun c => P.b c + 2 * P.a c) T) :
    GoodGeo P.Cph (fun c => P.b c + 2 * P.a c) (passTrees P T) := by
  have hseed : ∀ (s : Weak.Seed P Y.st) c W, Geo P.Cph (fun c => P.b c + 2 * P.a c) c W
      (seedT P T s) := by
    rintro ⟨⟨i, κ⟩, hv⟩ c W
    cases κ
    · exact hG.ord i c W
    · exact hG.ord i c W
    · exact hG.ord i c W
    · trivial
    · exact hG.ord i c W
  have hword : ∀ (w : Weak.Word P Y.st) c W, Geo P.Cph (fun c => P.b c + 2 * P.a c) c W
      (wordT P T w) := fun w _ _ =>
    ⟨hseed _ _ _, gens_geo P T hP hX h hG w.2.1.2 (tBook_sub_wBook P w)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w) c W
    · exact hG.ord i.1 c W
    · exact hword w.1 c W
  · rintro ((q | i | w | w) | z) c W
    · exact hG.pend q c W
    · trivial
    · exact hword w.1 c W
    · refine ⟨hG.pend _ _ _, gens_geo P T hP hX h hG w.shells fun k => ?_⟩
      exact sitesN_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
        (fun i => Weak.tBook Y.st (w.shells i).1.1 (w.shells i).1.2) (Finset.mem_univ k))
        Finset.subset_union_right)
    · refine ⟨trivial, gens_geo P T hP hX h hG z.shells fun k => ?_⟩
      exact sitesN_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
        (fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2) (Finset.mem_univ k))
        Finset.subset_union_right)
  · rintro (j | i) c W
    · exact hG.atom j c W
    · exact hG.ord i.1 c W

end Pass

theorem geo_step {Cph : ℝ} {ub : ℕ → ℕ} {Z : GState L} (d : GData Z) {T : Trees Z}
    (h : GoodGeo Cph ub T) : GoodGeo Cph ub (stepTrees d T) where
  ord := by
    rintro (i | q) c W
    · exact h.ord i c W
    · exact h.pend q.1 c W
  pend q c W := h.pend q.1 c W
  atom := by
    rintro (j | τ) c W
    · exact h.atom j.1 c W
    · trivial

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg) {ω : Disorder} {o : ℤ}

/-- **(d) along the rule's (ZN) run**: if the state before every pass is well formed, every colleague
of every tree satisfies `AT.Geo` with `C_ph` and `ub c = b_c + 2 a_c`. -/
theorem geo_run (hP : P.Valid) (h0 : StartPos Y0)
    (hW : ∀ j, WellFormed P ω o (runStW P par D gate Y0 R0 j).1.st) :
    ∀ j, GoodGeo P.Cph (fun c => P.b c + 2 * P.a c) (runTreesW P par D gate Y0 R0 j) := by
  intro j
  induction j with
  | zero => exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | succ j ih =>
    have hk := runStW_clock P par D gate Y0 R0 j
    have hg := good_run P par D gate Y0 R0 hP (g := P.ashell) (fun _ => le_rfl) h0 j
    rw [← hk] at hg
    exact geo_step _ (geo_pass P (runTreesW P par D gate Y0 R0 j) hP (hW j) hg ih)

end Run

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **(d) along upstream's canonical run** (`FC.LegalRunHyp`, unit box). -/
theorem geo_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    GoodGeo (F.Pr γ ω).Cph (fun c => (F.Pr γ ω).b c + 2 * (F.Pr γ ω).a c) (runTrees F γ ω L j) :=
  geo_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (SH.withRq_valid F.bp h.valid)
    (startPos_canon h hω L) (o := 0) (fun j' => (QPFacts.run_inv h hω L j').1.wf) j

end Canon

end QUBxGeo
