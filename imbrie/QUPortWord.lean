import imbrie.QUPortLen
import imbrie.QPRun
import imbrie.QUBxTree
import imbrie.QUBxTreeRun

/-! # QUPortWord · the creation booking of every word of the actual trees: `|W| ≤ B₀ p` (Lemma N)

Round QA against upstream (2026-12-07), package **QUPort** (log `imbrie/QU_PORT_log.md`).

**Paper statement** (CP2-T §2, (2.1): "every opaque leaf and every word of mass `p` has a creation
interval of length at most `B₀ p`"; BX S10). A frontier stop of the expansion (red, interior, covered,
dense; upstream's MONO cuts at the notes of ledger items) is a terminal at a word, not only at an
opaque leaf; its ports are read off its creation interval exactly as for a leaf
(`QUPortPack.leafMass_le` applies to any `(mass, interval)` with `LeafOK`).

**Proved here** for the actual trees of upstream's canonical run (`QUBxTree.runTrees`): every word node
`word c sk iv x seed gens` of every tree (`GoodWord`) has a creation booking `iv` (sites, at its
creation clock) that is a nonempty interval with `|iv| ≤ B₀ · mass`, the same `B₀ = QUPortLen.B0` as
the leaves. The three word kinds of the pass:
* PX words (ordinary and `R`-words): `W = Σ_seed ∪ ⋃ Σ_t`, a booking (`WeakB.nest_supp`), `≤ 10 s p`
  cells (`|Σ_seed| ≤ 10 s p_g`: booking or base; `|Σ_t| ≤ s p_t`), `p ≥ p_g ≥ a_{k+1}`;
* `q`-words: `ext_q ∪ ⋃ Σ_t`, `≤ 10 s p` cells ((P3) and `RegBound` of the pending seed), and
  `p ≥ p_t ≥ a′ ≥ β′ a_{k+1}` (at least one shell);
* (ZN) words: `B_g ∪ ⋃ Σ_t`, `≤ 10 s p` cells, `p ≥ p_g ≥ a_{k+1}`.
Then Lemma N in the form `QUPortLen.leafOK_of_booking` (from `PP.A3_U`). Hypotheses: `FC.LegalRunHyp`
and the unit box (`word_runTrees`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUBxTree QUBxTreeRun QUPortLen

namespace QUPortWord

open AT

/-- **Every word of the tree has a bounded creation booking** (the mass of a word node is the mass of
its seed and colleagues). -/
def WordLen (B : ℝ) : AT → Prop
  | leaf .. => True
  | word _ _ iv _ s g => LeafOK B (s.mass + g.mass) iv ∧ WordLen B s ∧ WordLen B g
  | gnil => True
  | gcons _ _ _ p cs r => WordLen B p ∧ WordLen B cs ∧ WordLen B r
  | cnil => True
  | ccons y r => WordLen B y ∧ WordLen B r
  | split _ y => WordLen B y

/-- The invariant of the trees of a state. -/
structure GoodWord (B : ℝ) {L : ℕ} {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, WordLen B (T.ord i)
  pend : ∀ q, WordLen B (T.pend q)
  atom : ∀ j, (Y.st.atom j).IsPos → WordLen B (T.atom j)

variable {L : ℕ}

theorem word_gChain {B : ℝ} : ∀ l : List Gen, (∀ g ∈ l, WordLen B g.pr ∧ WordLen B g.cs) →
    WordLen B (gChain l)
  | [], _ => trivial
  | g :: gs, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      word_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem word_cChain {B : ℝ} : ∀ l : List AT, (∀ y ∈ l, WordLen B y) → WordLen B (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), word_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ## The pass -/

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y) (B : ℝ)

/-- **The facts of one clock that the new words need.** -/
structure WordPass : Prop where
  word : ∀ w : Weak.Word P Y.st,
    LeafOK B (Weak.wGrade P Y.st w) (sitesN Y.st (Weak.wBook P Y.st w))
  qword : ∀ w : QWord P Y.st, LeafOK B w.grade (sitesN Y.st w.ext)
  zword : ∀ z : ZWord P Y.st, LeafOK B z.grade (sitesN Y.st z.ext)

variable {P T B}

theorem word_genOf (h : GoodWord B T) (a : Weak.AccIx P Y.st) :
    WordLen B (genOf P T a).pr ∧ WordLen B (genOf P T a).cs := by
  refine ⟨?_, ?_⟩
  · show WordLen B (prinT P T a.1.1)
    unfold prinT
    split_ifs
    · trivial
    · exact h.ord _
  · exact word_cChain _ fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact h.atom j (accIx_conn_pos P a hj)

theorem word_gensOf (h : GoodWord B T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    WordLen B (gensOf P T w) := by
  apply word_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact word_genOf h a

theorem word_seedT (h : GoodWord B T) (s : Weak.Seed P Y.st) : WordLen B (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · trivial
  · exact h.ord i

theorem word_wordT {g : ℕ → ℕ} {b : ℕ} (hG : Good g b T) (h : GoodWord B T)
    (hp : WordPass P B (Y := Y)) (w : Weak.Word P Y.st) : WordLen B (wordT P T w) := by
  refine ⟨?_, word_seedT h _, word_gensOf h _⟩
  have hm := mass_wordT P T hG.mord hG.matom w
  have e : (wordT P T w).mass = (seedT P T w.2.1.1).mass + (gensOf P T w.2.1.2).mass := rfl
  rw [← e, hm]
  exact hp.word w

/-- **The invariant through the weak pass.** -/
theorem word_pass {g : ℕ → ℕ} {b : ℕ} (hG : Good g b T) (h : GoodWord B T)
    (hp : WordPass P B (Y := Y)) : GoodWord B (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact word_wordT hG h hp w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · trivial
    · exact word_wordT hG h hp w.1
    · refine ⟨?_, h.pend _, word_gensOf h _⟩
      have e : (T.pend w.seed).mass + (gensOf P T w.shells).mass = QWord.grade w := by
        rw [hG.mpend, mass_gensOf P T hG.mord hG.matom]; rfl
      rw [e]
      exact hp.qword w
    · refine ⟨?_, trivial, word_gensOf h _⟩
      have e : (Y.st.ord.entry z.seed).grade + (gensOf P T z.shells).mass = ZWord.grade z := by
        rw [mass_gensOf P T hG.mord hG.matom]; rfl
      show LeafOK B ((Y.st.ord.entry z.seed).grade + (gensOf P T z.shells).mass) _
      rw [e]
      exact hp.zword z
  atom := by
    rintro (j | i) hj
    · exact h.atom j hj
    · exact h.ord i.1

end Pass

theorem word_step {B : ℝ} {Z : GState L} (d : GData Z) {T : Trees Z} (h : GoodWord B T) :
    GoodWord B (stepTrees d T) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (j | τ) hj
    · exact h.atom j.1 hj
    · obtain ⟨p, x, α, I0, hk⟩ := hj
      exact absurd hk (by simp [GData.out, GData.outSt, StrongData.out])

/-- The start has no word. -/
theorem word_start {B : ℝ} (Y0 : GState L) : GoodWord B (startTrees Y0) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The invariant along the rule's (ZN) run.** -/
theorem word_run {B : ℝ} {g : ℕ → ℕ}
    (hG : ∀ j, Good g (runStW P par D gate Y0 R0 j).1.st.k (runTreesW P par D gate Y0 R0 j))
    (hp : ∀ j, WordPass P B (Y := (runStW P par D gate Y0 R0 j).1)) :
    ∀ j, GoodWord B (runTreesW P par D gate Y0 R0 j) := by
  intro j
  induction j with
  | zero => exact word_start Y0
  | succ j ih => exact word_step _ (word_pass (hG j) ih (hp j))

end Run

/-! ## The facts of one clock -/

section Clock
variable {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ} {Y : GState L} {R : PP.Reg}
  {k : ℕ}

/-- The seed booking of a PX word has at most `10 s p_g` cells. -/
theorem sBook_card10 (hP : P.Valid) (hX : WellFormed P ω o Y.st) (s : Weak.Seed P Y.st) :
    (Weak.sBook P Y.st s).card ≤ 10 * P.s * (Y.st.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have h3 := hX.j3.ord i
  have h10 : P.s * (Y.st.ord.entry i).grade ≤ 10 * P.s * (Y.st.ord.entry i).grade := by
    have : 10 * P.s * (Y.st.ord.entry i).grade = 10 * (P.s * (Y.st.ord.entry i).grade) := by ring
    omega
  cases κ
  · exact h3.trans h10
  · exact h3.trans h10
  · exact h3.trans h10
  · have hv' : i ∈ Weak.short P Y.st ∧ i ∈ Weak.seeds P Y.st := hv
    exact PW.base_card' P ω o hP hX i (Finset.mem_filter.1 hv'.1).1
  · have hv' : i ∈ Weak.long P Y.st ∧ i ∈ Weak.seeds P Y.st := hv
    exact PW.base_card' P ω o hP hX i (Finset.mem_filter.1 hv'.1).1

/-- A union of a seed booking and shell bookings has at most `10 s p` cells. -/
theorem union_card10 (hP : P.Valid) (hX : WellFormed P ω o Y.st) {K : Finset (Fin Y.st.part.n)}
    {p0 : ℕ} (hK : K.card ≤ 10 * P.s * p0) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    (K ∪ Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2).card ≤
      10 * P.s * (p0 + ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2) := by
  have h1 := Finset.card_union_le K (Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2)
  have h2 := PW.shellBook_card P ω o hP hX w
  have h3 : P.s * ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2 ≤
      10 * P.s * ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2 := by
    have : 10 * P.s * ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2 =
        10 * (P.s * ∑ i, Weak.tGrade P Y.st (w i).1.1 (w i).1.2) := by ring
    omega
  rw [Nat.mul_add]
  omega

/-- A shell of an accepted index has paid grade `≥ a′_k`. -/
theorem ashell_le_tGrade (hP : P.Valid) (a : Weak.AccIx P Y.st) :
    P.ashell Y.st.k ≤ Weak.tGrade P Y.st a.1.1 a.1.2 := by
  have hn := (mem_sel P (accIx_sel P a)).1
  exact (Weak.ashell_le_reset' P Y.st hP hn).trans (Weak.reset_le_tGrade P Y.st _ _)

/-- **The facts of one clock for the words** (before `Strong_k`, PX clock `k + 1`). -/
theorem wordPass_of (hP : P.Valid) (hS : Sched P par) (hX : WellFormed P ω o Y.st)
    (hpw : PendWF P Y) (hWF : PP.WFReg par k R) (hPC : PCoh Y.st R) (hk : Y.st.k = k + 1)
    {β' : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1) (hβa : β' * par.a (k + 1) ≤ (P.ashell (k + 1) : ℝ)) :
    WordPass P (B0 par β') (Y := Y) where
  word := by
    intro w
    have hn := WeakB.nest_supp P ω o hP hX w.1 w.2.1.2 (Weak.sBook P Y.st w.2.1.1)
      (Weak.sOp P Y.st w.2.1.1) (WeakB.sBook_booking hP hX _) (WeakB.sOp_supp hP hX _) w.2.2.2
    have hc := union_card10 hP hX (sBook_card10 hP hX w.2.1.1) w.2.1.2
    rw [hS.s] at hc
    have hg : P.a Y.st.k ≤ (Y.st.ord.entry w.2.1.1.1.1).grade := hX.j4.ord _
    rw [hk, hS.a] at hg
    have hgw : (Y.st.ord.entry w.2.1.1.1.1).grade ≤ Weak.wGrade P Y.st w := Nat.le_add_right _ _
    have hx : (par.a (k + 1) : ℝ) ≤ (1 / β') * Weak.wGrade P Y.st w := by
      have h1 : (par.a (k + 1) : ℝ) ≤ Weak.wGrade P Y.st w := by exact_mod_cast hg.trans hgw
      have h2 : 1 ≤ 1 / β' := by rw [le_div_iff₀ hβ0]; linarith
      have h0 : (0 : ℝ) ≤ Weak.wGrade P Y.st w := Nat.cast_nonneg _
      nlinarith
    have h := leafOK_of_booking hWF hPC _ hn.1 (c := 10 * PP.sCells) (m := Weak.wGrade P Y.st w)
      (by simpa [Weak.wBook, Weak.wGrade] using hc) hx
    refine leafOK_mono h (le_B0 par hβ0 (by simp [PP.sCells]) ?_)
    have : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    linarith
  qword := by
    intro w
    have h2 := hX.j2.pend w.seed
    have hn := WeakB.nest_supp P ω o hP hX w.1 w.shells (Y.st.pend.entry w.seed).base
      (Y.st.pend.entry w.seed).op h2.2.2.2 h2.1 w.2.2.2
    have hc := union_card10 hP hX (QUPortLen.base_card_pend hpw w.seed) w.shells
    rw [hS.s] at hc
    have hm : 1 ≤ w.1 := w.2.2.1
    have ht : P.ashell Y.st.k ≤ QWord.grade w := by
      have h0 := ashell_le_tGrade hP (w.shells ⟨0, hm⟩)
      have h1 : Weak.tGrade P Y.st (w.shells ⟨0, hm⟩).1.1 (w.shells ⟨0, hm⟩).1.2 ≤
          ∑ i, Weak.tGrade P Y.st (w.shells i).1.1 (w.shells i).1.2 :=
        Finset.single_le_sum (f := fun i => Weak.tGrade P Y.st (w.shells i).1.1 (w.shells i).1.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      unfold QWord.grade
      omega
    rw [hk] at ht
    have hx : (par.a (k + 1) : ℝ) ≤ (1 / β') * QWord.grade w := by
      have h1 : (P.ashell (k + 1) : ℝ) ≤ QWord.grade w := by exact_mod_cast ht
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ0]
      linarith
    have h := leafOK_of_booking hWF hPC _ hn.1 (c := 10 * PP.sCells) (m := QWord.grade w)
      (by simpa [QWord.ext, QWord.shellBook, QWord.grade] using hc) hx
    refine leafOK_mono h (le_B0 par hβ0 (by simp [PP.sCells]) ?_)
    have : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    linarith
  zword := by
    intro z
    have hb := WeakB.base_booking P ω o hP hX z.seed_sel
    have hn := WeakB.nest_supp P ω o hP hX z.1 z.shells (Weak.base Y.st z.seed)
      (Weak.R P Y.st z.seed) hb (WeakB.R_supp hP hX z.seed_sel) z.2.2.2
    have hc := union_card10 hP hX (PW.base_card' P ω o hP hX z.seed z.seed_sel) z.shells
    rw [hS.s] at hc
    have hg : P.a Y.st.k ≤ (Y.st.ord.entry z.seed).grade := hX.j4.ord _
    rw [hk, hS.a] at hg
    have hgz : (Y.st.ord.entry z.seed).grade ≤ ZWord.grade z := Nat.le_add_right _ _
    have hx : (par.a (k + 1) : ℝ) ≤ (1 / β') * ZWord.grade z := by
      have h1 : (par.a (k + 1) : ℝ) ≤ ZWord.grade z := by exact_mod_cast hg.trans hgz
      have h2 : 1 ≤ 1 / β' := by rw [le_div_iff₀ hβ0]; linarith
      have h0 : (0 : ℝ) ≤ ZWord.grade z := Nat.cast_nonneg _
      nlinarith
    have h := leafOK_of_booking hWF hPC _ hn.1 (c := 10 * PP.sCells) (m := ZWord.grade z)
      (by simpa [ZWord.ext, ZWord.grade] using hc) hx
    refine leafOK_mono h (le_B0 par hβ0 (by simp [PP.sCells]) ?_)
    have : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    linarith

end Clock

/-! ## The canonical run -/

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **Every word of every actual tree has a creation booking of length `≤ B₀ · mass`** (CP2-T §2,
(2.1)) along upstream's canonical run. Hypotheses: `FC.LegalRunHyp`, the unit box. -/
theorem word_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    GoodWord (B0 F.par β') (runTrees F γ ω L j) := by
  have hV : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have hS : Sched (F.Pr γ ω) F.par := ⟨h.sched.s, h.sched.a⟩
  have hk : ∀ j', (F.runAt γ ω L j').1.st.k = j' + 1 := by
    intro j'
    have := runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
      (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j'
    have h1 : (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.k = 1 := rfl
    rw [h1, Nat.add_comm] at this
    exact this
  refine word_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (g := (F.Pr γ ω).ashell)
    (fun j' => ?_) (fun j' => ?_) j
  · have := good_runTrees h hω L j'
    show Good (F.Pr γ ω).ashell (F.runAt γ ω L j').1.st.k (runTrees F γ ω L j')
    rw [hk j']
    exact this
  · obtain ⟨hG, hR, hW⟩ := QPFacts.run_inv h hω L j'
    exact wordPass_of hV hS hG.wf hG.pend hW hR.part (hk j') h.β'_pos h.β'_le (h.beta j')

end Canon

end QUPortWord
