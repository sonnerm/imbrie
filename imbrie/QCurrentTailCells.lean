import imbrie.QCurrentTailIntervals

/-!
# Actual off-path coefficient cells meeting a projected tail have zero span

This is the cell-geometric part of the passive-tail argument, expressed
in the current `AT`, `below`, `repF`, and `projC` definitions. The existing
non-repeated-cell uniqueness theorem supplies the overlap property for
incomparable positions. The actual interval suppliers then imply that
an off-path coefficient meeting the tail lies wholly in the repeated
set. The endpoint convention includes a non-repeated left endpoint and
excludes a repeated left endpoint, as required by the pinching argument.

The comparison uses the original node interval and an individual
coefficient sibling. It never treats a generator-list suffix as an
interval. This is a geometric supplier; the remaining labelled
occurrence-path induction must identify the relevant coefficient
positions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTC
  QUBxTree QUTreeCover QPBXTCCover QUPortLen

namespace QRM7.QCurrentTail

/-- The physical cell convention for a left projected tail. `b + 1`
is the right boundary of the closed interval of cells `[a,b]`. -/
def InLeftTail (O : Finset ℕ) (a b c : ℕ) : Prop :=
  ((c ∈ O ∧ projC O a < projC O c) ∨
    (c ∉ O ∧ projC O a ≤ projC O c)) ∧
      projC O c < projC O (b + 1)

/-- Intervals with only repeated overlap cannot cross the projected
interior of one another. A sibling meeting the left tail is entirely
repeated. This is the natural-number/cell form of the geometry used by
the existing abstract `TB.factT`, not an activity assumption. -/
theorem interval_tail_overlap_repeated {O A B : Finset ℕ}
    (aiv : IvN A) (biv : IvN B)
    (shared : ∀ c ∈ A, c ∈ B → c ∈ O)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B)
    (tail : InLeftTail O a b c) : B ⊆ O := by
  have cb : c ≤ b := by
    by_contra outside
    have mono := projC_mono O (show b + 1 ≤ c by omega)
    exact (not_lt_of_ge mono) tail.2
  rcases tail.1 with ⟨_, strict⟩ | ⟨unique, weak⟩
  · have ac : a < c := by
      by_contra outside
      have mono := projC_mono O (show c ≤ a by omega)
      exact (not_lt_of_ge mono) strict
    have inside : B ⊆ A := by
      intro y hy
      by_cases left : y < a
      · have equal : projC O a = projC O c :=
          projC_eq_of_between_repeated ac.le fun z az zc =>
            shared z (aiv a ha b hb z az (by omega))
              (biv y hy c hc z (by omega) zc.le)
        exact (Nat.ne_of_lt strict equal).elim
      by_cases right : b < y
      · have equal : projC O c = projC O (b + 1) :=
          projC_eq_of_between_repeated (by omega) fun z cz zb =>
            shared z (aiv a ha b hb z (by omega) (by omega))
              (biv c hc y hy z cz (by omega))
        exact (Nat.ne_of_lt tail.2 equal).elim
      exact aiv a ha b hb y (by omega) (by omega)
    exact fun y hy => shared y (inside hy) hy
  · have ac : a ≤ c := by
      by_contra outside
      have mono := projC_mono O (show c + 1 ≤ a by omega)
      rw [QRL6V2C.projC_succ O unique] at mono
      omega
    exact (unique (shared c (aiv a ha b hb c ac cb) hc)).elim

/-- At the first strict extension to the left, every overlap cell is
repeated and projects to the old left endpoint. This is the exact
overlap set required by `first_extension_zero`. -/
theorem interval_first_extension_overlap {O A B : Finset ℕ}
    (aiv : IvN A) (biv : IvN B)
    (shared : ∀ c ∈ A, c ∈ B → c ∈ O)
    {a y c : ℕ} (ha : a ∈ A) (least : ∀ x ∈ A, a ≤ x)
    (hy : y ∈ B) (extension : projC O y < projC O a)
    (ca : c ∈ A) (cb : c ∈ B) :
    c ∈ O ∧ projC O c = projC O a := by
  have ya : y < a := by
    by_contra outside
    have mono := projC_mono O (show a ≤ y by omega)
    exact (not_lt_of_ge mono) extension
  refine ⟨shared c ca cb, ?_⟩
  exact (projC_eq_of_between_repeated (least c ca) fun z az zc =>
    shared z (aiv a ha c ca z az zc.le)
      (biv y hy c cb z (by omega) zc.le)).symm

section Actual
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
  {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx}

/-- Incomparable literal tree positions share only repeated root cells.
The original source's leaf uniqueness and prefix-disjointness theorems
provide all multiplicity facts. -/
theorem incomparable_cells_repeated {p q : List ℕ}
    (pq : ¬ p <+: q) (qp : ¬ q <+: p) {c : ℕ}
    (cp : c ∈ zcells F γ L ω j i p)
    (cq : c ∈ zcells F γ L ω j i q) :
    c ∈ repF F γ L ω j i := by
  by_contra unique
  obtain ⟨l, lp, lc⟩ := Finset.mem_biUnion.mp cp
  obtain ⟨r, rq, rc⟩ := Finset.mem_biUnion.mp cq
  have same : l = r := QRL6V2C.nrep_unique unique
    (QUY1Tree.below_sub _ _ lp) (QUY1Tree.below_sub _ _ rq) lc rc
  exact Finset.disjoint_left.mp (QUY1Tree.below_disjoint _ pq qp) lp (same.symm ▸ rq)

/-- The actual off-path coefficient meeting the projected tail has
zero span. Both interval premises come from current run invariants. -/
theorem actual_tail_sibling_zero
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (unit : AJGood.UnitBox ω) {p q : List ℕ}
    (original : CoefficientAt (QPBXY.rootT F γ L ω j i) p)
    (sibling : CoefficientAt (QPBXY.rootT F γ L ω j i) q)
    (pq : ¬ p <+: q) (qp : ¬ q <+: p)
    {a b c : ℕ} (ha : a ∈ zcells F γ L ω j i p)
    (hb : b ∈ zcells F γ L ω j i p)
    (hc : c ∈ zcells F γ L ω j i q)
    (tail : InLeftTail (repF F γ L ω j i) a b c) :
    zpl F γ L ω j i q = 0 := by
  have repeated := interval_tail_overlap_repeated
    (actual_coefficient_interval legal unit original)
    (actual_coefficient_interval legal unit sibling)
    (fun d hp hq => incomparable_cells_repeated pq qp hp hq) ha hb hc tail
  change (zcells F γ L ω j i q \ repF F γ L ω j i).card = 0
  exact Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr repeated)

/-- ECoef therefore bounds an actual coefficient sibling meeting the
tail, without a separate zero-span or interval assumption. -/
theorem actual_tail_sibling_small
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (unit : AJGood.UnitBox ω)
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} {σ : SInfo L}
    (aux : ECoef F γ L ω j i t τ σ) {p q : List ℕ}
    (original : CoefficientAt (QPBXY.rootT F γ L ω j i) p)
    (sibling : CoefficientAt (QPBXY.rootT F γ L ω j i) q)
    (pq : ¬ p <+: q) (qp : ¬ q <+: p)
    {a b c : ℕ} (ha : a ∈ zcells F γ L ω j i p)
    (hb : b ∈ zcells F γ L ω j i p)
    (hc : c ∈ zcells F γ L ω j i q)
    (tail : InLeftTail (repF F γ L ω j i) a b c)
    (hull : QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ (projC (repF F γ L ω j i) c)) :
    (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ) <
      (19 / 78 : ℝ) * σ.grade := by
  exact actual_zero_coefficient_small legal unit aux sibling
    (actual_tail_sibling_zero legal unit original sibling pq qp ha hb hc tail) hc hull

end Actual

#print axioms interval_tail_overlap_repeated
#print axioms interval_first_extension_overlap
#print axioms incomparable_cells_repeated
#print axioms actual_tail_sibling_zero
#print axioms actual_tail_sibling_small

end QRM7.QCurrentTail
