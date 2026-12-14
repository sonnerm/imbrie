import imbrie.QRM7W9G
import imbrie.Model
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QRL6

/-!
# A coefficient frontier for the auxiliary G1/G2 split

`AT.gcons` and `AT.ccons` are list encodings.  Their suffixes need not
have interval cell sets.  Consequently, zero `plen` does not by itself
make their projected cell set a singleton.  The old `maxZ` ranges over
these positions too, so its least-cell point cannot be substituted for
an arbitrary cell of such a suffix.

This module constructs a maximal zero-span frontier among coefficient
vertices only (`leaf`, `word`, `split`).  It proves the actual prefix
antichain, coverage of every zero-span coefficient vertex, and the
existing G2 statement for the corresponding auxiliary split.  Neither
the stop oracle `zsQ₀` nor the prebirth oracle is changed.  To use the
point lemma on the canonical run, `QCurrentTailIntervals` combines the
existing leaf/word interval and node-cover invariants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QRM7.QCurrentTail

open QPBXTCCls QRL6

/-- Coefficient vertices exclude the two bookkeeping list sorts. Unary
splits preserve the coefficient sort of their child. -/
def Coefficient : QUBxTree.AT → Prop
  | .leaf .. => True
  | .word .. => True
  | .split _ y => Coefficient y
  | _ => False

def CoefficientAt (T : QUBxTree.AT) (p : List ℕ) : Prop :=
  ∃ y, QUY1Tree.sub T p = some y ∧ Coefficient y

/-- The existing expression/tree match has the coefficient sort. -/
theorem coefficient_of_tm {L : ℕ} : ∀ {y : QUBxTree.AT} {e : CEx L},
    QPBXTCLink.TM y e → Coefficient y
  | _, _, .note _ h _ _ => coefficient_of_tm h
  | _, _, .conj h => coefficient_of_tm h
  | _, _, .start => trivial
  | _, _, .table => trivial
  | _, _, .res => trivial
  | _, _, .pinch h => by have := coefficient_of_tm h; exact this
  | _, _, .offd h => by have := coefficient_of_tm h; exact this
  | _, _, .crowd _ => trivial
  | _, _, .word _ _ => trivial

/-- Every principal linked by the existing shell navigation is a
coefficient, including its crowded opaque alternative. -/
theorem coefficient_of_prinLink {L : ℕ} {pr : QUBxTree.AT} {σ : SInfo L}
    (link : QRL6V2CLink.PrinLink pr σ) : Coefficient pr := by
  obtain ⟨m, _, h⟩ := link
  rcases h with ⟨y, e, rfl, matched⟩ | ⟨ms, rfl, _⟩
  · have := coefficient_of_tm matched; exact this
  · trivial

section Family
variable (F : RuleFam) (γ : ℝ)

def maxZeroCoef (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) : Finset (List ℕ) :=
  ((QUY1Tree.lpos (QPBXY.rootT F γ L ω j i)).biUnion fun l => l.inits.toFinset).filter fun p =>
    CoefficientAt (QPBXY.rootT F γ L ω j i) p ∧
    zpl F γ L ω j i p = 0 ∧ (zcells F γ L ω j i p).Nonempty ∧
      ∀ p', p' <+: p → p' ≠ p → CoefficientAt (QPBXY.rootT F γ L ω j i) p' →
        0 < zpl F γ L ω j i p'

/-- An auxiliary split of G1/G2, not a resonance or stop oracle. -/
def ECoef : ZsO F γ := fun L ω j i _ _ σ =>
  ¬ ∃ q ∈ maxZeroCoef F γ L ω j i,
    ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) σ (pt0 F γ L ω j i q) ∧
      (σ.grade : ℝ) ≤ 78 / 19 * (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ)

variable {F γ}

theorem mem_maxZeroCoef {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {p : List ℕ} :
    p ∈ maxZeroCoef F γ L ω j i ↔
      (∃ l ∈ QUY1Tree.lpos (QPBXY.rootT F γ L ω j i), p <+: l) ∧
      CoefficientAt (QPBXY.rootT F γ L ω j i) p ∧
      zpl F γ L ω j i p = 0 ∧ (zcells F γ L ω j i p).Nonempty ∧
      ∀ p', p' <+: p → p' ≠ p → CoefficientAt (QPBXY.rootT F γ L ω j i) p' →
        0 < zpl F γ L ω j i p' := by
  unfold maxZeroCoef
  simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-- The coefficient frontier satisfies exactly the existing zero-span
family contract, so the original G4 mass budget applies unchanged. -/
theorem maxZeroCoef_zsFam {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) :
    ZsFam L ω j i (maxZeroCoef F γ L ω j i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, _⟩ := (mem_maxZeroCoef.mp hp).2.1
    exact ⟨y, hy⟩
  · intro p hp q hq different hpre
    have zero := (mem_maxZeroCoef.mp hp).2.2.1
    have positive := (mem_maxZeroCoef.mp hq).2.2.2.2 p hpre different
      (mem_maxZeroCoef.mp hp).2.1
    omega
  · intro p hp
    exact (mem_maxZeroCoef.mp hp).2.2.1

theorem zcells_prefix {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {p q : List ℕ} (hpre : p <+: q) :
    zcells F γ L ω j i q ⊆ zcells F γ L ω j i p := by
  intro c hc
  obtain ⟨l, hl, cell⟩ := Finset.mem_biUnion.mp hc
  exact Finset.mem_biUnion.mpr ⟨l, QPBXTCLink.below_mono hpre hl, cell⟩

/-- Every nonempty zero-span coefficient lies below a selected frontier
coefficient.  List suffixes are never used as its sole point owner. -/
theorem zero_coefficient_has_frontier {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {p : List ℕ}
    (coef : CoefficientAt (QPBXY.rootT F γ L ω j i) p)
    (zero : zpl F γ L ω j i p = 0) (cells : (zcells F γ L ω j i p).Nonempty) :
    ∃ q ∈ maxZeroCoef F γ L ω j i, q <+: p := by
  let feasible : ℕ → Prop := fun n => ∃ q : List ℕ, q <+: p ∧ q.length = n ∧
    CoefficientAt (QPBXY.rootT F γ L ω j i) q ∧ zpl F γ L ω j i q = 0
  have existsFeasible : ∃ n, feasible n := ⟨p.length, p, List.prefix_refl _, rfl, coef, zero⟩
  obtain ⟨q, hpre, length, qcoef, qzero⟩ := Nat.find_spec existsFeasible
  have qcells : (zcells F γ L ω j i q).Nonempty := cells.mono (zcells_prefix hpre)
  refine ⟨q, mem_maxZeroCoef.mpr ⟨?_, qcoef, qzero, qcells, ?_⟩, hpre⟩
  · obtain ⟨c, hc⟩ := qcells
    obtain ⟨l, hl, _⟩ := Finset.mem_biUnion.mp hc
    exact ⟨l, (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
  · intro q' pre different q'coef
    by_contra positive
    have q'zero : zpl F γ L ω j i q' = 0 := by omega
    have minimal : Nat.find existsFeasible ≤ q'.length :=
      Nat.find_min' existsFeasible ⟨q', pre.trans hpre, rfl, q'coef, q'zero⟩
    obtain ⟨suffix, eq⟩ := pre
    have nonempty : suffix ≠ [] := by
      intro empty
      apply different
      simpa only [empty, List.append_nil] using eq
    have strict : q'.length < q.length := by
      have len := congrArg List.length eq
      simp only [List.length_append] at len
      have pos : 0 < suffix.length := List.length_pos_iff.mpr nonempty
      omega
    omega

variable (F γ)

/-- G2 for the repaired auxiliary split, using its actual finite
coefficient frontier and the frozen point/mass interface. -/
theorem g2_ECoef (cut : CutFam F γ) (Z : ZsO F γ) :
    G2Stmt F γ cut Z (ECoef F γ) := by
  intro L ω j i t _ τ _ _
  refine ⟨maxZeroCoef F γ L ω j i, pt0 F γ L ω j i, maxZeroCoef_zsFam i, ?_, ?_⟩
  · intro q hq
    have nonempty := (mem_maxZeroCoef.mp hq).2.2.2.1
    refine ⟨(zcells F γ L ω j i q).min' nonempty, Finset.min'_mem _ _, ?_⟩
    unfold pt0
    simp only [nonempty, ↓reduceDIte]
  · intro x _ _ _ _ _ _ _ no
    obtain ⟨q, hq, hull, mass⟩ := Classical.not_not.mp no
    exact ⟨q, hq, hull, mass⟩

end Family

/-- Projection is constant along an interval of repeated cells. -/
theorem projC_eq_of_between_repeated {O : Finset ℕ} {a b : ℕ} (ordered : a ≤ b)
    (between : ∀ c, a ≤ c → c < b → c ∈ O) : projC O a = projC O b := by
  apply congrArg Finset.card
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨left, outside⟩
    exact ⟨left.trans_le ordered, outside⟩
  · rintro ⟨right, outside⟩
    refine ⟨?_, outside⟩
    by_contra left
    exact outside (between c (by omega) right)

/-- The interval condition is essential here: a disconnected set of
repeated cells can project to more than one point. -/
theorem projC_constant_on_repeated_interval {O S : Finset ℕ}
    (interval : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (repeated : S ⊆ O) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    projC O a = projC O b := by
  rcases le_total a b with ordered | ordered
  · exact projC_eq_of_between_repeated ordered fun c left right =>
      repeated (interval a ha b hb c left right.le)
  · exact (projC_eq_of_between_repeated ordered fun c left right =>
      repeated (interval b hb a ha c left right.le)).symm

/-- On any actual root-tree position whose cells form an interval,
zero span makes its least-cell point the projection of every cell. -/
theorem point_eq_of_zero_interval {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {p : List ℕ}
    (zero : zpl F γ L ω j i p = 0)
    (interval : ∀ a ∈ zcells F γ L ω j i p, ∀ b ∈ zcells F γ L ω j i p,
      ∀ c, a ≤ c → c ≤ b → c ∈ zcells F γ L ω j i p)
    {c : ℕ} (cell : c ∈ zcells F γ L ω j i p) :
    projC (repF F γ L ω j i) c = pt0 F γ L ω j i p := by
  have repeated : zcells F γ L ω j i p ⊆ repF F γ L ω j i := by
    apply Finset.sdiff_eq_empty_iff_subset.mp
    apply Finset.card_eq_zero.mp
    exact zero
  have nonempty : (zcells F γ L ω j i p).Nonempty := ⟨c, cell⟩
  unfold pt0
  simp only [nonempty, ↓reduceDIte]
  exact projC_constant_on_repeated_interval interval repeated cell (Finset.min'_mem _ _)

end QRM7.QCurrentTail
