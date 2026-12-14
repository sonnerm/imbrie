import imbrie.IntervalGradedRowSlope
import imbrie.IntervalGradedFloorColumn

/-! # The floor price of the interval-graded run without a column hypothesis

`HoleSlope.columnV` supplies the column bound (V) on every path. On the path
that flips the mask sites of a test in increasing order no site repeats, so
every site is a good pivot (`injective_good`). The one-gap window law
(`gapWindow`) and the floor price at a root (`law_floor_at_root`) follow from
`FloorColumn.gapWindow_of_columnV` and `Floor.law_floor_at_root`.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction MeasureTheory
open BoundedMBL.Multiscale (Region)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
open Floor FloorColumn GraphPivotReservation GraphReadWindowColumn Column
attribute [local instance] Classical.propDecidable

/-- On a path without repeated sites every site is once visited and not
overloaded, for any kernel and any nonnegative threshold. -/
theorem injective_good {n : ℕ} (v : Fin n → ℤ) (inj : Function.Injective v)
    (W : ℤ → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) (j : Fin n) :
    v j ∈ onceVisited v \ overloadedWith v W C K := by
  have one (i : Fin n) : mult v (v i) = 1 := by
    apply card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext l
    simp [inj.eq_iff]
  have once : v j ∈ onceVisited v :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), one j⟩
  refine mem_sdiff.mpr ⟨once, fun hover => ?_⟩
  have zero : excessWith v W (v j) = 0 := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp [excessAt, one i]
  have lt := (mem_filter.mp hover).2
  rw [zero] at lt
  have : (0:ℝ) ≤ K*C := mul_nonneg (Nat.cast_nonneg K) hC
  linarith

variable {L : ℕ}

/-- **One-gap window law on the interval-graded pass event**, with
`η = 198·15t/(1−15t)` and `t = 22·readBase·√ε`. -/
theorem gapWindow (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100) :
    GapWindow P γ ε o L N K
      (198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))) := by
  have T0 : 0 ≤ readBase*(22*Real.sqrt ε) := mul_nonneg (zero_le_one.trans readBase_one_le)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  have C0 : 0 ≤ 15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))) :=
    div_nonneg (by positivity) (by linarith)
  apply gapWindow_of_columnV P γ ε o L N K he coupling (mul_nonneg (by norm_num) C0)
    (GraphFloorResponse.column_lt_two room)
  intro i acc s
  let a := (family L N K).flip i
  have pos : 0 < (maskSites a).card := by
    apply card_pos.mpr
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply acc.2
    funext y
    by_contra ne
    have mem : y ∈ maskSites a := mem_filter.mpr ⟨mem_univ _, ne⟩
    rw [h] at mem
    exact absurd mem (notMem_empty _)
  let v := fun j : Fin (maskSites a).card => o + ((sites a j).val : ℤ)
  have inj : Function.Injective v := by
    intro j l h
    apply sites_injective a
    apply Fin.ext
    have := add_left_cancel h
    exact_mod_cast this
  exact ⟨_, ⟨0,pos⟩, injective_good v inj _ C0 32 ⟨0,pos⟩,
    columnV γ o ε L N K _ (sites a) (fun j => walk a s j.val) he small room⟩

/-- **Floor price at a root, unconditional.** The probability that the run
passes through rotation `K` and some test of rotation `K+1` anchored at `z`
has a gap below its floor `ε^degree` at some spin row. -/
theorem law_floor_at_root (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ) (z : Fin L)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    (count : 2^7*KeyCount.keyBase*ε < 1) :
    let F := family L N K
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε K ∧ ∃ i : F.Label, KeyCount.anchor L N K i = z ∧
      accepted F.toFamily (cut (K+1)) i ∧ ∃ s,
        |gap (snapshot γ ω o L N physical K).energy (F.flip i) s| < ε^(F.degree i)} ≤
      ENNReal.ofReal ((2^7*KeyCount.keyBase*ε)^(cut K)/(1-2^7*KeyCount.keyBase*ε)) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) :=
  Floor.law_floor_at_root P γ ε o L N K z (gapWindow P γ ε o L N K he small coupling room)
    he.le (GraphFloorResponse.column_lt_two room) count

end ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
