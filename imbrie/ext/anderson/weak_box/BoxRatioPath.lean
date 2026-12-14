import imbrie.ext.anderson.weak_box.BoxAveraging
import imbrie.ext.anderson.weak_box.DirichletRiccati
import imbrie.ext.anderson.weak_box.SiteBlocks

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace AndersonTransfer
open Anderson

/-- Exterior sites to the left of x, ordered from the left edge to x. -/
def leftSegment {L : ℕ} (w : Fin L → ℝ) (x : Fin L) (i : Fin x.val) : ℝ :=
  fromEnd w (i.val+1)

/-- Exterior sites to the right of y, ordered from the right edge to y. -/
def rightExterior {L : ℕ} (w : Fin L → ℝ) (y : Fin L) (i : Fin y.rev.val) : ℝ :=
  fromEnd (w ∘ Fin.rev) (i.val+1)

/-- The sites from y back to x+1, including y and excluding x. -/
def gapSegment {L : ℕ} (w : Fin L → ℝ) (x y : Fin L) (i : Fin (y.val-x.val)) : ℝ :=
  fromEnd (w ∘ Fin.rev) ((y.rev.val+i.val)+1)

/-- The conditional kernel's three potential vectors are precisely the projections
of the site permutation used to split the finite product law. -/
theorem split_segments {L : ℕ} (x y : Fin L) (w : Fin L → ℝ) :
    Sites.split x y w = (w x, leftSegment w x, rightExterior w y, gapSegment w x y) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · funext i
    have h := i.isLt.trans x.isLt
    simp [Sites.split,Sites.siteIndex,leftSegment,fromEnd,h]
  · apply Prod.ext
    · funext i
      have h := i.isLt.trans y.rev.isLt
      simp [Sites.split,Sites.siteIndex,rightExterior,fromEnd,h]
    · funext i
      have hi := i.isLt
      have hy := y.isLt
      have h : y.rev.val+i.val < L := by simp only [Fin.val_rev]; omega
      simp only [Fin.val_rev] at h
      simp [Sites.split,Sites.siteIndex,gapSegment,fromEnd,h]

theorem measurable_leftSegment {L : ℕ} (x : Fin L) : Measurable (fun w => leftSegment w x) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : i.val < L := i.isLt.trans x.isLt
  simpa only [leftSegment, fromEnd, dite_eq_left h] using (measurable_pi_apply (⟨i.val,h⟩ : Fin L)
    (X := fun _ : Fin L => ℝ))

theorem measurable_rightExterior {L : ℕ} (y : Fin L) : Measurable (fun w => rightExterior w y) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : i.val < L := i.isLt.trans y.rev.isLt
  simpa only [rightExterior, fromEnd, dite_eq_left h, Function.comp_apply] using
    (measurable_pi_apply (⟨i.val,h⟩ : Fin L).rev (X := fun _ : Fin L => ℝ))

theorem measurable_gapSegment {L : ℕ} (x y : Fin L) : Measurable (fun w => gapSegment w x y) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : y.rev.val+i.val < L := by
    have hi := i.isLt
    have hy := y.isLt
    simp only [Fin.val_rev]
    omega
  simpa only [gapSegment, fromEnd, dite_eq_left h, Function.comp_apply] using
    (measurable_pi_apply (⟨y.rev.val+i.val,h⟩ : Fin L).rev (X := fun _ : Fin L => ℝ))

/-- Joint measurability in all site potentials and in the energy of the integrand
on the right of the one-site conditional estimate. -/
theorem measurable_box_path_kernel {L : ℕ} (x y : Fin L) (W : ℝ) :
    Measurable (fun z : (Fin L → ℝ) × ℝ =>
      ratioPath z.2 (fun t => (boxDensity W (z.2 -
        plainRatio z.2 x.val (leftSegment z.1 x) 0 - t) : ℝ≥0∞))
        (y.val-x.val) (gapSegment z.1 x y)
        (plainRatio z.2 y.rev.val (rightExterior z.1 y) 0)) := by
  have hleft : Measurable (fun z : (Fin L → ℝ) × ℝ =>
      plainRatio z.2 x.val (leftSegment z.1 x) 0) :=
    (measurable_plainRatio x.val).comp
      (measurable_snd.prodMk (((measurable_leftSegment x).comp measurable_fst).prodMk measurable_const))
  have hright : Measurable (fun z : (Fin L → ℝ) × ℝ =>
      plainRatio z.2 y.rev.val (rightExterior z.1 y) 0) :=
    (measurable_plainRatio y.rev.val).comp
      (measurable_snd.prodMk (((measurable_rightExterior y).comp measurable_fst).prodMk measurable_const))
  apply measurable_parametric_ratioPath _ _ measurable_snd _
    _ _ _ ((measurable_gapSegment x y).comp measurable_fst) hright
  exact measurable_coe_nnreal_ennreal.comp ((measurable_boxDensity W).comp
    (((measurable_snd.comp measurable_fst).sub (hleft.comp measurable_fst)).sub measurable_snd))

/-- The exact repository box law at the anchor produces a conditional correlator estimate
with independent exterior inputs and the weighted Riccati path from y to x+1. -/
theorem repository_box_ratioPath {L : ℕ} (w : Fin L → ℝ) (x y : Fin L) (hxy : x ≤ y)
    (W : ℝ) (hw : ∀ j, j ≠ x → |w j| ≤ W) :
    (∫⁻ v, ENNReal.ofReal (eigenfunctionCorrelator (Function.update w x v) x y) ∂boxLaw W) ≤
       ∫⁻ E in Set.Icc (-(W+2)) (W+2),
         ratioPath E (fun t => (boxDensity W (E -
           plainRatio E x.val (leftSegment w x) 0 - t) : ℝ≥0∞))
           (y.val-x.val) (gapSegment w x y)
           (plainRatio E y.rev.val (rightExterior w y) 0) := by
  have counts : y.rev.val+(y.val-x.val) = x.rev.val := by
    simp only [Fin.val_rev]
    have h := Fin.le_iff_val_le_val.mp hxy
    have := x.isLt
    have := y.isLt
    omega
  have heq := ae_shooting_eq_ratioPath (fun i => fromEnd w (i+1))
    (fun i => fromEnd (w ∘ Fin.rev) (i+1)) x.val y.rev.val (y.val-x.val)
    (fun z => (boxDensity W z : ℝ≥0∞))
  apply (repository_box_conditional w x y hxy W hw).trans
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := Set.Icc (-(W+2)) (W+2)) heq] with E hE
  rw [counts] at hE
  exact hE

end AndersonTransfer
