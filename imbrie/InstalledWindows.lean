import imbrie.ScaleOne
import imbrie.ScaleJointWindow

/-! # Several clear pivots at the first repaired diagonal

All longitudinal fields outside the chosen set and both other disorder
streams are held fixed. When the chosen sites are clear at both endpoints,
the installed correction is constant along the entire tested fibre. No
intermediate configuration is required to stay clear.
-/

noncomputable section
open MBL MeasureTheory BoundedMBL.Multiscale
open ImbrieModel.ParallelRepair
open scoped Classical ENNReal
namespace ImbrieModel.Multiscale
variable {L : ℕ}

/-- Each selected coordinate belonging to the physical box is clear. -/
def clearPivots (ε : ℝ) (o : ℤ) (L : ℕ) (S : Finset ℤ) : Set ImbrieModel.Disorder :=
  {ω | ∀ j : Fin L, o + (j.val : ℤ) ∈ S → Clear (firstCollarComponents ε o L ω) j}

theorem measurable_clearPivots (ε : ℝ) (o : ℤ) (L : ℕ) (S : Finset ℤ) :
    MeasurableSet (clearPivots ε o L S) := by
  simp only [clearPivots, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurable_firstCollarComponents_property ε o L (fun B => Clear B j)

/-- Simultaneous resampling on clear pivots leaves every repaired energy
increment unchanged, for arbitrary spin labels outside and inside the pivots. -/
theorem firstInstalled_constant_on_clear_fibre (γ ε : ℝ) (o : ℤ) (S : Finset ℤ)
    (X Y : ImbrieModel.Disorder) (same : X.2 = Y.2)
    (fixed : ∀ z ∉ S, field X z = field Y z)
    (cx : X ∈ clearPivots ε o L S) (cy : Y ∈ clearPivots ε o L S) (s : Config L) :
    firstInstalledEnergy γ ε o X s - bareEnergy X o s =
      firstInstalledEnergy γ ε o Y s - bareEnergy Y o s := by
  have absent (ω : ImbrieModel.Disorder) (c : ω ∈ clearPivots ε o L S)
      (j : Fin L) (mem : o + (j.val : ℤ) ∈ S) : j ∉ firstBad ε o L ω := by
    intro bad
    obtain ⟨I,hI,hj⟩ := firstCollarComponents_cover_resonant (mem_firstBad.mp bad)
    exact c j mem I hI hj
  have bad : firstBad ε o L X = firstBad ε o L Y := by
    ext j
    by_cases mem : o + (j.val : ℤ) ∈ S
    · simp [absent X cx j mem, absent Y cy j mem]
    · simp only [mem_firstBad, SiteResonant, fixed _ mem, same]
  let C := isolated (firstBad ε o L X)
  have data (j : Fin L) (hj : j ∈ C) : BareSiteData X (o + (j.val : ℤ)) =
      BareSiteData Y (o + (j.val : ℤ)) := by
    have outside : o + (j.val : ℤ) ∉ S := fun mem => absent X cx j mem (Finset.mem_filter.mp hj).1
    simp only [BareSiteData, transverse, bond, fixed _ outside, same]
  have eq := congrArg (fun D : Op L => (D s s).re) (bareInstalled_response γ o X Y C data)
  simp only [Matrix.sub_apply, Complex.sub_re, bareDiagonal, Matrix.diagonal_apply_eq,
    Complex.ofReal_re] at eq
  unfold firstInstalledEnergy
  rw [← bad]
  change (bareInstalled γ o X C s s).re - _ = (bareInstalled γ o Y C s s).re - _
  linarith only [eq]

/-- On a clear fibre the correction vector in the joint-window estimate
is identical at the two pivot assignments, for every fixed row. -/
theorem firstInstalled_joint_correction (γ ε : ℝ) (o : ℤ) (S : Finset ℤ)
    {ι : Type*} (s u : ι → Config L) (ω : ImbrieModel.Disorder) (a b : S → ℝ)
    (ca : JointWindow.replacePivots S ω a ∈ clearPivots ε o L S)
    (cb : JointWindow.replacePivots S ω b ∈ clearPivots ε o L S) :
    JointWindow.correction (firstInstalledEnergy γ ε o) o s u (JointWindow.replacePivots S ω a) =
      JointWindow.correction (firstInstalledEnergy γ ε o) o s u (JointWindow.replacePivots S ω b) := by
  have fixed (j : ℤ) (outside : j ∉ S) :
      field (JointWindow.replacePivots S ω a) j = field (JointWindow.replacePivots S ω b) j := by
    simp [JointWindow.replacePivots, field, Function.updateFinset, outside]
  have each := firstInstalled_constant_on_clear_fibre γ ε o S
    (JointWindow.replacePivots S ω a) (JointWindow.replacePivots S ω b) rfl fixed ca cb
  funext i
  unfold JointWindow.correction
  linarith only [each (s i), each (u i)]

/-- A product of physical window widths for the common installed diagonal
at the first repaired scale. The determinant/rank condition uses only the
chosen pivot columns; spectator spins may also differ in the fixed labels.
Zero window radii are allowed. -/
theorem law_firstInstalled_rectangle (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (S : Finset ℤ)
    {ι : Type*} [Fintype ι] (s u : ι → Config L) (center radius : ι → ℝ)
    (hr : ∀ i, 0 ≤ radius i)
    (rank : Function.Surjective (BoundedMBL.PerturbedRankWindow.row (JointWindow.rows o s u S))) :
    law P (clearPivots ε o L S ∩ {ω | ∀ i,
      |(firstInstalledEnergy γ ε o ω (s i) - firstInstalledEnergy γ ε o ω (u i)) - center i|
        ≤ radius i}) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ S.card * ∏ i, ENNReal.ofReal (radius i / 2) := by
  have sec (ω : ImbrieModel.Disorder) (a b : S → ℝ)
      (ha : JointWindow.replacePivots S ω a ∈ clearPivots ε o L S)
      (hb : JointWindow.replacePivots S ω b ∈ clearPivots ε o L S) :=
    firstInstalled_joint_correction γ ε o S s u ω a b ha hb
  have bd := JointWindow.installed_rectangle P S o s u (firstInstalledEnergy γ ε o)
    (measurable_firstInstalledEnergy γ ε o) (clearPivots ε o L S) (measurable_clearPivots ε o L S)
    center radius hr (by norm_num : (0:ℝ) < 1) rank
    (fun ω a b ha hb => by rw [sec ω a b ha hb, sub_self, norm_zero, zero_mul])
  simpa only [sub_zero, div_one] using bd

end ImbrieModel.Multiscale
