import imbrie.ext.anderson.weak_box.SpatialContraction
import imbrie.ext.anderson.weak_box.BoxConvolution
import imbrie.ext.anderson.weak_box.Contraction

/-! Uniform two-step contraction for the actual box transfer operator. -/
namespace AndersonTransfer

noncomputable def boxTransfer (W E : ℝ) (hW : 0 < W) : ComplexL2 →L[ℂ] ComplexL2 :=
  reciprocalIsometry.toLinearIsometry.toContinuousLinearMap.comp (Box.box W E hW)

theorem boxTransfer_apply (W E : ℝ) (hW : 0 < W) (f : ComplexL2) :
    boxTransfer W E hW f = reciprocalIsometry (Box.box W E hW f) := rfl

noncomputable def boxLoss (W : ℝ) : ℝ := 1 / (2048 * (⌈2/W⌉₊ : ℝ)^2)

theorem boxLoss_bounds (W : ℝ) (hW : 0 < W) :
    0 < boxLoss W ∧ boxLoss W ≤ 1/2048 := by
  have hp : 0 < ⌈2/W⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hn : (1 : ℝ) ≤ ⌈2/W⌉₊ := by exact_mod_cast hp
  unfold boxLoss
  constructor
  · positivity
  · gcongr
    nlinarith

theorem boxTransfer_norm_le (W E : ℝ) (hW : 0 < W) (f : ComplexL2) :
    ‖boxTransfer W E hW f‖ ≤ ‖f‖ := by
  rw [boxTransfer_apply, reciprocalIsometry.norm_map]
  exact Box.box_norm_le W E hW f

/-- A unit vector loses a uniform amount of squared norm in two steps. -/
theorem boxTransfer_two_unit (W E : ℝ) (hW : 0 < W) (f : ComplexL2) (hf : ‖f‖ = 1) :
    ‖boxTransfer W E hW (boxTransfer W E hW f)‖^2 ≤ 1 - boxLoss W := by
  let h := Box.box W E hW f
  let g := reciprocalIsometry h
  let z := Box.box W E hW g
  have hg : ‖g‖ = ‖h‖ := reciprocalIsometry.norm_map _
  have hh : ‖h‖ ≤ 1 := (Box.box_norm_le W E hW f).trans hf.le
  have hz : ‖z‖ ≤ ‖h‖ := (Box.box_norm_le W E hW g).trans_eq hg
  have hz2 : ‖z‖^2 ≤ ‖h‖^2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hh2 : ‖h‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg h) hh 2
  change ‖reciprocalIsometry z‖^2 ≤ _
  rw [reciprocalIsometry.norm_map]
  by_contra! hbad
  have loss_f : ‖f‖^2 - ‖h‖^2 ≤ boxLoss W := by rw [hf]; linarith
  have loss_g : ‖g‖^2 - ‖z‖^2 ≤ boxLoss W := by rw [hg]; linarith
  have hn : 0 < (⌈2/W⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (by positivity : 0 < 2/W)
  have scale : 8 * (⌈2/W⌉₊ : ℝ)^2 * boxLoss W = (1/16 : ℝ)^2 := by
    unfold boxLoss
    field_simp
    ring
  have small (v : ComplexL2) {d : ℝ} (hd : d ≤ boxLoss W)
      (hm : ‖Box.translate 2 v - v‖^2 ≤ 8 * (⌈2/W⌉₊ : ℝ)^2 * d) :
      ‖Box.translate 2 v - v‖ ≤ 1/16 := by
    have hx := hm.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq scale)
    nlinarith
  have h₁ := Spatial.local_norm_of_near_translation (Box.translate 2) (Box.translate_ae 2)
    h hh (small h loss_f (Box.box_output_shift_two W E hW f))
  have h₂ := Spatial.local_norm_of_near_translation (Box.translate 2) (Box.translate_ae 2)
    g (hg.trans_le hh) (small g loss_g (Box.box_shift_two W E hW g))
  let I := Set.Ioo (-1 : ℝ) 1
  let a := ‖Spatial.cut I measurableSet_Ioo h‖
  let b := ‖Spatial.cut I measurableSet_Ioo g‖
  have ha : a^2 ≤ (19/32 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have hb : b^2 ≤ (19/32 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have he : ‖h‖^2 = a^2 + b^2 := Spatial.reciprocal_energy_split h
  linarith [(boxLoss_bounds W hW).2]

noncomputable def boxKappa (W : ℝ) : ℝ := Real.sqrt (1 - boxLoss W)

theorem boxKappa_bounds (W : ℝ) (hW : 0 < W) : 0 < boxKappa W ∧ boxKappa W < 1 := by
  obtain ⟨ha,hb⟩ := boxLoss_bounds W hW
  exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩

/-- Uniform geometric decay of every finite iterate, for all energies and
every positive box half-width. -/
theorem boxTransfer_iterate (W E : ℝ) (hW : 0 < W) (n : ℕ) (f : ComplexL2) :
    ‖(⇑(boxTransfer W E hW))^[n] f‖ ≤ (boxKappa W)^(n/2) * ‖f‖ := by
  let T := boxTransfer W E hW
  apply iterate_norm_le T (boxKappa W) (boxKappa_bounds W hW).1.le (boxTransfer_norm_le W E hW)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c]
  have hunit : ‖c • v‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hn.ne']
  have h := boxTransfer_two_unit W E hW (c • v) hunit
  change ‖T (T (c • v))‖^2 ≤ _ at h
  rw [map_smul, map_smul, norm_smul, hc] at h
  have hbound : ‖v‖⁻¹ * ‖T (T v)‖ ≤ boxKappa W := (Real.le_sqrt_of_sq_le h)
  calc
    ‖T (T v)‖ = (‖v‖⁻¹ * ‖T (T v)‖) * ‖v‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound hn.le

end AndersonTransfer
