import imbrie.AHMultiplier
import imbrie.QPTwoCopySecond

/-! # Two-sample estimate for the low-frequency Schur multiplier

Use the first moment of the Fourier transform of the residual bump.
The energies can change by a common scalar without cost.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator FourierTransform SchwartzMap
open MBL ImbrieModel MeasureTheory FourierTransform

namespace QAGauge

variable {L : ℕ}

def bumpPrice (f : 𝓢(ℝ, ℂ)) : ℝ :=
  2 * (∫ t : ℝ, |t| * ‖(𝓕 f) t‖) * (2 * Real.pi)

theorem bumpPrice_nonneg (f : 𝓢(ℝ, ℂ)) : 0 ≤ bumpPrice f :=
  mul_nonneg (mul_nonneg zero_le_two (integral_nonneg (fun _ => by positivity))) (by positivity)

theorem bump_motion (f : 𝓢(ℝ, ℂ)) (e e' : Config L → ℝ) (X X' : Op L)
    {M c : ℝ} (hM : 0 ≤ M) (he : ∀ u, |e' u - e u - c| ≤ M) :
    ‖AHMultiplier.schur f e' X' - AHMultiplier.schur f e X‖ ≤
      AHMultiplier.cost f * ‖X' - X‖ + bumpPrice f * M * ‖X‖ := by
  let k := (𝓕 f : 𝓢(ℝ, ℂ))
  let g := fun x : ℝ => f (x / (2*Real.pi))
  have hin : Integrable (fun t : ℝ => |t| * ‖k t‖) := by
    simpa only [Real.norm_eq_abs, pow_one] using k.integrable_pow_mul volume 1
  have hi (x : ℝ) : g x = ∫ t : ℝ, k t * Complex.exp (Complex.I * t * x) := by
    unfold g
    rw [show f = 𝓕⁻ k from (fourierInv_fourier_eq f).symm]
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with t
    simp only [RCLike.inner_apply,smul_eq_mul]
    rw [mul_comm (k t)]
    congr 2
    push_cast
    field_simp [Real.pi_pos.ne']
    simp
  let scaled := fun a : Config L → ℝ => fun u => 2*Real.pi*a u
  have hg : ∀ a : Config L → ℝ, TD.schur (scaled a) g X = AHMultiplier.schur f a X := by
    intro a
    ext u v
    simp only [TD.schur, g, scaled, AHMultiplier.schur, Matrix.of_apply]
    rw [← mul_sub,mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
  have hgap : ∀ u, |scaled e' u - scaled e u - 2*Real.pi*c| ≤ 2*Real.pi*M := by
    intro u
    unfold scaled
    rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_left (he u) (by positivity)
  have hd := TwoCopyShell.schur_fourier_sub_le (scaled e) (scaled e') g k k.integrable hin hi X
    (mul_nonneg (by positivity) hM) hgap
  rw [hg e,hg e'] at hd
  refine (norm_sub_le_norm_sub_add_norm_sub _ (AHMultiplier.schur f e' X) _).trans (add_le_add ?_ ?_)
  · have hh : AHMultiplier.schur f e' X' - AHMultiplier.schur f e' X =
        AHMultiplier.schur f e' (X'-X) := by
      ext u v
      simp only [AHMultiplier.schur,Matrix.sub_apply,mul_sub]
    rw [hh]
    exact AHMultiplier.schur_bound _ _ _
  · refine hd.trans_eq ?_
    unfold bumpPrice k
    ring

end QAGauge
