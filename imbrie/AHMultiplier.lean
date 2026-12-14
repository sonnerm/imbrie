import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import imbrie.ext.bounded_mbl.SmoothSylvester
import imbrie.BirthStage

noncomputable section
open MBL MeasureTheory FourierTransform
open scoped Classical Matrix.Norms.L2Operator FourierTransform SchwartzMap
namespace ImbrieModel.AHMultiplier
open Birth.Stage

def schur (f : ℝ → ℂ) (e : Config L → ℝ) (W : Op L) : Op L :=
  fun i j => f (e i - e j)*W i j

def cost (f : 𝓢(ℝ, ℂ)) : ℝ := ∫ t, ‖(𝓕 f) t‖

theorem schur_bound (f : 𝓢(ℝ, ℂ)) (e : Config L → ℝ) (W : Op L) :
    ‖schur f e W‖ ≤ cost f * ‖W‖ := by
  let k := (𝓕 f : 𝓢(ℝ, ℂ))
  let g := fun i => 2*Real.pi*(e i)
  have inv (x : ℝ) : f x = ∫ t : ℝ, Complex.exp ((↑(2*Real.pi*(t*x)):ℂ)*Complex.I) * k t := by
    calc
      f x = (𝓕⁻ k) x := by rw [show 𝓕⁻ k = f from fourierInv_fourier_eq f]
      _ = _ := by
        rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
        apply integral_congr_ae
        filter_upwards with t
        simp only [RCLike.inner_apply,smul_eq_mul]
        simp [mul_comm, mul_left_comm, mul_assoc]
  have eq : schur f e W = BoundedMBL.Sylvester.filter k g W := by
    ext i j
    rw [BoundedMBL.Sylvester.filter_entry _ k.integrable]
    unfold schur
    rw [inv]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [mul_comm (k t)]
    congr 2
    dsimp [g]
    push_cast
    ring
  rw [eq]
  exact BoundedMBL.Sylvester.filter_norm _ k.integrable g W

def residualSymbol (χ : Cutoff) (x : ℝ) : ℂ := (1 - χ.χ x : ℝ)

theorem residual_smooth (χ : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (residualSymbol χ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.sub χ.smooth)

def residualBump (χ : Cutoff) : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-2:ℝ) 2) (by
    intro x hx
    by_contra h
    have large : 2 ≤ |x| := by
      rw [le_abs]
      simp only [Set.mem_Icc,not_and_or,not_le] at h
      rcases h with h | h
      · right; linarith
      · left; linarith
    exact hx (by simp [residualSymbol,χ.one x large]))).toSchwartzMap (residual_smooth χ)

end ImbrieModel.AHMultiplier

