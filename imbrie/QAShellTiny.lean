import imbrie.QPTwoCopyBudgetF3
import imbrie.QCurrentExact

/-! # A uniform reduction for fixed constants

The density bound is a certificate of domination. Increasing the certificate
does not change any joint distribution, box event, or physical assumption.
This lets us impose a fixed positive upper bound on the clock parameter.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open MeasureTheory ImbrieModel ImbrieModel.QCurrentExact TwoCopyBudget

namespace QAShell

def inflate (P : DisorderLaw) (r : ℝ≥0) : DisorderLaw where
  marginal := P.marginal
  probability := P.probability
  supported := P.supported
  densityBound := max P.densityBound r
  dominated k := (P.dominated k).trans (by
    have h : (P.densityBound : ENNReal) ≤ ((max P.densityBound r : ℝ≥0) : ENNReal) :=
      ENNReal.coe_le_coe.mpr (le_max_left _ _)
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    gcongr)

theorem exact_of_small_tau {t : ℝ} (ht : 0 < t)
    (h : ∀ P : DisorderLaw, QPConstEx.τT P.densityBound ≤ t → ExactQStatement P)
    (P : DisorderLaw) : ExactQStatement P := by
  let b := Real.exp (-(QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ))
  let r := Real.toNNReal (b/t)
  have hr : b/t ≤ (max P.densityBound r : ℝ≥0) :=
    by
      have hx : (r:ℝ) ≤ (max P.densityBound r : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_right _ _)
      unfold r at hx ⊢
      rw [Real.coe_toNNReal _ (show 0 ≤ b/t by unfold b; positivity)] at hx
      exact hx
  have he : QPConstEx.τT (inflate P r).densityBound ≤ t := by
    change b / (4 * (((max P.densityBound r : ℝ≥0) : ℝ) + 1)) ≤ t
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ht).mp hr, mul_nonneg ht.le (NNReal.coe_nonneg (max P.densityBound r))]
  exact h (inflate P r) he

theorem root_tau {C : QRPC.ConstRec} [QRPC.Adm C] {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g C P QUConst.qStar).InRange γ) :
    QPConstEx.epsOf γ ^ QPConstEx.κT ≤ QPConstEx.τT P.densityBound := by
  have hS : 0 < QUConst.qStar.S := by norm_num [QUConst.qStar]
  have hp : QPConstEx.epsOf γ ≤ QPConstEx.y26 P.densityBound ^ (200000 : ℕ) := by
    rw [← e26_eq_nat_power]
    exact (QPConstEx.eps_lt_x (QXFinal.FX_pos (QXFinal3.εX3g_pos P QUConst.qStar hS)) hγ).le.trans (min_le_left _ _)
  refine (Real.rpow_le_rpow (QPConstEx.epsOf_pos hγ.1).le hp (by unfold QPConstEx.κT; positivity : 0 ≤ QPConstEx.κT)).trans ?_
  rw [← Real.rpow_natCast_mul (QPConstEx.y26_pos _).le,show ((200000:ℕ):ℝ)*QPConstEx.κT = 1 by norm_num [QPConstEx.κT],
    Real.rpow_one]
  exact y26_le_tau _

end QAShell
