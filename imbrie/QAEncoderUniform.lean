import imbrie.QAGaugeWeightDiscount

/-! # A single threshold for all comparison and residual estimates -/

set_option autoImplicit false
noncomputable section
open ImbrieModel ImbrieModel.QCurrentExact QAGauge.Budget

namespace QAShell

def UniformSmall (P : DisorderLaw) : Prop :=
  ∀ {C : QRPC.ConstRec} [QRPC.Adm C] {γ : ℝ}, (QXFinal3.F3g C P QUConst.qStar).InRange γ →
    Tiny (QPConstEx.epsOf γ) ∧ Constants (QPConstEx.epsOf γ)

theorem uniform_small (h : ∀ P : DisorderLaw, UniformSmall P → ExactQStatement P)
    (P : DisorderLaw) : ExactQStatement P := by
  let M := max (PZ.c0 Birth.Stage.Cutoff.witness)
    (QAGauge.bumpPrice (AHMultiplier.residualBump Birth.Stage.Cutoff.witness))
  let t := min ceiling (1 / (1+|M|))
  have ht : 0 < t := lt_min ceiling_pos (by positivity)
  refine exact_of_small_tau ht (fun Q hQ => h Q ?_) P
  intro C inst γ hγ
  have hs := tiny (hQ.trans (min_le_left _ _)) hγ
  refine ⟨hs,?_⟩
  have hε : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    simpa only [Real.rpow_one] using hs.power (by norm_num [QPConstEx.κT] : QPConstEx.κT ≤ (1:ℝ))
  have hτ := hε.trans ((root_tau hγ).trans (hQ.trans (min_le_right _ _)))
  have hM : M ≤ 1+|M| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left hM hs.pos.le).trans ((le_div_iff₀ (by positivity)).1 hτ)

end QAShell
