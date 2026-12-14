import imbrie.QAEncoderProtectedWeight
import imbrie.QPConstExRule
import imbrie.QPConstExFam
import imbrie.QPConstExCI

/-! # Summable prices at the constants of F3 -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected

open QPConstEx
namespace Prices

open QPConstExCI

theorem actual_decay {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) :
    Decay CresT (32 * DsT) (epsOf γ ^ 5) (epsOf γ) := by
  have hp := eps_of_inRange (QXFinal.inRange_T hγ)
  have hε := hp.1
  have hh := hp.2.le.trans (εb_le_half _)
  have hd := hp.2.le.trans (εb_le_δT _)
  have hC := CresT_ge_two
  have hD := one_le_DsT
  have hm : CresT ≤ MresT := QPBXTCCresFin.CresT_le
  have hK := PX.SL.four_lt_KshS
  have hu : 0 < MresT := by linarith
  have hv : θT ≤ 1 / (32 * PX.SL.KshS * MresT) := QPBXTCCresFin.θT_le_θc
  have hr : θT * (32 * PX.SL.KshS * MresT) ≤ 1 := (le_div_iff₀ (by positivity)).mp hv
  have hθ : θT * (32 * CresT) ≤ 1 := by
    apply le_trans _ hr
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hm (by linarith) (by positivity)) θT_pos.le
  refine ⟨by linarith,by linarith,by positivity,hε.le,hh,?_,?_⟩
  · have hle := hd.trans δT_le_θT
    exact (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ CresT)).trans
      ((mul_comm _ _).trans_le
        ((mul_le_mul_of_nonneg_left (by linarith : CresT ≤ 32 * CresT) θT_pos.le).trans hθ))
  · have he : epsOf γ * DsT ≤ θT := by
      rw [show δT = θT * DsT⁻¹ by unfold δT DsT; rw [Real.exp_neg],← div_eq_mul_inv] at hd
      exact (le_div_iff₀ (by linarith)).mp hd
    rw [show epsOf γ ^ 5 * (32 * DsT) = epsOf γ ^ 4 * (32 * (epsOf γ * DsT)) by ring]
    have h32 : 32 * (epsOf γ * DsT) ≤ 1 := by
      have h1 : 32 * (epsOf γ * DsT) ≤ θT * 32 := by linarith
      have h2 : θT * 32 ≤ θT * (32 * CresT) :=
        mul_le_mul_of_nonneg_left (by linarith) θT_pos.le
      exact (h1.trans h2).trans hθ
    exact mul_le_of_le_one_right (by positivity) h32

end Prices
end QAProtected
