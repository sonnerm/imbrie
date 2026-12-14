import imbrie.QAEncoderDirectPay

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

theorem small_of_inRange (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) :
    Small P (QPConstEx.epsOf γ) := by
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)
  exact ⟨hε,(he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num),he.le.trans (QPConstEx.εb_le_δT _),
    he.le.trans (QPConstEx.εb_le_ePre _),
    QAGauge.raw_small P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ⟩

theorem Small.four {ε : ℝ} (hs : Small P ε) : 4 ≤ 4 / ε :=
  (le_div_iff₀ hs.pos).2 ((mul_le_mul_of_nonneg_left hs.one (by norm_num)).trans_eq (mul_one _))

end QAAligned
