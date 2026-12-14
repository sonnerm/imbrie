import imbrie.QATestsFormal
import imbrie.QFStCls
import imbrie.QXFinal3

/-! # Class comparison from pointwise support estimates -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- The point pad bound at 833 suffices even if the class comparison uses
a larger constant. Both sides are covered by the same argument. -/
theorem padOp_of_padSK (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {par' : I1FRun.Params} {K : ℕ → CD.Key → Prop} {s : QRCSD.Side}
    (hpt : QFT2sAuditR2.PadSK Crec K s P q par' γ) (cp : ℕ) :
    QFStFrz.PadOp Crec K cp s P q par' γ := by
  intro L e r ω H μ j hW hK y t ht ht1 hy hop τ a hpad hb ha hnt
  have hleg := QUDRFin.legal_F3g P q hγ
  have hJ := QUSur.jOf_wit hleg hW
  have hL0 : 0 < L := by
    obtain ⟨z, _⟩ := τ.2
    exact Nat.zero_lt_of_lt z.isLt
  have hzone := QFTyIZone.zoneLt Crec P q par' γ hγ L e r ω H μ j hW hL0 y t (by omega) hy.2.2
  have hlow := QUSur.clockLoc_upto hleg (QUSur.hCA_F3g (Crec := Crec) P q γ) hW
    ((F3g Crec P q).D L) y (QUSup.locRun_start (F3g Crec P q) γ L e r y) (M := t) (by omega) hop
  have he := QRCLP.edgeReadsAt_low hleg.valid.ε_pos.le QRCLP.compPrimFlipS hW
    ((F3g Crec P q).D L) y (by omega) hlow
  have hstrip := hpt L e r ω H μ j hW hK y t ht ht1 hy hop τ a hpad hb ha hnt
  have hfar := QRCov.supp_of_compl ((he a hnt).mono Finset.subset_union_right) hstrip
  exact QRCSD.supp_mono (QRCov.supp_of_compl (hzone.1 τ a ha) hfar)
    (Finset.subset_union_left.trans Finset.subset_union_left)

/-- The entire Type II class step from the completed point strip at 833
and the formal point strip at the two required samples. -/
theorem t2s_of_pointwise
    (hpt : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sAuditR2.CollarStripPtSQ Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (hs : FormalSample Crec P)
    (hi : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → FormalInterior Crec P QUConst.qStar γ) :
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000 := by
  apply QFStFrz.t2s_of_op P QUConst.qStar
  · intro γ hγ
    refine clsCore_of_pt_formal P QUConst.qStar hγ ?_
      (clsFormal_of_sample_interior P hγ hs (hi γ hγ)).1
    exact fun L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ _ =>
      hpt γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a
  · intro s γ hγ
    refine QFStCls.clsPadOpC_of_pt Crec s P QUConst.qStar γ hγ
      (padOp_of_padSK P QUConst.qStar hγ ?_ 4000) (clsTests P QUConst.qStar hγ)
    exact fun L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ =>
      hpt γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a
  · exact fun s γ hγ => (clsFormal_of_sample_interior P hγ hs (hi γ hγ)).2 s

end QATests
