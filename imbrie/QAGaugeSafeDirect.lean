import imbrie.QAGaugeSafeSelect
import imbrie.QAGaugeSafePack
import imbrie.QAGaugeSafeExact
import imbrie.QATestsFormal
import imbrie.QFStCls

/-! # Selection on the direct joint pairs of the formal row -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.BoxSafe
open ImbrieModel ImbrieModel.QCurrentExact

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)
local notation "T₀" => (fun P => QXFinal3.T3g C₀ P q₀)

theorem plain_frozen {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP}
    {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
    {Ld : QPGeoFz.Ledg} (hd : 0 ≤ Ld.Dbar) (h : Plain T F γ G C dstar L e n c) :
    Frozen T F γ G (QRM11.prov T F γ) C dstar Ld L e n c := by
  intro p hp v o ho
  have hsub : dom T F γ L e c ⊆ (QPFRow.rowII T F γ L e c (c.rows.get v)).dom :=
    fun _ hx => QPGateL.domRGap_sub T F γ L e c hx.1.1
  exact QPGeoFz.rowBoundD_of_pair hd hsub (fun _ _ hxy => ⟨hsub hxy.1,hsub hxy.2.1⟩) (h p hp v o ho)

theorem direct (P : DisorderLaw)
    (hActual : ∀ γ, (F₀ P).InRange γ → QULt.ClsStepB (T₀ P) (F₀ P) γ 0 4000 → Actual (T₀ P) (F₀ P) γ)
    (hLate : QFXrclsLate.TailLateLeaf P)
    (hRow : ∀ γ (hγ : (F₀ P).InRange γ),
      Box.Kept (F₀ P) γ (QPBXTCLink.cutYO (F₀ P) γ (2/3))
        (Plain (T₀ P) (F₀ P) γ (QAWide.geo (F₀ P) γ QRCI.iTop) (QUFin.Csg C₀ hγ) 2))
    (hC : QFT2sGoal.CoreLeafKQ P)
    (hp : ∀ s, QFStFrz.PadOpLeaf P s)
    (hf : QFTyIR3.FormLeafC C₀ P)
    (hi : ∀ γ, (F₀ P).InRange γ → QATests.FormalInterior C₀ P q₀ γ)
    (hrad : QFTyITop.RadDLeaf C₀ P) : ExactQStatement P := by
  have hT := fun γ (hγ : (F₀ P).InRange γ) => QATests.clsTests P q₀ hγ
  have hF := fun γ (hγ : (F₀ P).InRange γ) =>
    QATests.clsFormal_of_sample_interior P hγ ((QATests.formalSample_iff P).mpr hf) (hi γ hγ)
  have hcC : QFT2sGoal.ClsCoreLeaf P := fun γ hγ =>
    QATests.clsCore_of_pt_formal P q₀ hγ (hC γ hγ) (hF γ hγ).1
  have ht := QFStFrz.t2s_of_opLeaves P hcC (fun s γ hγ =>
    QFStCls.clsPadOpC_of_pt C₀ s P q₀ γ hγ (hp s γ hγ) (hT γ hγ)) (fun s γ hγ => (hF γ hγ).2 s)
  apply exactQ_of_cover P
  refine remainingGC_of_priceg C₀ (QUConst.condQ_qStarg (Crec := C₀) P).S_pos (fun γ hγ => hActual γ hγ (ht γ hγ)) ?_
    (QULt.t2_rl_F3Lg P q₀ (by norm_num) (by norm_num) (by norm_num) ht)
    (QFTyIAudit3.priceIg_of_leavesR3 (QFStFrz.stripNeedC_of_op P hC (hp .L) (hp .R)) hf hrad)
  intro γ hγ

  refine bx hγ (select hγ QRCI.iTop (QPCodex.ledgOK_spg P hγ)
    (Box.tri_of_anchor hγ QRM7.bsh_new QRCI.iTop ?_ (QFXrclsLate.thinAnchorR43_of_late P hγ (hLate γ hγ))) (ht γ hγ) ?_)
  · unfold QRYS.InertSelWg QRNV.YInertSel
    intros
    exact trivial

  · intro L ω j i t hf τ hτ hne keep he
    exact plain_frozen (QPCodex.ledgOK_spg P hγ).D_nonneg (hRow γ hγ L ω j i t hf τ hτ hne keep he)

end QAGauge.BoxSafe
