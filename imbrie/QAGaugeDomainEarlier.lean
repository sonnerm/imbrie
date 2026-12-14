import imbrie.QAWideSelect
import imbrie.QAWideHall
import imbrie.QFXrclsLate
import imbrie.QRTagSum

/-! # Earlier clocks for every selected record -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAGauge.Box

section Sel
variable {F : QPRun.RuleFam} {γ : ℝ} {cut : QPBXTCStop.CutFam F γ} {G : QPBXTCCertP.DRGeoP}

def Early (F : QPRun.RuleFam) (γ : ℝ) (cut : QPBXTCStop.CutFam F γ) (sel : QPBXTCCertY.SelRule F γ) :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t, QPBXTC.CLEx.lEvalC τ ≠ 0 →
        ∀ r ∈ (QPBXTCCert.recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ).rows, r.t < j

def Tri (F : QPRun.RuleFam) (γ : ℝ) (cut : QPBXTCStop.CutFam F γ) (T2 : QPT2Cat.T2Par) (k : QUY2Erase.YConsts)
    (G : QPBXTCCertP.DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx),
      QPT2Cover.CapFail F γ L ω j i t → ∀ τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t, QPBXTC.CLEx.lEvalC τ ≠ 0 →
        ∃ keep : QPBXT.SInfo L → Bool,
          (∀ r ∈ (QPBXTCCert.recC F γ L ω j i (fun _ => true) keep τ).rows, r.t < j) ∧
          Nonempty (QUY2Erase.YCert (QPBXTCSel.copiesOf (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (QPBXTC.CLEx.toL τ))
            (QPT2Cover.grade F γ ω L j i) k) ∧
          ∃ P : QPBXTCCertB.TriPlan T2 F γ L (QPT2Cover.key F γ ω L j i) (QPT2Cover.grade F γ ω L j i) (QPBXTCCert.recC F γ L ω j i (fun _ => true) keep τ)
            C dstar, QPBXTCCertP.AdmP G P.toPlan

theorem tri_of_parts {T2 : QPT2Cat.T2Par} {k : QUY2Erase.YConsts} {C : I1BRun.Consts} {dstar cg : ℝ}
    (N : QPBXTCCertY.KCNum T2 F γ C dstar cg) (hcg : G.cg = cg) (sel : QPBXTCCertY.SelRule F γ) (hY : QPBXTCCertY.YCertR F γ cut k sel)
    (hS : QPBXTCCertY.YSlotsR F γ cut T2 G sel N.u N.v' N.K N.δ0) (hI : QRNV.YInertSel F γ cut G sel) (he : Early F γ cut sel) :
    Tri F γ cut T2 k G C dstar := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨S, hD⟩ := hS L ω j i t hf τ hτ hne
  have hG : QPBXTCCertY.GoodS T2 F γ G C dstar L (QPT2Cover.key F γ ω L j i) (QPT2Cover.grade F γ ω L j i)
      (QPBXTCCert.recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ) := ⟨S.ofKC N hcg hD⟩
  obtain ⟨P, hP'⟩ := QPBXTCCertY.yPlanR_goodS F γ T2 G C dstar L _ _ _ hG
  exact ⟨sel L ω j i t τ, he L ω j i t hf τ hτ hne, hY L ω j i t hf τ hτ hne, P, hP',
    QPBXTCCertP.readCov_of_pivCov G (QPBXTCCertP.pivCov_true L ω j i) (hI L ω j i t hf τ hτ hne)⟩

end Sel

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

theorem tri_of_slots (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    {G : QPBXTCCertP.DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : (QPBXTCCertYH.YThrF3Cg Crec) P γ G C dstar βB c0 u v' K δ0) (cls : QPBXTCCertYC.YClassR (QXFinal3.F3g Crec P QUConst.qStar) γ)
    (hS : QPBXTCCertY.YSlotsR (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3g Crec P QUConst.qStar) G
      (QPBXTCCertYC.selY (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls) u v' K δ0)
    (hI : QRNV.YInertSel (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QPBXTCCertYC.selY (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls))
    (he : Early (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2/3))
      (QPBXTCCertYC.selY (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls)) :
    Tri (QXFinal3.F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3g Crec P QUConst.qStar)
      (QPBXY.kTg Crec) G C dstar :=
  tri_of_parts
    (QPBXTCCertYH.kcNum_T3Cg Crec hγ (cg := G.cg) u v' K δ0 hT.bt_pos
      (QPBXTCCertY.drConsts_T3g P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) hT.small_c0
      hT.cg_ge hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ)
    rfl _ (QPBXTCCertYC.yCertR_selY_F3g P γ cls) hS hI he

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "cut₀" => QPBXTCLink.cutYO F₀ γ (2/3)

theorem tri_of_class (hγ : (F₀).InRange γ)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → PX.FH.BirthRec → Prop)
    (hI : (QRYS.InertSelWg Crec) P γ (QAWide.geo F₀ γ ι))
    {KA p' : ℝ} {zs ps : QPBXTCCls.ZsO F₀ γ}
    (hl : QRYC.ClsLeavesCg Crec P γ (QAWide.geo F₀ γ ι) KA p' zs ps) :
    Tri F₀ γ cut₀ T₀ (QPBXY.kTg Crec) (QAWide.geo F₀ γ ι) (QUFin.Csg Crec hγ) 2 := by
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hl.ka
  have hS := QRYC.ySlotsR_of_leavesC hl.bud (QPClsWin.gradePosR_F3g P QUConst.qStar hγ _)
    (QPPiv9a.clsCompleteW_ofEg hγ hK0 (QRYC.boxGdRU_F3g hγ hl.ka p')
      (QAWide.pivSafe ι hγ _ _ (QPClsWin.prPaper KA p') hl.ka zs ps))
    hl.blk hl.dim hl.tags hl.dist
  refine tri_of_slots P hγ (QAWide.yThrF3C_geog P hγ ι) _ hS (hI _ hS) ?_
  intro L ω j i t hf τ hτ hne r hr
  obtain ⟨x,hx,rfl,hroot,_⟩ := QRTagSum.retained_row hγ hl.bud hf hτ hne hr
  exact QRTagSum.row_clock_lt hτ hx hroot

theorem tri_of_anchor (hγ : (F₀).InRange γ) (hB : 21 ≤ Crec.Bsh)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → PX.FH.BirthRec → Prop)
    (hI : (QRYS.InertSelWg Crec) P γ (QAWide.geo F₀ γ ι))
    (hA : QRM7.ThinAnchorR F₀ γ cut₀ (QRL6V2.zsQ₀ Crec P γ) 43) :
    Tri F₀ γ cut₀ T₀ (QPBXY.kTg Crec) (QAWide.geo F₀ γ ι) (QUFin.Csg Crec hγ) 2 := by
  have hBud := QFXrclsLate.clsBudgetsW_of_anchor P hγ hB hA
  exact tri_of_class hγ ι hI
    ⟨by rw [QUConst.cQneed_F3g]; norm_num, hBud, QRYCBlk.blkNeW_F3g hγ _ _ _ _ _ _,
      QRYCDim.blkDimW_F3g hγ _ _ _ _ _ _,
      QRTagSum.tagSumW_of_budgets (by norm_num [QUConst.qStar]) hγ (by norm_num [QPClsWin.prPaper]) hBud,
      QAWide.hallDistCW_KP P hγ ι hBud⟩

end QAGauge.Box
