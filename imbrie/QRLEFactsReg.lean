import imbrie.QRLEFacts
import imbrie.QUZcClock
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTCStopRule
import imbrie.QRM11L
import imbrie.I1OpRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop QRM11L I1OpRun

/-- **REG for a class whose history is the restriction of an admissible one** (any disorder, any clock). -/
theorem reg_of_restrict (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist} (Q : PP.Iv)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (ω : Disorder) (j : ℕ) :
    I1TCover.RegDisj (rS T F γ L e c ω j).F ∧
    Function.Injective (PX.FH.oCell (L := L) (birthsAt c.hist j)
      (PX.FH.Reg.cc (regN T.fp 0 c.hist (mSide T F γ L e c ω) j))) := by
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := hh ▸ QULt.restrict_sorted hA Q
  have hl : QUGSep.SepList c.hist := hh ▸ QULt.restrict_sep hA Q
  have hsub : ∀ β ∈ c.hist, β ∈ H := fun β hβ => QULt.mem_of_restrict (hh ▸ hβ)
  have hBS : ∀ β ∈ c.hist, β.B.Sub β.S := fun β hβ => (hA.recs β (hsub β hβ)).BS
  have hk : (startD T F γ L e c ω).st.k = 1 := rfl
  have hrun : ∀ k, runD T F γ L e c ω k = FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0
      (startD T F γ L e c ω) I1Geom.reg0 c.hist k := fun k => rfl
  refine ⟨?_, ?_⟩
  · rw [show rS T F γ L e c ω j = runD T F γ L e c ω j from run_mSide T F γ L e c ω j, hrun,
      (GF.kF_wRunC (par := T.fp) (W := WT F T.fp γ ω) (D := F.D L) (ω := ω) (o := 0)
        (Y0 := startD T F γ L e c ω) (F0 := I1Geom.reg0) (H := c.hist) hk rfl hs j).2]
    unfold I1TCover.RegDisj
    rw [QUGSep.cores_fReg]
    exact QUGSep.cores_pairwise_sub hG hs hl hBS hsub j
  · have e1 : PX.FH.Reg.cc (regN T.fp 0 c.hist (mSide T F γ L e c ω) j) =
        PX.FH.fRegFrom (PX.FH.FPar.ofReg (WT F T.fp γ ω).par).a PX.FH.CC.empty c.hist (j + 1) := by
      have := QPLR.wRunC_cc (par := T.fp) (W := WT F T.fp γ ω) (D := F.D L) (ω := ω) (o := 0)
        (Y0 := startD T F γ L e c ω) (F0 := I1Geom.reg0) (H := c.hist) hk hs (j + 1)
      have h0 : PX.FH.Reg.cc I1Geom.reg0 = PX.FH.CC.empty := rfl
      rw [h0] at this
      rw [← this]
      unfold regN
      rw [run_mSide]
      rfl
    rw [e1]
    refine QUZ.C.cellInj_of_hist hl hBS
      (QUGSep.cells_pairwise_up hG hs hl hsub (fun r hr r' hr' => ?_)) (fun β hβ hβk => ?_)
    · rw [hh] at hr ⊢
      exact QUGSep.restrict_up Q H r hr r' hr' _
    · exact QUGSep.guard_mem_cells _ hs hl hβ (by omega)

/-- **`HLFRegStmt` at every record class**, from admissibility of the actual history (`QPBX.adm_rHY`). -/
theorem allRec_hlfReg (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) :
    AllRec F γ cut fun L e n c => HLFRegStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b _ _ _ ω' j' _
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  exact reg_of_restrict T F γ L _ _ _ hA eH ω' j'

end QRLE
