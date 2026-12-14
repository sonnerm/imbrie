import imbrie.QRLEFactsInter
import imbrie.QPD3Res
import imbrie.QUZxRost
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop

section Gen
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} {L : ℕ}

/-- **The formal runs of one history at two samples (same mask) have the same roster after the pass.** -/
theorem sameRoster_passZ2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (H' : FH.Hist)
    (μ' : ℤ → Bool) (ω0 ω' : Disorder) (k : ℕ) :
    I1QRel.SameRoster (I1JPass.gpassF (wpar T F γ ω0).P (QULt.Z2 T F γ L ω0 μ' H' k))
      (I1JPass.gpassF (wpar T F γ ω').P (QULt.Z2 T F γ L ω' μ' H' k)) := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) ω0 0 hL.valid
  have hgf := (QULh.minv_start hL ω0 μ' ω0 0 (F.plus L)).pendGF
  have h0 : I1QRel.SameRoster
      (FC.fstartY (F.Pr γ ω0) (F.n γ) μ' ω0 0 L (F.plus L))
      (FC.fstartY (F.Pr γ ω') (F.n γ) μ' ω' 0 L (F.plus L)) :=
    PX.LR.sameRoster_fstartY (P := F.Pr γ ω0) (P' := F.Pr γ ω')
      (show SB.K (F.Pr γ ω0) = SB.K (F.Pr γ ω') from rfl) fun _ => rfl
  have hm := QUZx.sameMeta_Pr F γ ω0 ω'
  obtain ⟨e1⟩ := I1JRun.lemmaR_i_runF hP hm (F.D L) (F.D L) _ _ H' h0 hgf k
  exact I1JIso.gpassF_sameRoster e1 hm hP (I1JRun.pendGF_runF hP (F.D L) _ _ _ _ hgf k)

/-- **`GuardSepZ` at every sample from the metadata assignment at one sample.** The class run
`wPassC (wRunC ..)` along the restriction `Hist.restrict Q H` of an admissible history, at sample `ω'`, mask `μ'`:
its booking clauses at `V` follow from `QULh.AsgMR` of the class run at ANY one sample `ω0` (roster identity
`QULt.sameRoster2`, `sameRoster_passZ2`), `sep`/`BS` from the register clause (`QPD3.reg_res`). -/
theorem guardSepZ_cls_any (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H) (Q : PP.Iv) (μ' : ℤ → Bool) (ω0 ω' : Disorder)
    (k : ℕ) {V : Finset (Fin L)}
    (h0 : QULh.AsgMR (wpar T F γ ω0).P
      (FC.wPassC T.fp (wpar T F γ ω0) (QPD3.RC T F γ L ω0 μ' (FH.Hist.restrict Q H) k))
      (I1OpRun.birthsAt (FH.Hist.restrict Q H) k) V) :
    QUSv.GuardSepZ (wpar T F γ ω').P
      (FC.wPassC T.fp (wpar T F γ ω') (QPD3.RC T F γ L ω' μ' (FH.Hist.restrict Q H) k))
      (I1OpRun.birthsAt (FH.Hist.restrict Q H) k) V := by
  obtain ⟨e0⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω0 μ' k).2
  obtain ⟨e1⟩ := sameRoster_passZ2 (T := T) (L := L) hL (FH.Hist.restrict Q H) μ' ω0 ω' k
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).2
  have h1 := h0.rIso e0
  have h2 := QUZx.asgMR_rIsoP (P := (wpar T F γ ω0).P) (P' := (wpar T F γ ω').P) rfl e1 h1
  exact QUSv.GuardSepZ.of_asgMR (h2.rIso e2.symm) (QPD3.reg_res T F γ L ω' μ' Q hA k)

end Gen

/-! ## The record-class statements -/

section Rec
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **GUARD at ONE sample** (the metadata assignment `QULh.AsgMR`, the `asg`/`out` clauses, at the pass box):
`HLFGuardStmt` asks it at every sample; by the roster identity it suffices at one (`allRec_hlfGuard_of_asg`). -/
def HLFGuardAsgStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∃ ω0 : Disorder, ∀ j ≤ b.k,
    QULh.AsgMR (WT F T.fp γ ω0).P (zS T F γ L e c ω0 j) (I1OpRun.birthsAt c.hist j) (KmR F γ L b j)

/-- **`HLFGuardStmt` at every record class from `QULh.AsgMR` at one sample.** -/
theorem allRec_hlfGuard_of_asg (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (ha : AllRec F γ cut fun L e n c => HLFGuardAsgStmt T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => HLFGuardStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P hP v bv hv b hb hk hbb ω' k hkb
  obtain ⟨ω0, h0⟩ := ha L ω j i t hcap pv τ hτ hne keep P hP v bv hv b hb hk hbb
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hz : ∀ ω'' : Disorder, zS T F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) ω'' k =
      FC.wPassC T.fp (WT F T.fp γ ω'') (FC.wRunC T.fp (WT F T.fp γ ω'') (F.D L) ω'' 0
        (FC.fstartY (WT F T.fp γ ω'').P (F.n γ) (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ))
          ω'' 0 L (F.plus L)) I1Geom.reg0 (recC F γ L ω j i pv keep τ).hist k) := by
    intro ω''
    rw [zS, zst_mSide]
    rfl
  have h0k := h0 k hkb
  rw [hz ω0, WT_eq_wpar T F γ ω0 hfp, eH] at h0k
  rw [hz ω', WT_eq_wpar T F γ ω' hfp, eH]
  exact guardSepZ_cls_any (T := T) hL hA (QIv (key F γ ω L j i)) _ ω0 ω' k h0k

end Rec

end QRLE
