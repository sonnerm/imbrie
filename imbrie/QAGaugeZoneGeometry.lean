import imbrie.QAGaugeDepth
import imbrie.QAGaugeZoneRun
import imbrie.QAGaugeFloor
import imbrie.QFInrRegII

/-! # The two quantitative margins on the actual restricted histories

Assignments depend on the roster, so it suffices to compare the formal
class pass to the full pass. The schedule keeps the observation window
in the zone all the way to the readout clock.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAGauge

section Hist
variable {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} {Q : PP.Iv}

theorem guard_restrict (hA : FH.Adm (FH.FPar.ofReg QPConstEx.parT) g hard FH.CC.empty H)
    (Q : PP.Iv) (L k : ℕ) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (FH.Hist.restrict Q H) k)) :
    (I1VCompose.tS τ).len ≤ QUGSep.gk QPConstEx.parT k := by
  have hm : (I1OpRun.birthsAt (FH.Hist.restrict Q H) k).get τ.1 ∈
      I1OpRun.birthsAt (FH.Hist.restrict Q H) k :=
    List.get_mem _ _
  obtain ⟨β,hβ,he⟩ := List.mem_map.1 hm
  obtain ⟨hβl,hβk⟩ := List.mem_filter.1 hβ
  have hk : β.k = k := of_decide_eq_true hβk
  have hS : I1VCompose.tS τ = β.S := by
    unfold I1VCompose.tS
    have he' : (I1OpRun.birthsAt (FH.Hist.restrict Q H) k).get τ.1 = (β.C,β.B,β.S) := he.symm
    rw [he']
  rw [hS, ← hk]
  exact (hA.recs β (QULt.mem_of_restrict hβl)).glen

theorem cell_restrict {ρ : QPFRow.FormalRow} {y : ρ.κ → ℝ}
    (hR : QFInrRegDef.RowRegII ρ y ρ.clock)
    (hA : FH.Adm (FH.FPar.ofReg QPConstEx.parT) g hard FH.CC.empty H)
    (hm : Monotone (FH.FPar.ofReg QPConstEx.parT).a)
    (hpar : (QPFRow.W ρ y).par = QPConstEx.parT) (hh : ρ.hist = FH.Hist.restrict Q H)
    (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode) {k : ℕ} (hk : k ≤ ρ.clock) :
    let Y := (QPFRow.runG ρ R cn y k).Y
    ∀ c, ∀ x ∈ Y.st.part.cell c, ∀ z ∈ Y.st.part.cell c,
      z.val ≤ x.val + QUGSep.gk QPConstEx.parT k := by
  have hr := QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ y) (R := R) (cn := cn)
    (ω := ρ.emb y) (o := 0) (ρ.F.D ρ.L) hR.valid hR.start hR.hs hR.hA ρ.clock hR.hfd hR.hck k hk
  refine QUZi.cellD_of_pcoh hr.pcoh ?_
  intro d hd
  rw [hr.F,hpar,hh,I1Geom.fReg_eq_toReg] at hd
  exact (QULt.cellLen_cls hA hm Q k d hd).trans (Nat.le_succ _)

end Hist

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem allRec_zoneGeometry (sp : ℕ → ℝ) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := QRM12N.rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c h
      QPRLV2Row.winSites L h.I ⊆ beforeZone L e ρ.clock ∧
      ∀ y p cn, ZoneGeometry ρ y p cn (beforeZone L e) (afterZone L e) := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ
  let T := QXFinal3.T3g Crec P q
  let F := QXFinal3.F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  have hL := QXFinal.legal_X P.densityBound hγ
  have hj : 1 ≤ j := by
    cases j with
    | zero => exact (QULn.noCapFail_step0_F3g P q γ ω i t hcap).elim
    | succ => exact Nat.succ_pos _
  have hrow := QPBXTCStop.rowOK_of_allCx F γ cut (QPBXTCStop.rowsAllCx_of_every _ _ _
    (QPBXTCStop.rowsAll_every_of_legal hL (QUTreeF3.s_le_F3g (Crec := Crec) P q γ))) hcap hu pv keep h hr
  have hct : h.t ≤ j := hrow.1
  refine ⟨window_before hrow (QULt.hWB_F3 P.densityBound (QPConstEx.epsOf γ) (r0 := 0) (cp := 4000)
    le_rfl (by norm_num) j h.t hj hct),?_⟩
  intro y p cn
  have hR : QFInrRegDef.RowRegII ρ y ρ.clock :=
    QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u sp h y h.t (Nat.le_succ_of_le hct)
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have hm := (QULk.lrParHyp_F3g P q γ hL ω).amono
    refine pass_margin e k (cell_restrict hR hA hm rfl hh _ _ hk.le) ?_
    obtain ⟨E⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ y) (D := ρ.F.D ρ.L)
      (ω := ρ.emb y) (o := 0) (Y0 := QPFRow.start ρ y) (F0 := I1Geom.reg0) (H := ρ.hist)
      (R := QUO2aRun.frzProv p) (cn := cn) hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF k |>.1
    apply QULk.allDiam_of_rIso E
    change QLPass.AllDiam _ (QPLR.fZ (QPT1Def.WT F T.fp γ (ρ.emb y)) (F.D L) (QPFRow.start ρ y) I1Geom.reg0 c.hist k)
    rw [QRLE.WT_eq_wpar T F γ _ rfl,hh]
    exact QULt.allDiam_formalCg P q (L := L) hL hA (QPT2Code.QIv e) (ρ.emb y) (QPT2Cat.maskFn (QPT2Cat.Qu e) c) k
  · intro k hk
    have hk' : k < j := Nat.lt_of_lt_of_le hk hct
    have hRt := QULt.t2RunsNC_ofg P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
      (QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
    have hmid := hRt.mid L ω j i t hj hcap c (QRM12ZL.locData_recC F γ L ω j i pv keep u) k (by omega)
    let ω₀ := QPT2Cat.ext (QPT2Cat.QuC e) ω
    have ha : QULh.AsgMR (QPT1Def.WT F T.fp γ ω₀).P (QRLE.zS T F γ L e c ω₀ k)
        (I1OpRun.birthsAt c.hist k) (afterZone L e k) := by
      rw [QRLE.zS,QRLE.zst_mSide]
      unfold QRM11L.zD QRM11L.runD QRM11L.startD
      rw [QRLE.WT_eq_wpar T F γ ω₀ rfl,hh]
      rw [hh] at hmid
      exact QFGeoAsgStmt.asgMR_cls_of_agree T P q hL rfl hcap.1 ω₀ L j k hk'.le
        (QPT2Cat.maskFn (QPT2Cat.Qu e) c) (QPT2Code.QIv e) hmid (after_reach e c ω j k)
    have ha' := asg_class (T := T) hL rfl hA hh ω₀ (ρ.emb y) k ha
    exact two_asg (j := k) hR cn p y ha'
  · intro k _
    change beforeZone L e (k+1) ⊆ QUSv.zoneStep (afterZone L e k) (I1OpRun.birthsAt c.hist k)
    rw [hh]
    exact zone_step e k (guard_restrict hA (QPT2Code.QIv e) L k)

end QAGauge
