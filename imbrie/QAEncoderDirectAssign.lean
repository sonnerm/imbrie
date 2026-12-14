import imbrie.QAEncoderDirect
import imbrie.QAGaugeDepth

/-! # Every selected guard and all its charges are interior -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}

theorem next_room (k : ℕ) :
    QAGauge.afterDepth k + 216 * QPConstEx.aT (k+1) ≤ QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB (k+1) := by
  unfold QAGauge.afterDepth
  rw [QULq.dKg_succ_B (by decide) (by decide)]
  cases k with
  | zero =>
    rw [QULk.ST_zero, QPConstEx.aT_one]
    have h : QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB 0 = 185161 := rfl
    omega
  | succ k =>
    rw [QULq.dKm_succ_B (by decide) (by decide), QULk.ST_succ]
    rw [Nat.add_assoc k 1 1,show 1+1=2 from rfl]
    have hm : QPConstEx.aT (k+1) ≤ QPConstEx.aT (k+2) := QPConstEx.aT_strictMono.monotone (Nat.le_succ (k+1))
    omega

theorem guard_inside {e : CD.Key} {j : ℕ} {q : PP.Iv}
    (hh : (clip L q ∩ inner L e (j+1)).Nonempty)
    (h : q.len ≤ 216 * QPConstEx.aT (j+1)) : clip L q ⊆ QAGauge.afterZone L e j := by
  obtain ⟨s,hs⟩ := hh
  obtain ⟨hq,hs⟩ := Finset.mem_inter.mp hs
  have h₁ := (QULk.card_clip_le (L := L) q).trans h
  intro t ht
  have h₂ := LR.span_le_card (QULk.clip_interval _) hq ht
  have h₃ := LR.span_le_card (QULk.clip_interval _) ht hq
  exact QULd.inner_nbhd (QULd.inner_anti (next_room j) hs) (by omega) (by omega)

theorem all_asg (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := QPFRow.rowII (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c h

      ∀ x, ∀ m < ρ.clock,
        QULh.AsgMR (QPFRow.W ρ x).P (QRD7.ZAG ρ x m) (I1OpRun.birthsAt c.hist m) (QAGauge.afterZone L e m) := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ x m hm
  let T := QXFinal3.T3g Crec P q
  let F := QXFinal3.F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u

  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hkm : m < j := hm.trans_le hct
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  have hRt := QULt.t2RunsNC_ofg P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  have hmid := hRt.mid L ω j i t (by omega) hcap c (QRM12ZL.locData_recC F γ L ω j i pv keep u) m (by omega)
  let ω₀ := QPT2Cat.ext (QPT2Cat.QuC e) ω
  have ha : QULh.AsgMR (QPT1Def.WT F T.fp γ ω₀).P (QRLE.zS T F γ L e c ω₀ m)
      (I1OpRun.birthsAt c.hist m) (QAGauge.afterZone L e m) := by
    rw [QRLE.zS,QRLE.zst_mSide]
    unfold QRM11L.zD QRM11L.runD QRM11L.startD
    rw [QRLE.WT_eq_wpar T F γ ω₀ rfl,hh]
    rw [hh] at hmid
    exact QFGeoAsgStmt.asgMR_cls_of_agree T P q hL rfl hcap.1 ω₀ L j m (hkm.le) (QPT2Cat.maskFn (QPT2Cat.Qu e) c) (QPT2Code.QIv e) hmid
      (QAGauge.after_reach e c ω j m)
  have ha' := QAGauge.asg_class (T := T) hL rfl hA hh ω₀ (ρ.emb x) m ha

  change QULh.AsgMR (QPFRow.W ρ x).P (QRLE.zst ρ.par' 0 ρ.hist (QFGeoHA.ownS ρ x) m) (I1OpRun.birthsAt ρ.hist m) (QAGauge.afterZone L e m) at ha'
  rw [QFGeoHA.zst_ownS] at ha'
  exact ha'

end QAAligned
