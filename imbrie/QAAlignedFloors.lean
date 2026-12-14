import imbrie.QAAlignedWeights
import imbrie.QAGaugeMass

/-! # Local assignment bounds for the aligned interior -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}

theorem inner_decreasing (L : ℕ) (e : CD.Key) : Antitone (inner L e) :=
  antitone_nat_of_succ_le fun k => QULd.inner_anti (QULk.dKg_le_succ _ _ _ _ k)

theorem next_after (e : CD.Key) (k : ℕ) : inner L e (k+1) ⊆ QAGauge.afterZone L e k := by
  apply QULd.inner_anti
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
    have hm : QPConstEx.aT (k+1) ≤ QPConstEx.aT (k+2) :=
      QPConstEx.aT_strictMono.monotone (Nat.le_succ (k+1))
    omega

theorem pair_cell {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} {N j : ℕ}
    (hR : QFInrRegDef.RowRegII ρ x N) (hj : j < N) (y : ρ.κ → ℝ) :
    let t := pair ρ x y
    ∀ τ : I1OpStep.TIx ρ.L (t.bs j),
      (I1OpStep.sPart ρ.L (t.reg j)).cell (I1OpStep.sCell (t.reg j) (t.bs j) τ) =
      clip ρ.L (I1VCompose.tS τ) := by
  intro t τ
  have hr := QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x) (R := QPFRow.ownG ρ x)
    (cn := fun _ _ => false) (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L)
    hR.valid hR.start hR.hs hR.hA N hR.hfd hR.hck
  have hF : ∀ k ≤ N, (t.rA k).F = I1Geom.fReg ρ.F.par ρ.hist k := fun k hk => (hr k hk).F
  have hC : I1TStep.ClockH (t.rA j).F (t.bs j) := by rw [hF j hj.le]; exact hR.hck j hj
  have hd : (t.reg j).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    change (t.rA (j+1)).F.cells.Pairwise _
    rw [hF (j+1) hj]
    exact hR.hfd _ hj
  exact I1TAdm.cellS_of (c := cfg t.W.par (t.rA j).Y.st.k) hC hd τ


theorem all_floors (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := QPFRow.rowII (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c h
      ∀ x y, ∀ k ≤ ρ.clock, ∀ {U}, U ⊆ inner L e k → QAGauge.LocalFloor (pair ρ x y) U k := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ x y k hk U huU m hm σ hσ
  let T := QXFinal3.T3g Crec P q
  let F := QXFinal3.F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let t' := pair ρ x y
  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hk' : k ≤ j := hk.trans hct
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    baseReg <| QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u (fun _ => 0) h x h.t (Nat.le_succ_of_le hct)
  have hmk := hm.trans_le hk
  have he := pair_cell hR hmk y σ
  have hmem : (t'.bs m).get σ.1 ∈ I1OpRun.birthsAt c.hist m := List.get_mem _ _
  rw [QAGauge.table_support _ _ _ _ _ _ σ he (clip_mono ((hR.hck m hmk).BS _ hmem))] at hσ
  refine QAGauge.floorAt _ _ _ _ _ _ σ he ?_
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
    rw [QRLE.zS, QRLE.zst_mSide]
    unfold QRM11L.zD QRM11L.runD QRM11L.startD
    rw [QRLE.WT_eq_wpar T F γ ω₀ rfl, hh]
    rw [hh] at hmid
    exact QFGeoAsgStmt.asgMR_cls_of_agree T P q hL rfl hcap.1 ω₀ L j m (hm.le.trans hk')
      (QPT2Cat.maskFn (QPT2Cat.Qu e) c) (QPT2Code.QIv e) hmid
      (QAGauge.after_reach e c ω j m)
  have ha' := QAGauge.asg_class (T := T) hL rfl hA hh ω₀ (ρ.emb x) m ha

  change QULh.AsgMR (QPFRow.W ρ x).P (QRLE.zst ρ.par' 0 ρ.hist (QFGeoHA.ownS ρ x) m)
    (I1OpRun.birthsAt ρ.hist m) (QAGauge.afterZone L e m) at ha'
  rw [QFGeoHA.zst_ownS] at ha'
  exact ha'.asg _ hmem σ.2 (hσ.trans (huU.trans ((inner_decreasing L e hm).trans (next_after e m))))

end QAAligned
