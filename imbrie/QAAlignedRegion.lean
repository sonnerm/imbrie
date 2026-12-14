import imbrie.QAAlignedFloors
import imbrie.QAEncoderDirectCover
import imbrie.QAGaugeZoneGeometry

/-! # Assignment and guard margins for arbitrary aligned providers -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

variable {ρ : QPFRow.FormalRow} {y : ρ.κ → ℝ}

structure Region (ρ : QPFRow.FormalRow) (z : ρ.κ → ℝ) (R : QUO2aRun.Prov ρ.L)
    (K V : ℕ → Finset (Fin ρ.L)) : Prop where
  sub : ∀ j < ρ.clock, V j ⊆ K j
  asg : ∀ j < ρ.clock, QULh.AsgMR (QPFRow.W ρ z).P
    (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R (fun _ _ => false) z j))
    (I1OpRun.birthsAt ρ.hist j) (V j)
  step : ∀ j < ρ.clock, K (j+1) ⊆ QUSv.zoneStep (V j) (I1OpRun.birthsAt ρ.hist j)

theorem next_space (k : ℕ) :
    QAGauge.afterDepth k + 2 * QUGSep.gk QPConstEx.parT k ≤
      QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB (k+1) := by
  unfold QAGauge.afterDepth
  rw [QULq.dKg_succ_B (by decide) (by decide), QULk.gk_parT']
  cases k with
  | zero =>
    rw [QULk.ST_zero, QPConstEx.aT_one]
    have h : QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB 0 = 185161 := rfl
    omega
  | succ k =>
    rw [QULq.dKm_succ_B (by decide) (by decide), QULk.ST_succ, Nat.add_assoc k 1 1, show 1+1=2 from rfl]
    have hm : QPConstEx.aT (k+1) ≤ QPConstEx.aT (k+2) :=
      QPConstEx.aT_strictMono.monotone (Nat.le_succ (k+1))
    omega

theorem inner_step (e : CD.Key) (k : ℕ) {bs : List QUO2aRun.Trip}
    (hl : ∀ τ : I1OpStep.TIx L bs, (I1VCompose.tS τ).len ≤ QUGSep.gk QPConstEx.parT k) :
    inner L e (k+1) ⊆ QUSv.zoneStep (QAGauge.afterZone L e k) bs := by
  refine QUSv.box_sub_zoneStep (next_after e k) ?_ hl
  intro x hx
  exact QULd.margin_inner (QPT2Cat.Qu e) _ _ x (QULd.inner_anti (next_space k) hx)

theorem transport_asg {j : ℕ} (hR : QFInrRegDef.RowRegII ρ y ρ.clock)
    (R S : QUO2aRun.Prov ρ.L) {V : Finset (Fin ρ.L)}
    (h : QULh.AsgMR (QPFRow.W ρ y).P
      (FC.wPassC ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R (fun _ _ => false) y j))
      (I1OpRun.birthsAt ρ.hist j) V) :
    QULh.AsgMR (QPFRow.W ρ y).P
      (FC.wPassC ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ S (fun _ _ => false) y j))
      (I1OpRun.birthsAt ρ.hist j) V := by
  have hr := fun r => (QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ y) (D := ρ.F.D ρ.L)
    (ω := ρ.emb y) (o := 0) (Y0 := QPFRow.start ρ y) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := r) (cn := fun _ _ => false) hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF j).2
  obtain ⟨a⟩ := hr R
  obtain ⟨b⟩ := hr S
  exact h.rIso (a.trans b.symm)

theorem region (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QPBXTCCertP.AllRec F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      ∀ z R, Region ρ z R (inner L e) (QAGauge.afterZone L e) := by
  intro L ω j i t hcap pv u hu hne keep r hr ρ z R
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  let p := QFEgNeed.baseFr (QRRA.routeAC ρ) z
  have hR : QFInrRegDef.RowRegII ρ z ρ.clock :=
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (QRM12ZC.row_clock_le hu pv keep hr))
  have hz := (QAGauge.allRec_zoneGeometry (fun _ => 0) P QUConst.qStar hγ cut hl L ω j i t hcap pv u hu hne keep r hr).2 z p (fun _ _ => false)
  refine ⟨fun k _ => (QAGauge.after_post e k).trans (post_sub L e k),
    fun k hk => transport_asg (j := k) hR (QUO2aRun.frzProv p) R (hz.asg k hk), ?_⟩
  intro k _
  obtain ⟨g,hA⟩ := QPBX.adm_rHY (QXFinal.legal_X P.densityBound hγ) hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY (F₀).bp ((F₀).P γ) (F₀).par ((F₀).n γ) ω 0 ((F₀).plus L) ((F₀).D L) j) :=
    QUBxRowsRef.recSt_hist F₀ γ L ω j i _
  change inner L e (k+1) ⊆ QUSv.zoneStep (QAGauge.afterZone L e k) (I1OpRun.birthsAt c.hist k)
  rw [hh]
  exact inner_step e k (QAGauge.guard_restrict hA (QPT2Code.QIv e) L k)

end QAAligned
