import imbrie.QAGaugeAlignedOriginal
import imbrie.QAGaugeAlignedPinch
import imbrie.QAAlignedWeights
import imbrie.QAGaugeWindowRead

/-! # Reading the positive sector from the protected interior -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

section
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : QPT2Cat.T2Class} {C : I1BRun.Consts} {dstar : ℝ}

theorem window_post {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {r : QPT2Cat.KRow}
    (hr : QPRLT2.RowOK F γ L ω j i r)
    (hd : QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB r.t ≤
      PX.RP.reach F.bp (F.P γ) (j + 1) + 1) :
    QPRLV2Row.winSites L r.I ⊆ QAGauge.postBox L (QPT2Cover.key F γ ω L j i) r.t := by
  intro x hx
  have hwin := (Finset.mem_filter.1 hx).2
  have hk : (QPT2Cover.St F γ ω L j).k = 1 + j := PX.RP.runStW_clock _ _ _ _ _ _ j
  refine QULd.ctx_inner (s := 0) (QULd.icc_boxG_sub_Qu L ω j i) ?_ ?_ ?_
  · rw [hk, Nat.add_comm 1 j, QULd.reach_Pr]
    omega
  · have := hr.2.1
    omega
  · have := hr.2.2
    omega

def VisibleCost (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length) : Prop :=
  let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
  let Pr := QPFRowRad.JointP (QAGauge.Box.dom T F γ L e c) (Pl.d.pivot (Pl.d.group v))
  let S := QPDR.piv (Pl.d.pivot (Pl.d.group v))
  let ε := (F.P γ).ε
  ∀ (Wc us Cφ r : ℝ) (M : ℕ), 0 ≤ Wc → 0 ≤ r → 1 ≤ us - r * M / 2 → 0 < Cφ → 1024 + Cφ ≤ M →
    ∀ x y, Pr x y →
      let w := (pair ρ x y).rA ρ.clock
      let w' := (pair ρ x y).rB ρ.clock
      ∀ E : I1RLDefs.LocIso (QUNear.UL L) w.Y w'.Y, QAGauge.MotionOn (inner L e ρ.clock) Wc ε us S
        (QFEgNeed.phiDist (fun k : ρ.κ => k.1.1) Cφ) (fun k => |x k - y k|) E →
        |∑ j ∈ QAGauge.posSet w.Y, QFEgNeed.dRow (ρ := ρ) w w' E j| ≤
          QPDRA2.rho S
            (fun k => QAGauge.posContribution Wc ε us r M (512 * QPGeoFz.floorK C dstar (Pl.kind v k))) x y

theorem from_original (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (sp : ℕ → ℝ) (hb : QAAligned.OriginalBound sp Pl v)
    (hw : QPRLV2Row.winSites L (c.rows.get v).I ⊆ QAGauge.postBox L e (c.rows.get v).t)
    (hd : let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
          ∀ x, QLPass.AllDiam (617 * QPConstEx.aT (ρ.clock+1)) (QRD7.runAG ρ x ρ.clock).Y)
    (hlc : ∀ z ∈ QAGauge.Box.dom T F γ L e c,
      QRD7.LocRunHypG (QPFRow.rowII T F γ L e c (c.rows.get v)) z)
    (hgr : let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
           ∀ x ∈ QAGauge.Box.dom T F γ L e c, ∀ y ∈ QAGauge.Box.dom T F γ L e c,
             ∀ k ≤ ρ.clock, ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y k) ((pair ρ x y).rB k)) :
    VisibleCost Pl v := by
  let h := c.rows.get v
  unfold VisibleCost
  intro ρ Pr S ε Wc us Cφ r M hW hr0 hus hC hM x y hxy w w' E he
  let V := QAGauge.affectedSites L h
  have hx' : QAGauge.Original V w.Y :=
    QAGauge.original_run (ρ := ρ) (QPFRow.ownG ρ x) (fun _ _ => false) x ρ.clock
      (fun _ hk => (checked_own (hlc x hxy.1)).split hk V)
  have hy' : QAGauge.Original V w'.Y :=
    QAGauge.original_run (ρ := ρ) (pair ρ x y).R1 (fun _ _ => false) y ρ.clock
      (fun _ hk => (checked_other (hlc y hxy.2.1) (hgr x hxy.1 y hxy.2.1)).split hk V)
  refine QAGauge.positive_on (ρ := ρ) (w := w) (w' := w') (x := x) (y := y) E he ?_
    (fun k hk => hb x hxy.1.1 w'.Y hy' E k hk Wc us Cφ r M hW hr0 hus hC hM) E
  intro a ha
  obtain ⟨p,s,α,I,hk⟩ := (Finset.mem_filter.1 ha).2.1
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 (QAGauge.visible_original (T := T) (F := F) (γ := γ) (e := e)
    (c := c) (sp := sp) (h := h) E hx' hy' ha hk)
  have hza : z ∈ I1RLDefs.aSupp w.Y a := by
    refine Finset.mem_union_right _ ?_
    rw [hk,I1RLDefs.kindSupp]
    exact Finset.mem_insert_of_mem hz
  intro b hba
  exact reach_inner z (hw (QAGauge.affected_win hz')) b (hd x a z hza b hba) (hd x a b hba z hza)

end

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem visible_cost (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB (T₀) (F₀) γ 0 4000)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → FH.BirthRec → Prop) (C : I1BRun.Consts) (hbox : 2 ≤ C.Cbox)
    (dstar : ℝ) :
    QAGauge.Box.Kept (F₀) γ cut fun L e n c =>
      let G := QAWide.geo (F₀) γ ι
      ∀ Pl : QPBXTCCert.Plan (T₀) (F₀) γ L e n c C dstar, QPBXTCCertP.AdmP G Pl →
        ∀ v o, QPBXTCCertP.OwnAt G Pl v o → VisibleCost Pl v := by
  intro L ω j i t hcap u hu hne keep hlt G Pl hP v o ho
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key (F₀) γ ω L j i
  let c := QPBXTCCert.recC (F₀) γ L ω j i pv keep u
  let h := c.rows.get v
  let sp := fun _ : ℕ => (0 : ℝ)
  have hr := List.get_mem c.rows v
  have hb := QAAligned.allRec_originalBound sp ι C hbox dstar P QUConst.qStar
    (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ cut hs hl
    L ω j i t hcap pv u hu hne keep Pl hP v o ho
  let ρ := QPFRow.rowII (T₀) (F₀) γ L e c h
  have hlc : ∀ z ∈ QAGauge.Box.dom (T₀) (F₀) γ L e c, QRD7.LocRunHypG ρ z := fun z hz =>
    QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u h
      (hlt h hr).le hz.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u hz.1)
  have hc := hlt h hr
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hrow := QPBXTCStop.rowOK_of_allCx (F₀) γ cut (QPBXTCStop.rowsAllCx_of_every _ _ _
    (QPBXTCStop.rowsAll_every_of_legal hL (QUTreeF3.s_le_F3g (Crec := Crec) P QUConst.qStar γ)))
    hcap hu pv keep h hr
  have hwin := QULt.hWB_F3 P.densityBound (QPConstEx.epsOf γ) (r0 := 0) (cp := 4000) le_rfl
    (by norm_num) j (h.t+1) (by omega) hc
  have hw : QPRLV2Row.winSites L h.I ⊆ QAGauge.postBox L e h.t :=
    window_post hrow ((QULk.dKm_le_dK_succ _ _ _ _ _).trans ((Nat.le_add_right _ _).trans hwin))
  refine from_original Pl v sp hb hw ?_ hlc (fun x hx y hy =>
    (kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt h hr x hx y hy).1)
  intro ρ₀ x
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u sp h x h.t
      (Nat.le_succ_of_le (hlt h hr).le)
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY (F₀).bp ((F₀).P γ) (F₀).par ((F₀).n γ) ω 0 ((F₀).plus L) ((F₀).D L) j) :=
    QUBxRowsRef.recSt_hist (F₀) γ L ω j i _
  obtain ⟨E'⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := QPFRow.ownG ρ x) (cn := fun _ _ => false) hR.start.k hR.hs hR.valid
      hR.start.roster.st.pendGF h.t |>.1
  apply QULk.allDiam_of_rIso E'
  change QLPass.AllDiam _
    (QPLR.fZ (QPT1Def.WT (F₀) (T₀).fp γ (ρ.emb x)) ((F₀).D L) (QPFRow.start ρ x) I1Geom.reg0 c.hist h.t)
  rw [QRLE.WT_eq_wpar (T₀) (F₀) γ _ rfl,hh]
  exact QULt.allDiam_formalCg P QUConst.qStar (L := L) hL hA (QPT2Code.QIv e) (ρ.emb x)
    (QPT2Cat.maskFn (QPT2Cat.Qu e) c) h.t

end QAAligned
