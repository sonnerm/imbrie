import imbrie.QAAlignedTerminal
import imbrie.QAGaugeAlignedRun
import imbrie.QAGaugeDomainKept

/-! # Tracked shifts and terminal identities on every selected row -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem window_inner {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {r : QPT2Cat.KRow} (hr : QPRLT2.RowOK F γ L ω j i r)
    (hd : QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB r.t ≤
      PX.RP.reach F.bp (F.P γ) (j + 1) + 1) :
    QPRLV2Row.winSites L r.I ⊆ inner L (QPT2Cover.key F γ ω L j i) r.t := by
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

theorem audit (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c

      ∀ x ∈ D, ∀ y ∈ D, ∀ o, QAGauge.Track.Scope c.hist r.t o → Tail T₀ F₀ γ L e c r x y o →
        let t := pair ρ x y
        let w := t.rA ρ.clock
        let w' := t.rB ρ.clock
        let G := QAGauge.insideS0 L c r
        let B := roster ρ x y (QAGauge.afterZone L e) G o
        let a := marks ρ x y G o x y
        let lead := QPBXTCCertP.OwnW.lead (QRM11.prov T₀ F₀ γ) L e c r o
        Controls t ρ.clock B a ∧ Sectors t ρ.clock B G (QAGauge.afterZone L e) ∧
        (∀ pl, QAGauge.Track.Visible t B a ρ.clock (ρ.u pl) (ρ.u' pl)) ∧
        (∀ E : I1RLDefs.LocIso (QUNear.UL L) w.Y w'.Y,
          ∑ i ∈ (QAGauge.Track.pre t B a ρ.clock).rest, QFEgNeed.dRow (ρ := ρ) w w' E i =
            lead y - lead x - a.signal (ρ.u w.Y.st.plus) (ρ.u' w.Y.st.plus)) := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy o ho ht
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)
  have hloc : ∀ z ∈ D, QRD7.LocRunHypG ρ z := fun z h =>
    QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u r
      (hlt r hr).le h.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u h.1)

  have hc : r.t < j := hlt r hr
  have hL := QXFinal.legal_X P.densityBound hγ
  have hrow := QPBXTCStop.rowOK_of_allCx F₀ γ cut (QPBXTCStop.rowsAllCx_of_every _ _ _
    (QPBXTCStop.rowsAll_every_of_legal hL (QUTreeF3.s_le_F3g (Crec := Crec) P QUConst.qStar γ))) hcap hu pv keep r hr
  have hwin := QULt.hWB_F3 P.densityBound (QPConstEx.epsOf γ) (r0 := 0) (cp := 4000) le_rfl
    (by norm_num) j (r.t+1) (by omega) hc
  have hk : QAGauge.affectedSites L r ⊆ inner L e r.t := by
    refine QAGauge.affected_win.trans (window_inner hrow ?_)
    exact (QULk.dKg_le_dKm _ _ _ _ _).trans ((QULk.dKm_le_dK_succ _ _ _ _ _).trans
      ((Nat.le_add_right _ _).trans hwin))
  have hd := (QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0)
    r x (r.t+1) (Nat.succ_le_succ hc.le)).hck r.t (Nat.lt_succ_self _)
  have hZ := region hγ cut hl L ω j i t hcap pv u hu hne keep r hr
  have hA := hZ x (QPFRow.ownG ρ x)
  have hB := checked_other (hloc y hy) (kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy).1
  exact ⟨plan_conditions (hR x) (QUDRFin.legal_F3g P QUConst.qStar hγ) (hloc x hx) hA ho,
    sectors (checked_own (hloc x hx)) hB hA (hZ y _),
    fun pl => plan_visible (hR x) (hloc x hx) hA ho (fun _ hj => QAGauge.Track.covers_S0 hj)
      (changes T₀ F₀ γ e hk c pl),
    terminal ho hk hR hd.regDisj (hloc x hx) (hloc y hy) hA hB ht⟩

end QAAligned
