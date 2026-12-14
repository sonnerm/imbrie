import imbrie.QFTyIR3
import imbrie.QCCert
import imbrie.QCIso
import imbrie.QPConstExCut
import imbrie.QPConstExPre
import imbrie.QPD4Price
import imbrie.QPD4PriceT
import imbrie.QPD4Wit
import imbrie.QPRLKRow
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRLVGate
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QXFinal3

/-! # QFTyICns · Type I, round 3, worker A: the consumer of the restricted T1 pair

Log: `imbrie/QF_TYI_Cns_log.md`. New file; nothing existing is edited.

Headline **`QFTyICns.priceOfT1W`** : `QFTyIR3.PriceOfT1WStmt Crec P`, i.e. `PriceIg` from the restricted pair
(`QFTyIR3.PrinLocT1W`, `QFTyIR3.GateLocT1W` at a family `Φ γ` with `CanonOK`) and `QFTyITop.RadDLeaf`.

All bodies are copies of the existing ones with the restricted pair:
* `testsW_of` = `QRD4O.testsG_of` (premise `GoodG` replaced by `Φ`);
* `rowCert_firstW` = `QCCert.rowCert_first` (the certificate is taken directly on `rowEvC''`, through
  `QPD4.rowCert_of_freeC`, so no `rowCert_mono` is needed);
* `mem_dStar_of_witnessCW`, `rowsLate_of_radCW`, `rowsLate_dStarCW` = `QRD4O.*CG` with `QFTyIR3.mem_window_ofW`;
* `rows_of_lateCgW` = `QRD4.rows_of_lateCg`; `rowsLateC_qStar_noChartgW` = `QFTyITop.rowsLateC_qStar_noChartg`;
* `priceIg_of_t1W` = `QFTyIAudit2Q.priceIg_of_t1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyICns

open ImbrieModel PX PX.RP QPRun QPT1Def QPConstEx QXFinal QXFinal2 QPT1Price QPT1PriceRow QPRLT1 QXFinal3 QPRLK QPD4
  QCCert QCIso

/-! ## 1. The birth tests from the restricted gate -/

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Φ : QFTyIR3.WPred}

open QPRLVGate in
/-- **`QRD4O.testsG_of` at the witnesses of `Φ`** (`BirthTestsIn` of the local run from `GateLocT1W`). -/
theorem testsW_of (G : QFTyIR3.GateLocT1W F par' γ Φ) : QFTyIR3.TestsW F par' γ Φ := by
  intro L e r ω H μ j hW hgood k q hq hbox
  obtain ⟨β, hβ, rfl, rfl⟩ := mem_decH hW.2.2.2.2.2.1 hq
  set ω' := ofBox e (QPT2Moment.sample (coords e) ω) with hω'
  have hk1 : (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)).st.k =
      β.k + 1 := QPRLBox.clock_runT F par' γ L ω' (maskL e r) (decH r.1) β.k
  have hk2 : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k = β.k + 1 :=
    QPRLBox.clock_runT F par' γ L ω μ H β.k
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e := by
    rw [hk1] at hbox
    exact hbox
  have hgap : I1WAgree.GapOK (WT F par' γ ω) ω 0
      (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) (β.C, β.B, β.S) := by
    refine hW.2.2.2.1 β.k (β.C, β.B, β.S)
      (I1TAdm.mem_birthsAt.2 ⟨β, mem_of_before_restrict hβ, rfl, rfl⟩) ?_
    rw [hk2]
    exact hbox'
  have hg : I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r (QPT2Moment.sample (coords e) ω)
          β.k)).st.k β.S =
      I1WRun.gB (WT F par' γ ω) ω 0 L
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k β.S := by
    have hk1' : (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r
        (QPT2Moment.sample (coords e) ω) β.k)).st.k = β.k + 1 := hk1
    rw [hk1', hk2]
    show rad ω' (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (β.k + 1)) / 2 =
      rad ω (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (β.k + 1)) / 2
    rw [hω', rad_ofBox ω hbox']
  have hg0 : 0 < I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r (QPT2Moment.sample (coords e) ω)
          β.k)).st.k β.S := by
    rw [hg]; exact hgap.1
  have hl := G.lam L e r ω H μ j hW hgood β hβ hbox'
  exact gapOK_transfer (Z' := FC.wPassC par' (WT F par' γ ω')
    (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) (q := (β.C, β.B, β.S))
    hgap hg0 hg.le hl

end Gate

/-! ## 2. Certificates from the restricted pair -/

section Generic
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Φ : QFTyIR3.WPred}

/-- **The certificate of a first-clock canonical row, on `rowEvC''`** (`QCCert.rowCert_first` ported). -/
theorem rowCert_firstW (hΦ : QFTyIR3.CanonOK F par' γ Φ) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : QFTyIR3.PrinLocT1W F par' γ Φ) (tests : QFTyIR3.TestsW F par' γ Φ)
    (hpre : QPDRL.FirstStmt F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (meas : MeasurableSet
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (hr : (rowBaseC'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e = 0) :
    Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  obtain ⟨R⟩ := firstRow_ae hpre (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0
  exact rowCert_of_freeC K hK hε0 hε1 hκ hq (Dr'' F par' γ L e n r)
    (fun ω hω => QFTyIR3.mem_window_ofW hΦ Pr tests hω) meas
    (QCPair.FreeRowPair.toRad (QPDRA2.FreeRowAe.toPair R (Dr''_sub F par' γ L e n r))
      (Dr''_sub F par' γ L e n r))

/-- **`QRD4O.rowsLate_of_radCG` from the restricted pair.** -/
theorem rowsLate_of_radCW (hΦ : QFTyIR3.CanonOK F par' γ Φ) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : QFTyIR3.PrinLocT1W F par' γ Φ) (tests : QFTyIR3.TestsW F par' γ Φ)
    (D : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → Set (coords e → ℝ))
    (hwit : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → ∀ ω ∈ rowBaseC'' F par' γ L e n r,
      QPT2Moment.sample (coords e) ω ∈ D L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (D L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (D L e n r) (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  intro L e n r hr h0
  have hwin : ∀ ω ∈ rowBaseC'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
    fun ω hω => ⟨hwit L e n r h0 ω hω, (QFTyIR3.mem_window_ofW hΦ Pr tests hω).2⟩
  rcases rad L e n r hr h0 with ⟨⟨R⟩⟩ | ⟨⟨R⟩⟩
  · exact rowCert_of_freeC K hK hε0 hε1 hκ hq _ hwin (meas L e n r h0) R
  · exact rowCert_of_coreC K hK hε0 hε1 _ hwin (meas L e n r h0) R

end Generic

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ C0 θ0 β' : ℝ} {Kc : Count.Consts} {Φ : QFTyIR3.WPred}

/-- **`QRD4O.mem_dStar_of_witnessCG` from the restricted pair.** -/
theorem mem_dStar_of_witnessCW (hΦ : QFTyIR3.CanonOK F par' γ Φ)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : QFTyIR3.PrinLocT1W F par' γ Φ)
    (tests : QFTyIR3.TestsW F par' γ Φ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgreeC F par' γ L e n r) {ω : Disorder}
    (hω : ω ∈ rowBaseC'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈ QCDom.DStar F par' γ L e n r := by
  refine ⟨(QFTyIR3.mem_window_ofW hΦ Pr tests hω).1, fun k hk => ?_⟩
  obtain ⟨j, hsub, hkk, hag⟩ := hW.agree ω hω k hk
  have hu : AJGood.UnitBox ω := hω.1
  exact isoAt_of_agree hkk (liveAll_zR F par' γ L e r.1 _ _ _ k)
    (QCWit.isoAt_param (P := F.Pr γ ω) rfl ((isoAt_canon h hA hu L j).mono hsub)) hag

/-- **`QRD4O.rowsLate_dStarCG` from the restricted pair.** -/
theorem rowsLate_dStarCW (hΦ : QFTyIR3.CanonOK F par' γ Φ)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : QFTyIR3.PrinLocT1W F par' γ Φ) (tests : QFTyIR3.TestsW F par' γ Φ)
    (hW : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → WitAgreeC F par' γ L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ QCDom.DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (QCDom.DStar F par' γ L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (QCDom.DStar F par' γ L e n r)
          (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) :=
  rowsLate_of_radCW hΦ K hK hε0 hε1 hκ hq Pr tests (fun L e n r => QCDom.DStar F par' γ L e n r)
    (fun L e n r h0 _ hω => mem_dStar_of_witnessCW hΦ h hA Pr tests (hW L e n r h0) hω) meas rad

end Wit

/-! ## 3. At `F3g`: rows, the `D*` chain, the price -/

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QRD4.rows_of_lateCg` from the restricted pair** (the first clock is certified on `rowEvC''` directly). -/
theorem rows_of_lateCgW {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {Φ : QFTyIR3.WPred}
    (hPar : QPMR.ParBorel q.par1) (hγ : (F3g Crec P q).InRange γ)
    (hΦ : QFTyIR3.CanonOK (F3g Crec P q) q.par1 γ Φ)
    (prin : QFTyIR3.PrinLocT1W (F3g Crec P q) q.par1 γ Φ) (tests : QFTyIR3.TestsW (F3g Crec P q) q.par1 γ Φ)
    (rows_late : ∀ L e n (r : RowKey''), (rowBaseC'' (F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P q).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P q) q.par1 γ L e n r) (tI (F3g Crec P q) γ n)
        (slopeI (F3g Crec P q) K1 γ n))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' (F3g Crec P q) q.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P q) q.par1 γ L e n r) (tI (F3g Crec P q) γ n)
        (slopeI (F3g Crec P q) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3g Crec P q).par e = 0
  · exact rowCert_firstW hΦ K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonnegg (Crec := Crec) P _)
      (QPDRAe.qm_F3_posg (Crec := Crec) P _) prin tests (QUJetLab.firstStmt_F3g hγ)
      (QPMRFinal.meas_fieldg (Crec := Crec) P q hPar γ hγ L e n r) hr h0
  · exact rows_late L e n r hr h0

/-- **`QFTyITop.rowsLateC_qStar_noChartg` from the restricted pair.** -/
theorem rowsLateC_qStar_noChartgW {P : DisorderLaw} {γ : ℝ} {Φ : QFTyIR3.WPred}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hΦ : QFTyIR3.CanonOK (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Φ)
    (prin : QFTyIR3.PrinLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Φ)
    (gate : QFTyIR3.GateLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Φ)
    (hW : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''), 0 < L →
      WitAgreeC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (radD : ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad (F3g Crec P QUConst.qStar) γ e n
          (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))) :
    ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3g Crec P QUConst.qStar) γ n) (slopeI (F3g Crec P QUConst.qStar) K1 γ n)) :=
  rowsLate_dStarCW hΦ (legal_X P.densityBound hγ) QPCI.Iso.iso_const_T K1 rfl (eps_X hγ).1 (eps_X hγ).2
    (QPDRAe.κB_F3_nonnegg (Crec := Crec) P _) (QPDRAe.qm_F3_posg (Crec := Crec) P _) prin
    (testsW_of gate)
    (fun L e n r _ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact witAgreeC_of QUFinQ.witAgree_L0
      · exact hW L e n r hL)
    (fun L e n r _ => QUDom.meas_window_dStar (QPMRStar.meas_qStarg (Crec := Crec) P γ hγ L e n r)
      (QFTyITop.isoMeas_qStarg (Crec := Crec) P γ L e r))
    radD

/-- **`QFTyIAudit2Q.priceIg_of_t1` from the restricted pair.** -/
theorem priceIg_of_t1W {P : DisorderLaw} {Φ : ℝ → QFTyIR3.WPred}
    (hΦ : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIR3.CanonOK (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ))
    (ht1 : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIR3.PrinLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ) ∧
        QFTyIR3.GateLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ))
    (hrad : QFTyITop.RadDLeaf Crec P) : QFTyIAudit2Q.PriceIg Crec P := by
  intro γ hγ L e n
  have hpos : 0 < (εX3g Crec) P QUConst.qStar :=
    εX3g_pos (C := Crec) P _ (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  have hCd : (0 : ℝ) ≤ (F3g Crec P QUConst.qStar).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3g Crec P QUConst.qStar))).Cdim
    linarith
  have hlate := rowsLateC_qStar_noChartgW hγ (hΦ γ hγ) (ht1 γ hγ).1 (ht1 γ hγ).2
    (fun L e n r hL => QFTyIWitLeaf.witAgreeLeaf Crec P γ hγ L e n r hL) (hrad γ hγ)
  have hT : T1HypC'' P (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ K1 :=
    t1HypC''_of_certs (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos
      QUConst.qStar.par1.ϑ_one (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
      (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ hpos P le_rfl).sched_P γ) hCd
      (rows_of_lateCgW QPMRStar.parBorel_qStar hγ (hΦ γ hγ) (ht1 γ hγ).1
        (testsW_of (ht1 γ hγ).2) hlate)
  exact typeIC_price (legal_X _ hγ) (consts_X _ hpos P le_rfl).tau_pos QUConst.qStar.par1.ϑ_one hT L e n

end Top

/-- **HEADLINE (A, consumer).** `PriceIg` from the restricted pair at the witnesses of any family `Φ γ` with
`CanonOK`, and `RadDLeaf`. The statement is `QFTyIR3.PriceOfT1WStmt` verbatim. -/
theorem priceOfT1W {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) :
    QFTyIR3.PriceOfT1WStmt Crec P :=
  fun _ hΦ ht1 hrad => priceIg_of_t1W hΦ ht1 hrad

end QFTyICns
