import imbrie.QFTyIPC
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUFinPKB
import imbrie.QUGSepHist
import imbrie.QUGSepT1
import imbrie.QULmGhost

/-! # QFTyITest · the birth tests below a clock from the T1 premises (QA workflow, round 2, worker W-B)

Log: `imbrie/QF_TYI_Test_log.md`. New file; nothing existing is edited.

Headline: **`QFTyITest.testsOfPrem`** : `QFTyIPC.TestsOfPremStmt Crec P`.

Route: from the four premises `QFTyIPC.PremAt … k` the two runs of a row witness are built as
`QULb.TwoRunsR … k` (horizon `k` instead of `j + 1`: `twoRunsAt`, using `crunCR_wit_lt`, `crunCR_loc_lt`, the
horizon-`N` forms of `QULb.crunCR_wit`, `QULb.crunCR_loc`), giving GLOC's `BirthLoc` at the births of clocks `< k`
(`lam_lt`, the proof of `QULm.gateLocT1_ofG`, ghost case from the `interC` fields), and the transfer of
`QPRLVGate.tests_of` (`testsLt_of_lam`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyITest

open ImbrieModel PX PX.RS QPRun
open QPT1Def QPT1Price QPRLT1 QUGSep QFTyIPC

section Generic
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
  {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The witness's run at horizon `N ≤ j + 1`: `QULb.crunCR_wit` with `N` for `j + 1`. -/
theorem crunCR_wit_lt {Ks Kms : ℕ → Finset (Fin L)} {N : ℕ} (_hN : N ≤ j + 1)
    (hW : RowWit F par' γ L e r ω H μ j)
    (h : QULb.CRunCGR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H Ks Kms N)
    (hm : ∀ k < N, Margin (Ks (k + 1)) (Kms k) (gk F.par k)) :
    QULb.CRunCR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H Ks Kms N := by
  have hA := admG_wit hW
  exact h.toCRunCR (sepList_of_adm hA) hA.1 (fun β hβ => (hA.2.2 β hβ).BS)
    (fun k _ => cells_disjoint_adm hA (k + 1)) (fun β hβ _ => glen_wit hW hβ) hm

/-- The local run at horizon `N ≤ j + 1`: `QULb.crunCR_loc` with `N` for `j + 1`. -/
theorem crunCR_loc_lt {Ks Kms : ℕ → Finset (Fin L)} {N : ℕ} (hN : N ≤ j + 1)
    (hW : RowWit F par' γ L e r ω H μ j)
    (h : QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      Ks Kms N)
    (hm : ∀ k < N, Margin (Ks (k + 1)) (Kms k) (gk F.par k)) :
    QULb.CRunCR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) Ks Kms N := by
  have hA := admG_wit hW
  have hl := sep_loc hW
  have hs := decH_sorted r.1
  exact h.toCRunCR hl hs (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (fun k hk => cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA
      (sepList_of_adm hA) hs hl (fun β => mem_loc hW))
    (fun β hβ _ => glen_wit hW ((mem_loc hW).1 hβ).1) hm

/-- **The two runs of a row witness at horizon `k < j + 1` from the premises `PremAt … k`.** -/
theorem twoRunsAt {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (mK : ∀ L e j k, Km L e j k ⊆ K L e j k) (Km1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k)
    (margin : ∀ L e j k, Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k))
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1)
    (hP : PremAt F par' γ K Km L e r ω H μ j k) :
    QULb.TwoRunsR par' (WT F par' γ ω) (WT F par' γ (QPLR.wL e ω)) (F.D L) ω (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) H (decH r.1)
      (K L e j) (Km L e j) k :=
  ⟨QULb.CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2
      (crunCR_wit_lt hk.le hW
        (QULb.cRunCGR_wit hLg hW ⟨mK L e j, Km1 L e j, fun k' hk' => hP.1 k' (by omega)⟩)
        (fun k' _ => margin L e j k')),
    QULb.CRunR.ofC rfl (decH_sorted r.1) (QUGSep.hAL_wit hW)
      (crunCR_loc_lt hk.le hW ⟨mK L e j, Km1 L e j, hP.2.1⟩ (fun k' _ => margin L e j k')),
    fun k' hk' => hP.2.2.1 k' hk', fun k' hk' => hP.2.2.2 k' hk'⟩

/-- **The spectra of the birth matrices agree at the births of clocks `< k`** (the positive-`L` branch of
`QULm.gateLocT1_ofG`, at horizon `k`; the ghost case from the `interC` fields of the clock `β.k` of both runs). -/
theorem lam_lt {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (mK : ∀ L e j k, Km L e j k ⊆ K L e j k) (Km1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k)
    (margin : ∀ L e j k, Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k))
    (G : QULm.GateMarginp F par' γ Km)
    (hW : RowWit F par' γ L e r ω H μ j) (hL : 0 < L) {k : ℕ} (hk : k < j + 1)
    (hP : PremAt F par' γ K Km L e r ω H μ j k)
    {β : PX.FH.BirthRec} (hβ : β ∈ (H.restrict (Qiv e)).before (j + 1)) (hβk : β.k < k)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e) :
    I1WRun.lam (birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
            (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) =
        I1WRun.lam (birthOp (WT F par' γ ω).P
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) := by
  by_cases hB : (clip L β.B).Nonempty
  · have hS := G.loc L e r ω H μ j hW hL β hβ hbox hB
    exact QPGLoc.lam_eq_of_birthLoc (by rfl)
      ((twoRunsAt hLg mK Km1 margin hW hk hP).birthLoc β.k hβk (c := (β.C, β.B, β.S))
        (QPLR.trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
        (QPLR.trips_of_mem (QPLR.mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS) _ _
  · have hw : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).ori q).I.Nonempty :=
      fun q => ((hP.1 β.k (by omega)).interC.1.ival q).2
    have hl : ∀ q, ((FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)).ori q).I.Nonempty :=
      fun q => ((hP.2.1 β.k hβk).interC.1.ival q).2
    have hCB : β.C.Sub β.B := (hW.2.1.recs β (QPRLVGate.mem_of_before_restrict hβ)).CB
    rw [QULm.birthOp_ghost _ _ hB hCB hl, QULm.birthOp_ghost _ _ hB hCB hw]

/-- **The transfer of `QPRLVGate.tests_of` at the births of clocks `< k`.** -/
theorem testsLt_of_lam (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ}
    (hlam : ∀ β ∈ (H.restrict (Qiv e)).before (j + 1), β.k < k →
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      I1WRun.lam (birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
            (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) =
        I1WRun.lam (birthOp (WT F par' γ ω).P
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
          (clip L β.B) (clip L β.S)) :
    TestsLt F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e k := by
  intro j' hj' q hq hbox
  obtain ⟨β, hβ, rfl, rfl⟩ := QPRLVGate.mem_decH hW.2.2.2.2.2.1 hq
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
      (I1TAdm.mem_birthsAt.2 ⟨β, QPRLVGate.mem_of_before_restrict hβ, rfl, rfl⟩) ?_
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
    show PX.RP.rad ω' (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (β.k + 1)) / 2 =
      PX.RP.rad ω (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (β.k + 1)) / 2
    rw [hω', QPRLVGate.rad_ofBox ω hbox']
  have hg0 : 0 < I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r (QPT2Moment.sample (coords e) ω)
          β.k)).st.k β.S := by
    rw [hg]; exact hgap.1
  have hl := hlam β hβ hj' hbox'
  exact QPRLVGate.gapOK_transfer (Z' := FC.wPassC par' (WT F par' γ ω')
    (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) (q := (β.C, β.B, β.S))
    hgap hg0 hg.le hl

/-- **Generic form of (W-B)**: the tests below `k` from the premises at clock `k`, for any rule family with a
legal run, families with the inclusion/margin facts, and the gate margin. -/
theorem testsLt_of_prem {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (mK : ∀ L e j k, Km L e j k ⊆ K L e j k) (Km1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k)
    (margin : ∀ L e j k, Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k))
    (G : QULm.GateMarginp F par' γ Km)
    (hW : RowWit F par' γ L e r ω H μ j) (hL : 0 < L) {k : ℕ} (hk : k < j + 1)
    (hP : PremAt F par' γ K Km L e r ω H μ j k) :
    TestsLt F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e k :=
  testsLt_of_lam hW fun _ hβ hβk hbox => lam_lt hLg mK Km1 margin G hW hL hk hP hβ hβk hbox

end Generic

/-! ## The F3g instance -/

open QXFinal3 in
/-- **(W-B) The tests below `k` at the sample from the T1 premises at clock `k`** (the frozen
`QFTyIPC.TestsOfPremStmt`). -/
theorem testsOfPrem {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) :
    QFTyIPC.TestsOfPremStmt Crec P := by
  intro γ hγ L e r ω H μ j hW hL k hk hP
  exact testsLt_of_prem (QXFinal.legal_X P.densityBound hγ)
    (fun L e j => QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j)
    (fun L e j => QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j)
    (fun L e j k => QULk.margin 0 _ _ QULq.gdB L e j k)
    (QULm.gateMargin_inner (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P QUConst.qStar).par) QULq.gdB)
      (QULq.hB_F3B P.densityBound (QPConstEx.epsOf γ) (le_refl 4000) (by omega)))
    hW hL hk hP

end QFTyITest
