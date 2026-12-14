import imbrie.QFT2sR3Frz

/-! # QFT2sClsTests · `QFT2sR3Frz.ClsTestsStmt` reduced to the gap clause of the class run below the clock

Step2 (Sonnet), Task B. New file; nothing existing is edited. Log: `QR_STEP2_log.md`.

`ClsTestsStmt` says: at the class point `ext (QuC e) ω`, every birth of the canonical local run at a clock `< k`
whose box lies in the residual window passes `GapOK`. The canonical local run at the class point is the class run
(`QRGC.clsTestsIn_of_domRGap`'s computation: births agree at clocks `≤ j`, same mask).

**Not proved: the gap tests themselves.** `ClsGapBelowStmt` below is the second clause of `QPGateL.GapClause`
(= `QPRLT2.RLT2Hyp.tests_loc`) restricted to the births of clocks `< k` and to the step context of `ClsTestsStmt`
(`hop`). In the tree `tests_loc` at `F3g` is obtained from the class step `ClsStepB` (`QULt.t2_rl_F3Lg`), i.e. from
the output of the induction this statement is an input of; no clockwise (below `k`) form is in the tree. The
reduction `clsTests_of_gapBelow` is proved (no `sorry`); `ClsGapBelowStmt` is OPEN.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open QXFinal3

namespace QFT2sClsTests

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QPMR2 PX.FC QPT2Cat QPT2Cover QPT2Code QPRLT2 QPRLK QRM12ZL
open QRD3B (OpInAt)

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN fact (the clockwise form of `RLT2Hyp.tests_loc`).** In the step context of `ClsTestsStmt` (capped shell,
class with the actual local data, class operator clauses below `k`), every birth of `c.hist` at a clock `m < k` whose
box lies in `Qu e` passes `GapOK` at the state after the completed pass of its clock in the class run at
`ext (QuC e) ω`. -/
def ClsGapBelowStmt (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
    1 ≤ j → CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
    LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      ∀ m < k, ∀ b ∈ I1OpRun.birthsAt c.hist m,
        QUBxRowsRef.bbox (F3g Crec P q) γ L m b.2.2 ⊆ Qu (key (F3g Crec P q) γ ω L j i) →
          I1WAgree.GapOK (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
            (FC.wPassC (T3g Crec P q).fp
              (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
              (frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
                (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) m)) b

/-- **`ClsTestsStmt` from the clockwise gap clause.** -/
theorem clsTests_of_gapBelow (P : DisorderLaw) (q : Par) (γ : ℝ) (hγ : (F3g Crec P q).InRange γ)
    (h : ClsGapBelowStmt Crec P q γ) : QFT2sR3Frz.ClsTestsStmt Crec P q γ := by
  intro L ω j i t hj hf c hc k hk hk1 hop j' hj'k b hb hbox
  have hu : AJGood.UnitBox ω := hf.1
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW : RowWit (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j :=
    QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
      (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hdec := decH_of_rowWit hW
  have hϑ : (T3g Crec P q).ϑ = (T3g Crec P q).fp.ϑ := rfl
  have hj' : j' ≤ j := by omega
  have hbirth : ∀ k' ≤ j, birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j
      (key (F3g Crec P q) γ ω L j i)).1) k' = birthsAt c.hist k' := by
    intro k' hk'
    rw [hc.1, hdec]
    unfold locHist
    exact (birthsAt_restrict_le hQ _ hk').symm
  have hbc : b ∈ birthsAt c.hist j' := by rw [← hbirth j' hj']; exact hb
  have hm := QRCC0.maskFn_eq_maskL hc (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hrun : runT (F3g Crec P q) (T3g Crec P q).fp γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskL (key (F3g Crec P q) γ ω L j i) (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
      (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) j' =
      frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) j' := by
    rw [frun_eq_runT (T3g Crec P q) hϑ, hm]
    unfold runT FC.wRunPC
    exact QRM12ZL.wRunC_births (fun k' hk' => hbirth k' (by omega))
  rw [hrun] at hbox ⊢
  rw [← QPGateL.wpar_eq hϑ]
  have hk2 : (FC.wPassC (T3g Crec P q).fp
      (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) j')).st.k = j' + 1 := by
    show (frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) j').Y.st.k = j' + 1
    unfold frun FC.wRunPC
    rw [QPRLBox.clock_wRunC]
    have h1 : (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
      ((F3g Crec P q).plus L)).st.k = 1 := rfl
    omega
  exact h L ω j i t hj hf c hc k hk hk1 hop j' hj'k b hbc (by
    unfold QUBxRowsRef.bbox
    rw [← QPGateL.wpar_eq hϑ, hk2] at hbox
    exact hbox)

end F3g

end QFT2sClsTests

