import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPMR2
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QRM12ZL

/-! # QRGCBridge · `ClsTestsIn` from the re-frozen `GapClause` (`QR_GAPC_log.md`)

`QPGateL.GapClause` now carries `GapOK` at every birth of `c.hist` whose box lies in `Q`. On `D_c^{gap}` at a
record class, the canonical local run of `ClsTestsIn` is the class run (births agree at the clocks `≤ j`,
none later; same mask), so `ClsTestsIn` is read off the new clause. No new leaf. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRGC

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QPMR2 PX.FC QPT2Cat QPT2Code QPRLT2 QRM12ZL

/-- A history cut before `n` has no births at the clocks `≥ n`. -/
theorem birthsAt_before_ge (H : I1Hist.Hist) {n k : ℕ} (hk : n ≤ k) :
    birthsAt (H.before n) k = [] := by
  unfold birthsAt PX.FH.Hist.before
  rw [List.filter_filter]
  have : (List.filter (fun β : PX.FH.BirthRec => decide (β.k = k) && decide (β.k < n)) H) = [] := by
    rw [List.filter_eq_nil_iff]
    intro β _
    by_cases h : β.k < n
    · simp [h]; omega
    · simp [h]
  rw [this]; rfl

/-- **`ClsTestsIn` from the gap clause**, generic form. At the canonical row key of the principal of key `e`
at step `j` (its history `decH` is the actual local history cut before `j + 1`), at a class with the actual local
data, every point of `D_c^{gap}` passes the birth tests of the canonical local run. -/
theorem clsTestsIn_of_domRGap {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key}
    {c : T2Class} (hϑ : T.ϑ = T.fp.ϑ) (hQ : CD.lo e + 1 ≤ CD.hi e) (hcd : LocData F γ L ω j e c)
    (hdec : decH (rKey F γ ω L j e).1 = ((QPD4.hR F γ ω L j).restrict (Qiv e)).before (j + 1))
    {x : crd (QuC e) → ℝ} (hx : x ∈ QPGateL.domRGap T F γ L e c) :
    ClsTestsIn F T.fp γ L ω j e x := by
  intro j' q hq hbox
  have hj' : j' ≤ j := by
    by_contra hlt
    rw [hdec, birthsAt_before_ge _ (by omega)] at hq
    exact absurd hq (by simp)
  have hbirth : ∀ k ≤ j, birthsAt (decH (rKey F γ ω L j e).1) k = birthsAt c.hist k := by
    intro k hk
    rw [hcd.1, hdec]
    unfold locHist
    exact (birthsAt_restrict_le hQ _ hk).symm
  have hqc : q ∈ birthsAt c.hist j' := by rw [← hbirth j' hj']; exact hq
  have hm := QRCC0.maskFn_eq_maskL hcd (rKey F γ ω L j e) rfl
  have hrun : runT F T.fp γ L (ofSample (QuC e) x) (maskL e (rKey F γ ω L j e)) (decH (rKey F γ ω L j e).1) j' =
      frun T F γ L (Qu e) c (ofSample (QuC e) x) j' := by
    rw [frun_eq_runT T hϑ, hm]
    unfold runT FC.wRunPC
    exact wRunC_births (fun k hk => hbirth k (by omega))
  rw [hrun] at hbox ⊢
  rw [← QPGateL.wpar_eq hϑ]
  have hk : (FC.wPassC T.fp (wpar T F γ (ofSample (QuC e) x)) (frun T F γ L (Qu e) c (ofSample (QuC e) x) j')).st.k
      = j' + 1 := by
    show (frun T F γ L (Qu e) c (ofSample (QuC e) x) j').Y.st.k = j' + 1
    unfold frun FC.wRunPC
    rw [QPRLBox.clock_wRunC]
    have h1 : (FC.fstartY (wpar T F γ (ofSample (QuC e) x)).P (F.n γ) (maskFn (Qu e) c) (ofSample (QuC e) x) 0 L
      (F.plus L)).st.k = 1 := rfl
    omega
  exact hx.2.2 j' q hqc (by
    unfold QUBxRowsRef.bbox
    rw [← QPGateL.wpar_eq hϑ, hk] at hbox
    exact hbox)

end QRGC
