import imbrie.QUZcRun
import imbrie.QUZiBox
import imbrie.I1RLDefs
import imbrie.I1RLReg
import imbrie.I1RLStepAux
import imbrie.I1RLStep
import imbrie.I1RLStepIso
import imbrie.QPRLV2
import imbrie.I1RLRun
import imbrie.I1RPPass
import imbrie.I1JPass
import imbrie.I1QNat
import imbrie.QLRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QUZiIv · E2 step 7: `iv (k+1)` from the zone bundle (block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 E2 item 7, §5 (b); log `imbrie/QU_ZI_log.md`.

QULi's `ivStep`/`iv_row` read the GLOBAL supports of the two formal runs (`ValSt.asup'`, `StepSt2R.osup`,
`psup`, `GuardSepR.aop/pop`), false at a collar defect on the local side. Here the same clock in zone form:

* `ivStepZ`: QULi's `ivStep` with `ValStZ` and `StepSt2Z` (QUZc's zone copies; the step part is the body of
  `QUZ.C.runVal2Z`);
* **`iv_rowZ`**: `iv (k+1)` at a row witness from `iv k`, the witness's clock (exact), the local pass in
  zone form (`PassCZ`), the zone invariants of the local formal states before and after the pass, the local
  formal assignment clauses (`AsgStZ`, from item 5 through `QULh.asgMR_of_agree`), `InterOK` of the local
  formal intermediate state, and the window. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH I1RLDefs I1RLReg I1RLStepAux I1RLStep I1RLStepIso QPRLV2

variable {L : ℕ}

section Gen
variable {P P' : Params} {D : RS.Diag L} {a : ℕ → ℕ} {Z0 Z0' : GState L} {x0 : CC} {H H' : Hist}
  {Q : PP.Iv}

open I1RLRun I1RPPass I1JPass I1QNat QLRun in
/-- **QULi's `ivStep` in zone form**: one clock of RLV from `NearOK`, `ValStZ`, `InterOK` and `StepSt2Z`. -/
theorem ivStepZ (K Km : ℕ → Finset (Fin L)) (k : ℕ) (hKQ : Km k ⊆ clip L Q) (hmK : Km k ⊆ K k)
    (hKm : K (k + 1) ⊆ Km k)
    (hnr : ∀ K' : Finset (Fin L), K' ⊆ clip L Q →
      (H.trips k).filter (fun c => decide (NearK K' c)) =
        (H'.trips k).filter (fun c => decide (NearK K' c)))
    (hcl : CellsMeet Q (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)))
    (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (hA' : ∀ r ∈ H', r.C.Sub r.B ∧ r.B.Sub r.S)
    (hm : SameMeta P P')
    (hinv : InterOK (gpassF P (opRunF P D a Z0 x0 H k)) ∧
      InterOK (gpassF P' (opRunF P' D a Z0' x0 H' k)))
    (hnear : NearOK P (Km k) (K k) (opRunF P D a Z0 x0 H k) ∧
      NearOK P' (Km k) (K k) (opRunF P' D a Z0' x0 H' k))
    {Zv Zv' Zq Zq' : Finset (Fin L)}
    (hval : QUZ.C.ValStZ P P' (Km k) (K k) Zv Zv' (opRunF P D a Z0 x0 H k) (opRunF P' D a Z0' x0 H' k))
    (hst : QUZ.C.StepSt2Z P P' (gpassF P (opRunF P D a Z0 x0 H k)) (gpassF P' (opRunF P' D a Z0' x0 H' k))
      (H.trips k) (H'.trips k) (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)) (K (k + 1)) (Km k)
      Zq Zq')
    (h : LocEq (K k) (opRunF P D a Z0 x0 H k) (opRunF P' D a Z0' x0 H' k)) :
    LocEq (K (k + 1)) (opRunF P D a Z0 x0 H (k + 1)) (opRunF P' D a Z0' x0 H' (k + 1)) := by
  obtain ⟨e, hv⟩ := h
  have hvp := QUZ.C.passVal_nearZ hm hmK hnear.1 hnear.2 e (hval.valIn e hv)
  have hKQ1 : K (k + 1) ⊆ clip L Q := hKm.trans hKQ
  have hy : Hyp P P' (gpassF P (opRunF P D a Z0 x0 H k)) (gpassF P' (opRunF P' D a Z0' x0 H' k))
      (H.trips k) (H'.trips k) (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)) (K (k + 1)) :=
    { ha := hm.a
      p2 := hinv.1.1
      p2' := hinv.2.1
      bb := hinv.1.2
      bb' := hinv.2.2
      near := hnr _ hKQ1
      a0 := trips_a0 hA k
      a0' := trips_a0 hA' k
      cells := cellsAgree_mono (partOf_cellsAgree hcl) hKQ1 }
  obtain ⟨W, hW⟩ := hst.box
  have hc := QUZ.C.stepConj_ofZ (D := D) (fRegFrom a x0 H (k + 1)).toReg (fRegFrom a x0 H' (k + 1)).toReg hy
    (hnr _ hKQ) _ hvp hst.z hst.z' hst.hV hst.hV' hst.gs hst.gs' hst.inj hst.inj' hW
  exact ⟨stepIso (fRegFrom a x0 H (k + 1)).toReg (fRegFrom a x0 H' (k + 1)).toReg hy
      ((passIso_near hm hmK hnear.1 hnear.2 e).mono hKm),
    QUSv.stepVal_of_zinv _ _ hy _ (valAgree_mono hvp hKm) hst.z (hKm.trans hst.hV) hc⟩

end Gen

/-! ## Witnesses -/

section Wit
open PX.RP QPRun QPT1Price QPRLT1 QLRun QXFinal3

/-- **Witness of `zc_run_loc` at the F3 families** (`N = 0`: the start clock; every structural hypothesis
of `FamZ` discharged by `famZ_F3`, `cp = 833`, `Dr = 0`). A clock `≥ 1` with a birth needs the four
`ClockOpen` fields at a concrete witness sample; not built (see the log). -/
theorem zc_run_loc_F3_start (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) (D : Diag L) (x : coords e → ℝ)
    (r0 : ℕ) (gd : ℕ → ℕ) :
    QUZ.ZC (QULk.KT r0 (QULd.pF 833) (QUGSep.gk (F3 P q).par) gd L e j 0)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r D x 0) :=
  (zc_run_loc hL hW (I1HistAdm.ofReg_mono _) hL0 D x _ _ _ (fun _ => 0) _
    (famZ_F3 P q gd le_rfl L e j (fun _ => Nat.zero_le _)) (N := 0) (Nat.zero_le _)
    (fun k hk => absurd hk (Nat.not_lt_zero k))).1 0 le_rfl

end Wit

end QUZi
