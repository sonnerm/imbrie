import imbrie.QAGaugeCore

/-! # The gates in both frozen runs stay on their cells

Only the reference sample needs the local run hypothesis.
In a frozen frame the other copy uses exactly the same rotations,
and all clocks of the register are combinatorial.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge

section Gates
variable {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ}

theorem base_rot_supp (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (h : QRD7.LocRunHypG ρ x)
    {k : ℕ} (hk : k < ρ.clock) (τ : I1OpStep.TIx ρ.L (I1OpRun.birthsAt ρ.hist k)) :
    MFI.SupportedOn ((I1OpStep.sPart ρ.L (QRD7.RgG ρ x k)).cell
      (I1OpStep.sCell (QRD7.RgG ρ x k) (I1OpRun.birthsAt ρ.hist k) τ))
      (QFEgNeed.baseFr (QRRA.routeAC ρ) x (k,(I1OpRun.birthsAt ρ.hist k).get τ.1)).val := by
  have hCan : QPGauge.Canon (ρ.F.D ρ.L) := by rw [hD]; exact QPDFull.Dfull_canon _
  rw [base_frame ρ hCan (x := x) (j := k) (fun m hm => QRRA.tabCanonG_of_loc ρ hD _ _ h (hm.trans hk))]
  obtain ⟨hB,hK⟩ := (QRD7.own_supp_loc_gen ρ x h hk).2.2.1 τ
  exact I1VFrame.sRot_supp (QPFRow.W ρ x).P (ρ.F.D ρ.L) (QRD7.ZAG ρ x k) hB hK

theorem run_reg_indep (ρ : QPFRow.FormalRow) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode)
    (x y : ρ.κ → ℝ) (k : ℕ) :
    QUP3.regAt (QPFRow.W ρ y) (I1OpRun.birthsAt ρ.hist k) (QPFRow.runG ρ R cn y k) = QRD7.RgG ρ x k :=
  have hk0 : (I1WRun.wStart (QPFRow.start ρ y) I1Geom.reg0).Y.st.k =
      (I1WRun.wStart (QPFRow.start ρ x) I1Geom.reg0).Y.st.k :=
    Eq.trans (rfl : (I1WRun.wStart (QPFRow.start ρ y) I1Geom.reg0).Y.st.k = 1)
      (rfl : 1 = (I1WRun.wStart (QPFRow.start ρ x) I1Geom.reg0).Y.st.k)
  have hP : (QPFRow.W ρ y).par = (QPFRow.W ρ x).par :=
    Eq.trans (rfl : (QPFRow.W ρ y).par = ρ.F.par)
      (rfl : ρ.F.par = (QPFRow.W ρ x).par)
  (QPD7.wRunR_kF ρ.par' ρ.par' (QPFRow.W ρ y) (QPFRow.W ρ x) hP R (QPFRow.ownG ρ x) cn
    (fun _ _ => false) (ρ.emb y) (ρ.emb x) 0 0 (QPFRow.start ρ y) (QPFRow.start ρ x) I1Geom.reg0
    ρ.hist hk0 (k + 1)).2

theorem frozen_fa (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (h : QRD7.LocRunHypG ρ x) (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) {k : ℕ} (hk : k ≤ ρ.clock) :
    I1VFrame.FA (QPFRow.runG ρ (QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)) cn y k).Y.st := by
  induction k with
  | zero => exact I1VAlong.FA_of_gates_one _ (fun _ => rfl)
  | succ k ih =>
    let p := QFEgNeed.baseFr (QRRA.routeAC ρ) x
    let a := QPFRow.runG ρ (QUO2aRun.frzProv p) cn y k
    let bs := I1OpRun.birthsAt ρ.hist k
    let Z := PX.FC.wPassC ρ.par' (QPFRow.W ρ y) a
    let R := QUP3.regAt (QPFRow.W ρ y) bs a
    have ht : ∀ τ : I1OpStep.TIx ρ.L bs, MFI.SupportedOn ((I1OpStep.sPart ρ.L R).cell (I1OpStep.sCell R bs τ))
        (p (k,bs.get τ.1)).val := by
      have hr : R = QRD7.RgG ρ x k := run_reg_indep ρ _ _ _ _ k
      rw [hr]
      exact base_rot_supp hD h hk
    exact QPD7.FA_outR (QPFRow.W ρ y).P Z R bs (fun i => p (k,bs.get i))
      (fun τ => cn k (bs.get τ.1)) (ih (Nat.le_of_succ_le hk)) (QPD7.T_suppT _ _ _ _ _ ht)

end Gates

end QAGauge
