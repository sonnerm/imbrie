import imbrie.QUP3Gauge
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey

/-! # QUP3F3 · P3b at the family `F3 P q` of FIN3: the rule is `D_full` and `ε ≥ 0` by definition

Round of 2026-12-07 21:00, row `QUP3`. Log: `QU_P3_log.md`.

At `QXFinal3.F3 P q` (in particular at `q = QUConst.qStar`) the rule is `QPDFull.Dfull` (the field of `FT`, kept
by `FTc` and `FX`; `F3_D`, by `rfl`) and `ε = epsOf γ = |γ|^{1/162} ≥ 0` at every coupling (`F3_eps_nonneg`).
So the residuals (D) and `ε ≥ 0` of `QUP3Gauge` are discharged:

* **`gaugeStmt_routeART_F3`**: `QUO2a.GaugeStmt` for `QUO2b.routeART` at `F3 P q` from, at every clock before the
  row's: (FL) the frame law of both runs, (1T) at most one new table, (G) QUO2b's `SlicesOnGuard` at the tested
  births, (AD) diagonal unassigned atoms;
* **`gaugeStmt_routeA_F3`**: the same for `QUO2b.routeA` (canonical tables on the tested births), with (TC) in
  addition.
-/

set_option autoImplicit false

noncomputable section

namespace QUP3

open ImbrieModel QPRun QPT1Price QPRLK

/-- At `F3` the rule is `D_full`. -/
theorem F3_D (P : DisorderLaw) (q : QXFinal3.Par) (L : ℕ) :
    (QXFinal3.F3 P q).D L = QPDFull.Dfull L := rfl

/-- At `F3`, `ε = |γ|^{1/162} ≥ 0` at every coupling. -/
theorem F3_eps_nonneg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    0 ≤ ((QXFinal3.F3 P q).P γ).ε := by
  show 0 ≤ QPConstEx.epsOf γ
  exact Real.rpow_nonneg (abs_nonneg γ) _

/-- **P3b for `QUO2b.routeART` at `F3 P q`**, from (FL), (1T), (G), (AD) at every clock before the row's. -/
theorem gaugeStmt_routeART_F3 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hres : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r,
      ∀ j < jOf (QXFinal3.F3 P q).par e,
        FrameLaw (QXFinal3.F3 P q) par' γ L e n r x y (fun _ _ => false) j ∧
          (∀ τ τ' : I1OpStep.TIx L (bsj r j), τ = τ') ∧
          (∀ τ : I1OpStep.TIx L (bsj r j),
            QUO2a.Tst (QXFinal3.F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
              QUO2b.SlicesOnGuard (QXFinal3.F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y) ∧
          DiagUnassigned (QXFinal3.F3 P q) par' γ L e r y j) :
    QUO2a.GaugeStmt (QXFinal3.F3 P q) par' γ (QUO2b.routeART (QXFinal3.F3 P q) par' γ) :=
  gaugeStmt_routeART_guard _ par' γ (F3_D P q) (F3_eps_nonneg P q γ) hres

/-- **P3b for `QUO2b.routeA` at `F3 P q`**, from (FL), (1T), (G), (AD), (TC) at every clock before the row's. -/
theorem gaugeStmt_routeA_F3 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hres : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r,
      ∀ j < jOf (QXFinal3.F3 P q).par e,
        FrameLaw (QXFinal3.F3 P q) par' γ L e n r x y
            (QUO2aRun.modeOf (QUO2a.Tst (QXFinal3.F3 P q) γ L e r.1)) j ∧
          (∀ τ τ' : I1OpStep.TIx L (bsj r j), τ = τ') ∧
          (∀ τ : I1OpStep.TIx L (bsj r j),
            QUO2a.Tst (QXFinal3.F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
              QUO2b.SlicesOnGuard (QXFinal3.F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y) ∧
          DiagUnassigned (QXFinal3.F3 P q) par' γ L e r y j ∧
          TabCanon (QXFinal3.F3 P q) par' γ L e r y
            (QUO2aRun.modeOf (QUO2a.Tst (QXFinal3.F3 P q) γ L e r.1)) j) :
    QUO2a.GaugeStmt (QXFinal3.F3 P q) par' γ (QUO2b.routeA (QXFinal3.F3 P q) par' γ) :=
  gaugeStmt_routeA_of _ par' γ (F3_D P q) fun L e n r hr h0 x hx y hy j hj =>
    ⟨(hres L e n r hr h0 x hx y hy j hj).1, (hres L e n r hr h0 x hx y hy j hj).2.1,
      simpleTested_of _ par' γ L e n r y hy (F3_eps_nonneg P q γ) j
        (hres L e n r hr h0 x hx y hy j hj).2.2.1,
      (hres L e n r hr h0 x hx y hy j hj).2.2.2.1, (hres L e n r hr h0 x hx y hy j hj).2.2.2.2⟩

end QUP3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUP3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel QPRun QPT1Price QPRLK

theorem F3_Dg (P : DisorderLaw) (q : QXFinal3.Par) (L : ℕ) :
    (QXFinal3.F3g Crec P q).D L = QPDFull.Dfull L := rfl

theorem F3_eps_nonnegg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    0 ≤ ((QXFinal3.F3g Crec P q).P γ).ε := by
  show 0 ≤ QPConstEx.epsOf γ
  exact Real.rpow_nonneg (abs_nonneg γ) _

end QUP3
