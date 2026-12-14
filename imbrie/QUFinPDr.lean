import imbrie.QUO2bP6
import imbrie.QUExtFar
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QPDRA2Ext
import imbrie.QXFinal3

/-! # QUFinPDr · the field `dr` of the final assembly through ONE frame route (worker QUFinP)

Round of 2026-12-07, second follow-up of QUFinR. Log: `QU_FINP_log.md`.

At `F3 P qStar`, `qStar.par1`, a coupling `γ` in range, the route is upstream's DR-O2 design as built by
QUO2a/QUO2b: **`QUO2b.routeART`** (frozen births = the tested births, the run's own tables, QUO2b's aligned
provider `pvA`). `QUO2a.dr_of_frozen` gives the field `dr` (`QPRLK.DRT1Hyp''`, through `QUFin.dr_now`) from
`ext` and the frozen statements P3b (gauge), P4 (free and core), P5 (sensitivity), P6 (endpoint), P7 (product,
free closure); here:

* `ext` from `FarOffRest` (`QUExt.ext_F3_rest`);
* P6 (`EndStmt`) from QUO2b's three named hypotheses (`QUO2b.endStmt_P6`: `hstart`, `hctx`, `hrel`, with the
  canonical rule `QPDFull.Dfull_canon`), the endpoint moduli `MfOf θ = 2 √N_b θ_b`.

**`DrRoute P γ hγ βf Jf θ Nf`** collects what is left; **`dr_of_route`** gives the field `dr`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUFinP
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2 QXFinal3

/-- The relative moduli of `QUO2b.endStmt_P6` (per row, frozen birth and coordinate). -/
abbrev ThetaFam : Type :=
  (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ

/-- **The endpoint moduli of P6 from the relative moduli** (`2 √N_b θ_b`, `N_b = 2^{|clip B|}`). -/
def MfOf (θ : ThetaFam) : QUO2a.EndFam :=
  fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ L e n r b c

/-- **The `dr` residual on the route `QUO2b.routeART` at `F3 P qStar`** (coupling `γ` in range, free-row
rate `βf`, sensitivity weights `Jf`, relative moduli `θ`, product bounds `Nf`). -/
structure DrRoute (P : DisorderLaw) (γ : ℝ) (hγ : (F3 P QUConst.qStar).InRange γ) (βf : ℝ)
    (Jf : QUO2a.WtFam) (θ : ThetaFam) (Nf : QUO2a.SumFam) : Prop where
  /-- P3b (gauge) -/
  gauge : QUO2a.GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
  /-- P4, free rows (frozen-frame bound at the base frame) -/
  frozen_free : QUO2a.FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf
  /-- P4, core rows, with the core closure -/
  frozen_core : QUO2a.FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) (QUFin.Cs hγ) 2 QUConst.qStar.CQ Nf
  /-- P5 (sensitivity, based) -/
  sens : QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) Jf
  /-- P7, product form `J_b M_b ≤ N_b` -/
  prod : QUO2a.ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) Jf (MfOf θ) Nf
  /-- P7, free closure `βf + Σ_b N_b ≤ 2/5` -/
  closure : QUO2a.FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf Nf
  /-- P6's first hypothesis: the local start is Hermitian at every point of `Dr''` -/
  hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    I1WHerm.HermSt (FC.fstartY (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e y)).P
      ((F3 P QUConst.qStar).n γ) (maskL e r.1) (ofBox e y) 0 L ((F3 P QUConst.qStar).plus L)).st
  /-- P6's second hypothesis: every frozen birth matrix is read on its guard at the base point -/
  hctx : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar) (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
        QUO2b.SlicesOnGuard (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x
  /-- P6's third hypothesis: the relative modulus `θ` of the gauge run's birth matrix -/
  hrel : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        Rel (Ar ((F3 P QUConst.qStar).n γ).τ0 e r.1) S x y →
        ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar) (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
          ‖QUO2b.KgT (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y b -
              QUO2b.Kb (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x *
              QPDRA2.rho S (θ L e n r b) x y

/-- **P6 on the route from its three hypotheses** (`QUO2b.endStmt_P6`, canonical rule `Dfull`). -/
theorem endStmt_of_route {P : DisorderLaw} {γ : ℝ} {hγ : (F3 P QUConst.qStar).InRange γ} {βf : ℝ}
    {Jf : QUO2a.WtFam} {θ : ThetaFam} {Nf : QUO2a.SumFam} (h : DrRoute P γ hγ βf Jf θ Nf) :
    QUO2a.EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) (MfOf θ) :=
  QUO2b.endStmt_P6 (F := F3 P QUConst.qStar) (par' := QUConst.qStar.par1) (γ := γ)
    (fun L => QPDFull.Dfull_canon L) θ h.hstart h.hctx h.hrel

/-- **The field `dr` at `γ`** from `FarOffRest` and the route residual (`QUO2a.dr_of_frozen`). -/
theorem dr_of_route {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) {βf : ℝ}
    {Jf : QUO2a.WtFam} {θ : ThetaFam} {Nf : QUO2a.SumFam}
    (hfar : QUExt.FarOffRest (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (h : DrRoute P γ hγ βf Jf θ Nf) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 :=
  QUO2a.dr_of_frozen hγ (QUExt.ext_F3_rest hγ hfar) h.gauge h.sens (endStmt_of_route h) h.prod
    h.frozen_free h.closure h.frozen_core

/-- **The late free and core statements** (the fields `late_free`, `late_core` of `QUFinO.RemainingNowO`)
from the route residual. -/
theorem late_of_route {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) {βf : ℝ}
    {Jf : QUO2a.WtFam} {θ : ThetaFam} {Nf : QUO2a.SumFam} (h : DrRoute P γ hγ βf Jf θ Nf) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
      QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2 QUConst.qStar.CQ :=
  ⟨QUO2a.late_free_F3 h.gauge h.frozen_free h.sens (endStmt_of_route h) h.prod h.closure,
    QUO2a.late_core_F3 hγ h.gauge h.frozen_core h.sens (endStmt_of_route h) h.prod⟩

end QUFinP
