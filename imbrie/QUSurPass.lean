import imbrie.QUSurForm
import imbrie.QULpDiag
import imbrie.QULpPass
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QUSurPass · the roster clauses in QULp's shapes: `QULp.ClockOp` and `QULp.LocSupp`

Round of 2026-12-07 21:00, worker `QUSur`. Log: `imbrie/QU_SUR_log.md` (coordinator's note: deliver the
clauses in the shape of QULp's `ClockOp`, minus `opIn`, and the formal twin `QUGCdOut.FormalLoc` that QULp's
pass hypothesis `QULp.LocSupp` also asks).

* **`clockOp_of_opIn`**: `QULp.ClockOp` (`orig`, `opIn`, `one`, `G4`, `pendFin`) of the local run at every
  clock `t ≤ j`, any input, any rule: everything proved (`QUSurMeta`, `QUSurOne`) but `opIn`, which is
  the only input;
* `locRunHyp_of_clockOp`: the same `LocRunHyp` as `QUSurLoc.locRunHyp_of_opIn`, through QULp's
  `QULp.locRunHyp_of_wit` (both `diag` derivations agree);
* **`locSupp_of_opIn`**: QULp's `QULp.LocSupp` (the local `LocRunHyp` at the rule `F.D L` and the
  witness's sample, and `FormalLoc` at the clocks `< j`) from the support start, `opIn` of the local
  completed run (clocks `< jOf`) and the formal `opIn` (clocks `< j`); `locSupp_F3_of_opIn` at `F3`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSur

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FC
open QPRun QPT1Price QPRLT1

section Pass
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **QULp's `ClockOp` of the local run at every clock `t ≤ j` from `opIn`** (any input, any rule): the
roster clauses `orig`, `one`, `G4`, `pendFin` are proved. -/
theorem clockOp_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j)
    (hop : OpInLoc F par' γ L e r D x t) : QULp.ClockOp F par' γ L e r D x t :=
  ⟨orig_loc hL hW D x (by omega), hop, one_loc hL hCA hW D x ht, g4_loc hL hW D x ht,
    pendFin_loc hL hW D x (by omega)⟩

/-- **`LocRunHyp` through QULp's `locRunHyp_of_wit`** from the support start and `opIn` (the conclusion of
`locRunHyp_of_opIn`, by QULp's route for `diag`). -/
theorem locRunHyp_of_clockOp {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    (hop : ∀ t < jOf F.par e, OpInLoc F par' γ L e r D x t) :
    QUGCdRun.LocRunHyp F par' γ L e r D x :=
  QULp.locRunHyp_of_wit hL hW (by rw [jOf_wit hL hW]; omega) D x h0 fun t ht =>
    clockOp_of_opIn hL hCA hW D x (by rw [jOf_wit hL hW] at ht; omega) (hop t ht)

/-- **QULp's `LocSupp`** (QUGCd's `LocRunHyp` of the local run at the rule `F.D L` and the witness's
sample, and its formal twin `FormalLoc` at the clocks `< j`) from the support start, `opIn` of the local
completed run at the clocks `< jOf` and the formal `opIn` at the clocks `< j`. -/
theorem locSupp_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)))
    (hop : ∀ t < jOf F.par e, OpInLoc F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < j, OpInForm F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t) :
    QULp.LocSupp F par' γ L e r ω j :=
  ⟨locRunHyp_of_opIn hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω) h0 hop,
    fun k hk => formalLoc_of_opIn hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)
      (hopF k hk)⟩

end Pass

section F3
open QXFinal3

/-- **QULp's `LocSupp` at `F3`** (every `q`, `γ` in range) from a row witness, the support start and the
two `opIn` clauses. -/
theorem locSupp_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j)
    (h0 : GF.StartS (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
      ((F3 P q).plus L)))
    (hop : ∀ t < jOf (F3 P q).par e,
      OpInLoc (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < j, OpInForm (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t) :
    QULp.LocSupp (F3 P q) par' γ L e r ω j :=
  locSupp_of_opIn (QUDRFin.legal_F3 P q hγ) (hCA_F3 P q γ) hW h0 hop hopF

end F3

end QUSur

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUSur
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FC
open QPRun QPT1Price QPRLT1
open QXFinal3

theorem locSupp_F3_of_opIng (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (h0 : GF.StartS (FC.fstartY ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
      ((F3g Crec P q).plus L)))
    (hop : ∀ t < jOf (F3g Crec P q).par e,
      OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < j, OpInForm (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) t) :
    QULp.LocSupp (F3g Crec P q) par' γ L e r ω j :=
  locSupp_of_opIn (QUDRFin.legal_F3g P q hγ) (hCA_F3g (Crec := Crec) P q γ) hW h0 hop hopF

end QUSur
