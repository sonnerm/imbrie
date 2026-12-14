import imbrie.QUFinQ
import imbrie.QUDom
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUFinQD · the assembly in `D*` form (block D2)

Round of 2026-12-08, worker `QUCore`, block D2 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md` §6.

The later-clock input of `QUFinQ.RemainingNowQ` (`rows_late`) is replaced by the three inputs of route C on
the domain `QCDom.DStar` (points of `Dr''` whose own local run has isolation at the tested births):

* **`RemainingNowQD P`**: `opIn`, `opInF`, `t2s`, `bx` (as in `RemainingNowQ`), and per coupling
  - `wit`: `QCDom.WitAgree` for every later-clock row (the agreement at witnesses; `QUDom.witAgree_of_data`
    gives it from a local agreement of states and the low-pending reach),
  - `iso_meas`: `QUDom.IsoMeas` for every later-clock row (the isolation set is measurable; the window over
    `Dr''` is measurable at `qStar` by `QPMRStar.meas_qStar`, so this is all that `QCDom.rowsLate_dStar`'s
    hypothesis `meas` needs: `QUDom.meas_window_dStar`),
  - `radD`: two-point radial row data, free or core, on `D*` for every witnessed later-clock row.
* **`RemainingNowQD.toQ : RemainingNowQD P → RemainingNowQ P`** (through `QCDom.rowsLate_dStar`; `prin`,
  `gate` from the operator clauses, `G + C_org ≤ A` is `QPCI.Iso.iso_const_T`), and
  **`qaStatement_of_remainingNowQD`**.
* `rowsLate_dStar_qStar`: the field `rows_late` at one coupling from `prin`, `gate`, `wit`, `iso_meas`,
  `radD`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QXFinal QXFinal2

namespace QUFinQ
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-- **`rows_late` at a coupling in `D*` form**: from `prin`, `gate`, the agreement at witnesses, the
measurability of the isolation sets and radial row data on `D*`. -/
theorem rowsLate_dStar_qStar {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (prin : PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (wit : ∀ L e n (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 →
      QCDom.WitAgree (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (iso_meas : ∀ L e (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 →
      QUDom.IsoMeas (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r)
    (radD : ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
          (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))) :
    ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)) :=
  QCDom.rowsLate_dStar (legal_X P.densityBound hγ) QPCI.Iso.iso_const_T K1 rfl (eps_X hγ).1 (eps_X hγ).2
    (QPDRAe.κB_F3_nonneg P _) (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate) wit
    (fun L e n r h0 => QUDom.meas_window_dStar (QPMRStar.meas_qStar P γ hγ L e n r)
      (iso_meas L e r h0))
    radD

/-- **The final input at `qStar` in `D*` form** (route C): the two operator clauses, the Type II class
step, `bx`, and for the later clocks of Type I: the agreement at witnesses, the measurability of the
isolation sets, and radial row data on `D*`. -/
structure RemainingNowQD (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- agreement at witnesses (root locality's output, in `QCDom`'s form) -/
  wit : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    QCDom.WitAgree (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r
  /-- the isolation set of every later-clock row is measurable -/
  iso_meas : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    QUDom.IsoMeas (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r
  /-- two-point radial row data on `D*` for every witnessed later-clock row -/
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

/-- The `D*` form gives the certificate form. -/
theorem RemainingNowQD.toQ {P : DisorderLaw} (h : RemainingNowQD P) : RemainingNowQ P :=
  ⟨h.opIn, h.opInF, h.t2s,
    fun γ hγ => rowsLate_dStar_qStar hγ (t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.wit γ hγ) (h.iso_meas γ hγ) (h.radD γ hγ),
    h.bx⟩

/-- **`QAStatement P` from the `D*` form.** -/
theorem qaStatement_of_remainingNowQD (P : DisorderLaw) (h : RemainingNowQD P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQ P h.toQ

end QUFinQ
