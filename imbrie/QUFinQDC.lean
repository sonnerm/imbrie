import imbrie.QUFinQD
import imbrie.QUDomLoc
import imbrie.QUDomMeas
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUFinQDC · the assembly in `D*` form with `WitAgree` and the measurability reduced (blocks D1–D3)

Round of 2026-12-08, worker `QUCore` (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md` §6.

`QUFinQ.RemainingNowQD` asks `QCDom.WitAgree` and `QUDom.IsoMeas` as fields. Here they are replaced by what
blocks D1 and D3 leave:

* `witAgree_L0`: at `L = 0` a row has no witness, so `WitAgree` holds.
* **`RemainingNowQC P`**: `opIn`, `opInF`, `t2s`, `bx`, and for the later clocks of Type I
  - `canon`: `QUDom.CanonLow` for every later-clock row on positive volume ((R1) the canonical pass state
    against the witness's completed run, with the tested births in the canonical log; (R3) the low pending
    records near the tested guards inside `KmB`),
  - `chart`: the chart statements `QUMRun.StartHyp`, `QUMRun.ClockHyp` of the family (they give
    `QUDom.IsoMeas`, `QUDomMeas`),
  - `radD`: two-point radial row data on `D*`.
* **`RemainingNowQC.toQD`**, **`qaStatement_of_remainingNowQC`**.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QUFinQ
open QPT1Price QPRLT1 QPRLK QXFinal3

/-- **At `L = 0` a row has no witness** (a witness has a principal, an ordinary record of a state on the
empty volume), so `QCDom.WitAgree` holds. -/
theorem witAgree_L0 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} : QCDom.WitAgree F par' γ 0 e n r := by
  refine ⟨fun ω hω => ?_⟩
  obtain ⟨-, H, μ, -, -, -, j, -, -, -, i, -⟩ := hω
  exact (QULcL0.ord_empty_L0 _).elim i

/-- **The final input at `qStar` in `D*` form, with the witness agreement and the measurability reduced.** -/
structure RemainingNowQC (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- (R1) and (R3): the canonical run against the witness's run, and the low pending reach -/
  canon : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 → 0 < L → QUDom.CanonLow P γ L e r
  /-- the chart statements of the completed run of the family -/
  chart : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L,
    QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L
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

/-- The reduced form gives the `D*` form. -/
theorem RemainingNowQC.toQD {P : DisorderLaw} (h : RemainingNowQC P) : RemainingNowQD P :=
  ⟨h.opIn, h.opInF, h.t2s,
    fun γ hγ L e n r h0 => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact witAgree_L0
      · exact QUDom.witAgree_qStar hγ (h.opIn γ hγ) (h.opInF γ hγ) hL (h.canon γ hγ L e r h0 hL),
    fun γ hγ L e r _ => QUDom.isoMeas_of_chartHyp (h.chart γ hγ L).1 (h.chart γ hγ L).2,
    h.radD, h.bx⟩

/-- **`QAStatement P` from the reduced `D*` form.** -/
theorem qaStatement_of_remainingNowQC (P : DisorderLaw) (h : RemainingNowQC P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQD P h.toQD

end QUFinQ
