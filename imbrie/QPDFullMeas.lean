import imbrie.QPMeasRun
import imbrie.QXFinal3

/-!
# QPDFullMeas · `meas` at FIN3's family after the switch to `D_full`

Package DFULL (2026-12-08), phase 2. After the switch `FT.D := QPDFull.Dfull`
(`QPConstExFam.lean`), FIN3's family `F3 = FX ρ₀ εX3 = FTc … = { FT ρ₀ with … }` has the rule
`Dfull`, which is canonical (`QPDFull.Dfull_canon`) and Borel on ALL blocks (`QPDFull.emeas_Dfull`).

Hence `meas` needs neither a gauge hypothesis (`FGaugeHyp`) nor `SimpleOnWin`/`DegWin`: it follows
from the measurability of the run's two readouts alone (`RunMeasT`: the birth tests and the
principal clause), `meas_F3_full`. `RunMeasT` is `QPMeasRun.RunMeas` without its third field
`simple`, which was only needed by the gauge bridge (`QPMeasRun.meas_bridge`).

Open: `RunMeasT (F3 P q) q.par1 γ` itself (the measurability of the local formal run
`runT = FC.wRunPC` in the sample, `QP_MEAS_log.md` §3, ≈ 1800–2650 lines).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPMeasRun

namespace QPDFullMeas

/-- **The run readouts of the window** (`QPMeasRun.RunMeas` without the field `simple`). -/
structure RunMeasT (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  tests : ∀ (L : ℕ) (e : CD.Key) r, MeasurableSet (testsSet F par' γ L e r)
  prin : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (t : ℝ),
    MeasurableSet (prinSet F par' γ L e n r t)

/-- **`RunMeasT F ⇒ Meas'' F`** for every family. -/
theorem meas_of_runMeasT {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : RunMeasT F par' γ) :
    QXFinal3.Meas'' F par' γ := by
  intro L e n r
  have := win_eq F par' γ L e n r
  unfold Win at this
  rw [this]
  exact ((measurableSet_sampleSet F γ e r.1).inter (h.tests L e r.1)).inter (h.prin L e n r _)

/-- **`meas` at FIN3's family from the run's measurability alone** (no gauge hypothesis, no
condition on degenerate births). -/
theorem meas_F3_full (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hM : RunMeasT (QXFinal3.F3 P q) q.par1 γ) :
    QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  meas_of_runMeasT hM

/-- The field `meas` of `QXFinal3.Remaining3` from `RunMeasT` on the range. -/
theorem meas_field (P : DisorderLaw) (q : QXFinal3.Par)
    (hM : ∀ γ, (QXFinal3.F3 P q).InRange γ → RunMeasT (QXFinal3.F3 P q) q.par1 γ) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  fun γ hγ => meas_F3_full P q γ (hM γ hγ)

end QPDFullMeas

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPDFullMeas
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem meas_F3_fullg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hM : RunMeasT (QXFinal3.F3g Crec P q) q.par1 γ) :
    QXFinal3.Meas'' (QXFinal3.F3g Crec P q) q.par1 γ :=
  meas_of_runMeasT hM

theorem meas_fieldg (P : DisorderLaw) (q : QXFinal3.Par)
    (hM : ∀ γ, (QXFinal3.F3g Crec P q).InRange γ → RunMeasT (QXFinal3.F3g Crec P q) q.par1 γ) :
    ∀ γ, (QXFinal3.F3g Crec P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3g Crec P q) q.par1 γ :=
  fun γ hγ => meas_F3_fullg P q γ (hM γ hγ)

end QPDFullMeas
