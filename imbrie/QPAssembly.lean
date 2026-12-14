import imbrie.CDTarget
import imbrie.QPLadder
import imbrie.QPPrice
import imbrie.QPRun
import imbrie.QPSectors
import imbrie.QPIndep

/-! # QPAssembly · `MachineReadout M P (R γ)` for the run, and `QAStatement P`, from the bundles

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §6; packages: `QP_workorder.md`.

* `readout_Ev`: the field `readout` with `K = G` (three sectors, `QPSectors`; the hard sector through
  `QPLadder.reach_hard`).
* `machineReadout`: the structure `CDTarget.MachineReadout M P (F.R γ)` with `Ev := QPEvents.Ev F γ`,
  `indep` from `QPIndep.indep_Ev` (unconditional), `price` from `QPPrice.price_Ev`, `readout` from
  `readout_Ev`. Its hypotheses: `Inputs` (the bundles of `QPLadder`, `QPObs`), `γ` in the basic range,
  `LLA P γ ν C` (used only in the gap price).
* `qa_of_family`: **`QAStatement P`** from one machine `M`, one `λ`, `Consts`, `Elem`, the per-coupling
  bundles `InputsAt` on the basic range, and the deterministic half (`DeterministicOn` for
  `{R ≤ m}`, the QD round's statement), through `CDTarget.twoHalves_of_machine` and
  `AJRate.qa_of_twoHalvesOnLe`.

What remains is exactly to inhabit the structures; no field is used for anything but its own row.
Non-vacuity: the hypotheses are not inhabited yet (that is the work); `MachineReadout.trivial` shows
the target structure alone is not vacuous, and the sector theorems of `QPSectors` (proved) exercise
the readout on every sample off the hard sector. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPLadder QPSectors

namespace QPAssembly

/-- The per-coupling bundles (the gap inequality comes from `Consts.gap_cutoff`). -/
structure InputsAt (M : CD.Params) (F : RuleFam) (P : DisorderLaw) (γ lam : ℝ) where
  seed : SeedPrices P F γ lam
  dich : QPObs.Dichotomy F γ
  run : RunFacts F γ
  compile : Compile M F γ
  seedGeom : SeedGeom M F γ
  raise : RaiseCover M F γ

/-- Every input at one coupling `γ` (and one `ν, C`). -/
structure Inputs (M : CD.Params) (F : RuleFam) (P : DisorderLaw) (γ lam ν C : ℝ) where
  consts : Consts M F P lam
  elem : Elem P
  gap : GapIneq F lam ν C γ
  at_ : InputsAt M F P γ lam

/-- **The field `readout`**, `K = G`, every sample. -/
theorem readout_Ev {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {γ lam : ℝ}
    (hC : Consts M F P lam) (I : InputsAt M F P γ lam) (hγ : F.InRange γ) :
    ∀ L (i : Fin L) m ω, m < F.R γ L i ω → ReadoutAt M (QPEvents.Ev F γ L) F.par.G i m ω := by
  intro L i m ω hm
  have hG := hC.G_ge
  have hmL : m < L := lt_of_lt_of_le hm (F.R_le γ L i ω)
  by_cases hu : AJGood.UnitBox ω
  · by_cases hh : F.HardIn L ω
    · exact readout_reach M F hγ (hC.sched_P γ) hG i hu
        (reach_hard I.compile I.seedGeom I.raise hu hh) (I.run.wf L ω hu) (I.run.ocoh L ω hu) hm
    · exact readout_soft M F γ hG (fun n => (hC.sched_M n).trans (hC.sched_P γ n).symm)
        hC.qp_le i hmL hh
  · exact readout_nonunit M F γ hG i hmL hu

/-- **The assembly**: `MachineReadout M P (R γ)` for the run's capped radius. -/
def machineReadout {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {γ lam ν C : ℝ}
    (I : Inputs M F P γ lam ν C) (hγ : F.InRange γ) (hLLA : LLA P γ ν C) :
    CD.MachineReadout M P (F.R γ) where
  Ev := QPEvents.Ev F γ
  lam := lam
  lam_gt := I.consts.lam_gt
  indep := QPIndep.indep_Ev P F γ
  price := QPPrice.price_Ev I.consts I.elem hγ hLLA I.gap I.at_.seed I.at_.dich
  K := F.par.G
  readout := readout_Ev I.consts I.at_ hγ

/-- **`QAStatement P` from the bundles and the deterministic half.** One machine `M` and one `λ`
for all couplings (they read the geometry only, MR 2.4), the constants (with the gap cutoff after
`ν, C`), the elementary facts, the bundles at every coupling of the basic range, and
`DeterministicOn` for `{R ≤ m}` (the QD half) on the basic range. -/
theorem qa_of_family (P : DisorderLaw) (F : RuleFam) (M : CD.Params) (lam : ℝ)
    (hα : ReserveFunction.alpha M.p < 1 / 2) (hC : Consts M F P lam) (hE : Elem P)
    (hin : ∀ γ, F.InRange γ → Nonempty (InputsAt M F P γ lam))
    (hdet : ∀ γ, F.InRange γ → ∃ Kw μ : ℝ, 1 ≤ Kw ∧ 0 < μ ∧
      AJTarget.DeterministicOn (fun γ L i m => {ω | F.R γ L i ω ≤ m}) γ Kw μ) :
    QAStatement P := by
  apply AJRate.qa_of_twoHalvesOnLe
  apply CD.twoHalves_of_machine F.R
  intro ν C hν hC1
  obtain ⟨γ₀, hγ₀, hγb, hgap⟩ := hC.gap_cutoff ν C hν hC1
  refine ⟨γ₀, hγ₀, fun γ h1 h2 hl => ?_⟩
  have hγ : F.InRange γ := ⟨h1, lt_of_lt_of_le h2 hγb⟩
  obtain ⟨I⟩ := hin γ hγ
  obtain ⟨Kw, μ, hKw, hμ, det⟩ := hdet γ hγ
  exact ⟨M, hα, ⟨machineReadout ⟨hC, hE, hgap γ h1 h2, I⟩ hγ hl⟩, Kw, μ, hKw, hμ, det⟩

end QPAssembly
