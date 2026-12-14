import imbrie.RPDefs

/-! # RU · T3′–T6′ for a run from a start: definitions (`RU_workorder.md`, `RU_log.md`)

Brief T36 (`fables_opinion.md` §288). The run-level theorems T3′–T6′ of PW exist only for
`PW.GRun` (from `ginit`, under `P.a 0 = 1`). Here they are restated for a run over any pass from
any start (`RP.GRunW`), with the clock of the state in place of the step index.

The verdicts (`RU_log.md` §1):

* T3′ (`shellInv`), T4′ (`error`, `error_of_floor`): **(i)**, consequences of `GInv` of the
  state alone (state-level statements in `RURun.lean`), read at the state's own PX clock.
* T5′ (`weak'`), T6′ (`stages'`): **(ii)**. The PW proof uses `ginit` through `U = 1` at step 0
  (`RunAux.U_eq`); from a start the frame is `frameProduct (clockU …) j * U₀` and the start's own
  frame `U₀` must be local. The start quantity is `FrameExp U₀ λ ℓ₀` below. `GInv` says nothing
  about the locality of `U`.

Definitions here:

* `FrameExp U₀ lam ℓ₀`: conjugation by `U₀` sends an anchored interval expansion at any rate
  `μ ∈ [2ℓ₀, λ]` with mass `b` to one at rate `μ − 2ℓ₀` with the same mass (the form in which
  `BoundedMBL.frameProduct_expansion` delivers a product of bounded interval generators of total
  strength `ℓ₀` at rate `λ`).
* `GRunW.FloorDiv`: `PW.GRun.FloorDiv` for a run over a pass. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.RU

open MBL Matrix PX.PW PX.RP

/-- **The start quantity of T5′/T6′.** Conjugation by the start frame `U₀` costs rate `2ℓ₀` on
anchored interval expansions, at every rate `μ` with `2ℓ₀ ≤ μ ≤ λ`; `ℓ₀ ≥ 0`. For `U₀ = 1`
(`ginit`) it holds with `ℓ₀ = 0`; for a product of `n` exponentials of
skew-adjoint interval interactions bounded at rate `λ` by `ℓ j` it holds with `ℓ₀ = Σ_{j<n} ℓ j`
(`frameExp_of_frameProduct`). Note: for `2ℓ₀ > λ` it is vacuous; the theorems that consume it
also assume `ℓ₀ + … ≤ β < λ/2`. -/
def FrameExp {L : ℕ} (U₀ : unitaryGroup (Config L) ℂ) (lam ℓ₀ : ℝ) : Prop :=
  0 ≤ ℓ₀ ∧ ∀ (i : Fin L) (μ b : ℝ) (X : Op L), 2 * ℓ₀ ≤ μ → μ ≤ lam →
    BoundedMBL.Interaction.ObservableExpansion i μ b X →
    BoundedMBL.Interaction.ObservableExpansion i (μ - 2 * ℓ₀) b
      (star (U₀ : Op L) * X * (U₀ : Op L))

/-- **The origin floor diverges** along a run over a pass (`PW.GRun.FloorDiv` verbatim, indexed
by the step). -/
def GRunW.FloorDiv {P : Params} {L : ℕ} {pass : Pass L} (R : GRunW P L pass) : Prop :=
  ∀ N : ℕ, ∃ k0, ∀ k ≥ k0, ∀ o', (R.st k).geo.live o' = true →
    ((R.st k).geo.origin o').nz = true → N < ((R.st k).geo.origin o').n

end PX.RU
