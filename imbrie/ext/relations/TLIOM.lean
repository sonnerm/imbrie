/-
Transport-local integrals of motion (TLIOM): the ensemble LIOM definition of
`Definitions.lean` with a power-law weight `(1 + r/ξ)^a` in place of the
exponential `e^{r/ξ}` (LIOM) or the stretched exponential `e^{(r/ξ)^β}` (PLIOM).

* `MBL.IsTLIOMLocalized`  ensemble, power-law tails `(1 + r/ξ)^{-a}`.

Informal statement. There are constants `ξ, α > 0`, `K`, an exponent `a` with

    a > 3/2   and   (a - 1) * α > 1,

and unitaries `U_L(ω)` such that, with `τ^a_i = U† σ^a_i U`:

* conservation:  `[H_L, τ^z_i] = 0` for all sites `i` (a.s.);
* tails:         `sup_L sup_i P(C_i > M) ≤ K * M^(-α)`, where
                 `C_i = max_a sup_r (1 + r/ξ)^a ‖τ^a_i - Π_{i,r} τ^a_i‖`.

Why these two constraints (paper argument, not formalized here). The cut-variance
bound of `properties/transport/CutVariance.lean` controls the charge transferred across
a cut by `∑_j (∑_{r ≥ n_j} tail_j(r))²`, where `n_j` is the distance of site
`j` from the cut. With `tail_j(r) ≤ C_j r^{-a}` the inner sum is of order
`C_j n^{1-a}`, which needs `a > 1`, and the outer sum of squares converges for
bounded `C_j` iff `a > 3/2`. With random `C_j` the sum `∑_n C_n² n^{2-2a}` is
tight, uniformly in the length and the cut, when `∑_n n^{-(a-1) min(α,2)}`
converges: this is `a > 3/2` together with `(a - 1) α > 1`.

Unlike PLIOM, the exponents `a` and `α` are coupled: a stretched exponential
absorbs every power of the threshold `M`, a power law does not.

TLIOM does not imply the stretched light cone of `properties/light_cone/FromPLIOM.lean`.
PLIOM at any exponent implies TLIOM, see `relations/PLIOMToTLIOM.lean`.
-/
import imbrie.ext.Definitions

open MeasureTheory

noncomputable section

namespace MBL

/-- Data witnessing localization by transport-local integrals of motion (TLIOM)
of the ensemble `H`: as `LIOMWitness`, with
`C_i = max_a sup_r (1 + r/ξ)^a ‖τ^a_i - Π_{i,r} τ^a_i‖`. -/
structure TLIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- localization length -/
  ξ : ℝ
  /-- prefactor of the tail bound -/
  K : ℝ
  /-- tail exponent: `P(C_i > M) ≤ K * M^(-α)` -/
  α : ℝ
  /-- power-law exponent of the spatial decay -/
  a : ℝ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  /-- square summability over the l-bits on one side of a cut -/
  a_gt : 3 / 2 < a
  /-- the heavy tail of the localization constant must not use up the decay -/
  a_α : 1 < (a - 1) * α
  /-- the dressing unitaries -/
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L, Commute (H L ω) (lbit (U L ω) i 2)
  /-- power-law tail of the localization constant, uniform in `L` and `i` -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (b : Fin 3) (r : ℕ), M < (1 + (r : ℝ) / ξ) ^ a * tail (U L ω) i b r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ensemble TLIOM localization. -/
def IsTLIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (TLIOMWitness μ H)

end MBL
