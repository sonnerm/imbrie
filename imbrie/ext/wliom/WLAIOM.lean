/-
Weak localization by asymptotic integrals of motion (WLAIOM), for an ensemble: the tails of
WLIOM (`wliom/Definition.lean`), faster than every power of the distance, with the
approximate conservation of PLAIOM (`bounded_mbl/Approximate.lean`).

* `MBL.WLAIOMWitness`, `MBL.IsWLAIOMLocalized`: the definition.

Informal statement. There are unitaries `U_L(ω)`, diagonal matrices `D_L(ω)`, a
deterministic sequence `ε_L → 0` and one exponent `α > 0` such that, with
`τ^a_i = U† σ^a_i U`:

* approximate conservation:  `‖U H_L U† - D_L‖ ≤ ε_L` (a.s.), with no rate asked of `ε_L`;
* tails:  for every power `k` there is `K_k` with
          `sup_L sup_i P(C^k_i > M) ≤ K_k * M^(-α)`, where
          `C^k_i = max_a sup_r (r + 1)^k ‖τ^a_i - Π_{i,r} τ^a_i‖`.

The tail law is uniform in the length, as in WLIOM and PLAIOM. This is not the class
`MBL.IsWLAIOMLocalizedSample` of `plaiom/Definition.lean`, which is for one sequence of
chains and allows a prefactor `K_k L^p`, nor the classes with a radius of `aiom/` and
`heavy_tail_laiom/`.

Inclusions (WLIOM and PLAIOM imply it, and it implies TLAIOM): `bounded_mbl/WLAIOM.lean`.
-/
import imbrie.ext.wliom.Definition
import imbrie.ext.properties.Imbrie

open MeasureTheory Matrix Filter
open scoped Topology ENNReal

noncomputable section

namespace MBL

/-- Data witnessing weak approximate localization (WLAIOM) of the ensemble `H`: the frame,
diagonal and error of `PLAIOMWitness`, with the tail law of `WLIOMWitness`. -/
structure WLAIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- tail exponent, the same for every power: `P(C^k_i > M) ≤ K_k * M^(-α)` -/
  α : ℝ
  α_pos : 0 < α
  /-- the dressing unitaries -/
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  /-- the diagonal approximation of the dressed Hamiltonian -/
  D : (L : ℕ) → Ω → Op L
  diagonal : ∀ L ω, (D L ω).IsDiag
  /-- the deterministic operator-norm error -/
  ε : ℕ → ℝ
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  /-- the dressed Hamiltonian is within `ε L` of the diagonal matrix -/
  approx : ∀ L, ∀ᵐ ω ∂μ, opNorm (Imbrie.inEigenbasis (U L ω) (H L ω) - D L ω) ≤ ε L
  /-- power-law tail of the localization constant at every polynomial weight, uniform in `L`
  and `i` -/
  tail_bound : ∀ k : ℕ, ∃ K : ℝ, ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < ((r : ℝ) + 1) ^ k * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak (superpolynomial) approximate localization of an ensemble. -/
def IsWLAIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (WLAIOMWitness μ H)

end MBL
