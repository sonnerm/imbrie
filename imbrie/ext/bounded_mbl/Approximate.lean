import imbrie.ext.bounded_mbl.Model
import imbrie.ext.properties.Imbrie

/-! # Approximate pseudo-local integrals of motion in the bounded chain -/

open MeasureTheory Matrix Filter
open scoped Topology ENNReal

noncomputable section
namespace MBL

/-- A single spin frame for all sites of a box, with a deterministic
operator-norm error tending to zero in the length and a uniform tail law. -/
structure PLAIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  ξ : ℝ
  K : ℝ
  α : ℝ
  β : ℝ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  β_pos : 0 < β
  β_le_one : β ≤ 1
  U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ
  D : (L : ℕ) → Ω → Op L
  diagonal : ∀ L ω, (D L ω).IsDiag
  ε : ℕ → ℝ
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  approx : ∀ L, ∀ᵐ ω ∂μ, opNorm (Imbrie.inEigenbasis (U L ω) (H L ω) - D L ω) ≤ ε L
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < Real.exp (((r : ℝ) / ξ) ^ β) * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

def IsPLAIOMLocalized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) (β : ℝ) : Prop :=
  ∃ w : PLAIOMWitness μ H, w.β = β

end MBL

namespace BoundedMBL
open MBL

/-- The approximate localization target with the same parameter quantifiers as PStatement. -/
def PAStatement : Prop :=
  ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
    LLA J Δ ν C → ∃ β, IsPLAIOMLocalized law (hamiltonian J Δ) β

end BoundedMBL
