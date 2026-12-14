import imbrie.ext.bounded_mbl.Approximate
import imbrie.ext.properties.QLAIOM

/-!
# The quasi-polynomial approximate target for the bounded chain

`BoundedMBL.QAStatement` weakens `PAStatement`: the spatial tail weight is
`exp(κ log²(1+r))` in place of `exp((r/ξ)^β)`. Every stretched-exponential
witness gives a quasi-polynomial one with the same frames, so
`PAStatement → QAStatement`.
-/

open MeasureTheory Matrix Filter
open scoped Topology ENNReal

noncomputable section
namespace MBL

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}

/-- The same frames, diagonal and error, with the weaker tail weight. -/
def PLAIOMWitness.toQLAIOM (w : PLAIOMWitness μ H) : QLAIOMWitness μ H where
  κ := quasiRate w.ξ w.β
  K := w.K * Real.exp 1 ^ w.α
  α := w.α
  κ_pos := quasiRate_pos w.β_pos
  α_pos := w.α_pos
  U := w.U
  D := w.D
  diagonal := w.diagonal
  ε := w.ε
  ε_tendsto := w.ε_tendsto
  approx := w.approx
  tail_bound := by
    intro L i M hM
    have e0 : 0 < Real.exp 1 := Real.exp_pos 1
    refine (measure_mono ?_).trans ((w.tail_bound L i (M / Real.exp 1) (by positivity)).trans_eq ?_)
    · rintro ω ⟨a, r, h⟩
      refine ⟨a, r, ?_⟩
      have t0 : 0 ≤ tail (w.U L ω) i a r := by
        unfold tail opNorm
        exact norm_nonneg _
      rw [div_lt_iff₀ e0]
      calc M < quasiWeight (quasiRate w.ξ w.β) r * tail (w.U L ω) i a r := h
        _ ≤ (Real.exp 1 * Real.exp (((r : ℝ) / w.ξ) ^ w.β)) * tail (w.U L ω) i a r :=
            mul_le_mul_of_nonneg_right
              (quasiWeight_le_stretched w.ξ_pos w.β_pos w.β_le_one r) t0
        _ = Real.exp (((r : ℝ) / w.ξ) ^ w.β) * tail (w.U L ω) i a r * Real.exp 1 := by ring
    · congr 1
      rw [Real.div_rpow hM.le e0.le, Real.rpow_neg e0.le w.α]
      have : 0 < Real.exp 1 ^ w.α := Real.rpow_pos_of_pos e0 _
      field_simp

theorem IsPLAIOMLocalized.isQLAIOMLocalized [IsProbabilityMeasure μ] {β : ℝ}
    (h : IsPLAIOMLocalized μ H β) : IsQLAIOMLocalized μ H := by
  obtain ⟨w, _⟩ := h
  exact ⟨w.toQLAIOM⟩

end MBL

namespace BoundedMBL
open MBL

/-- The approximate target with quasi-polynomial tail weight, with the same
parameter quantifiers as `PAStatement`. -/
def QAStatement : Prop :=
  ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
    LLA J Δ ν C → IsQLAIOMLocalized law (hamiltonian J Δ)

theorem qaStatement_of_paStatement (h : PAStatement) : QAStatement := by
  intro Δ ν C hν
  obtain ⟨J₀, hJ₀, run⟩ := h Δ ν C hν
  refine ⟨J₀, hJ₀, fun J hJ lla => ?_⟩
  obtain ⟨β, loc⟩ := run J hJ lla
  exact loc.isQLAIOMLocalized

end BoundedMBL
