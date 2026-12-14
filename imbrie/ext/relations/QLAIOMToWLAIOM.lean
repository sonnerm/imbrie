import imbrie.ext.properties.QLAIOM
import imbrie.ext.wliom.WLAIOM

/-!
# QLAIOM implies WLAIOM

The quasi-polynomial weight `exp(κ log²(1+r))` of `MBL.QLAIOMWitness`
(`properties/QLAIOM.lean`) dominates every power of the distance. So a QLAIOM
witness is a WLAIOM witness (`wliom/WLAIOM.lean`) with the same frames,
diagonal, error and probability exponent.

`wliom/WLAIOM.lean` and `wliom/Definition.lean` on this branch are the files of
the branch `CurrentBest`, unchanged (same git blobs).
-/

open MeasureTheory Matrix Filter
open scoped Topology ENNReal

noncomputable section

namespace MBL

/-- Every power of the distance is dominated by the quasi-polynomial weight:
`(r+1)^k ≤ exp(k²/(4κ)) · exp(κ log²(1+r))`. -/
theorem pow_le_quasiWeight {κ : ℝ} (hκ : 0 < κ) (k r : ℕ) :
    ((r : ℝ) + 1) ^ k ≤ Real.exp ((k : ℝ) ^ 2 / (4 * κ)) * quasiWeight κ r := by
  have pos : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  have e : ((r : ℝ) + 1) ^ k = Real.exp (Real.log (1 + (r : ℝ)) * (k : ℝ)) := by
    rw [Real.exp_mul, Real.exp_log pos, Real.rpow_natCast, add_comm]
  rw [e, quasiWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  generalize Real.log (1 + (r : ℝ)) = x
  have split : (k : ℝ) ^ 2 / (4 * κ) + κ * x ^ 2 - x * (k : ℝ) =
      (2 * κ * x - (k : ℝ)) ^ 2 / (4 * κ) := by
    field_simp
    ring
  have nonneg : 0 ≤ (2 * κ * x - (k : ℝ)) ^ 2 / (4 * κ) := by positivity
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}

/-- The same frames, diagonal, error and probability exponent, at every
polynomial tail weight. -/
def QLAIOMWitness.toWLAIOM (w : QLAIOMWitness μ H) : WLAIOMWitness μ H where
  α := w.α
  α_pos := w.α_pos
  U := w.U
  D := w.D
  diagonal := w.diagonal
  ε := w.ε
  ε_tendsto := w.ε_tendsto
  approx := w.approx
  tail_bound := by
    intro k
    have c0 : 0 < Real.exp ((k : ℝ) ^ 2 / (4 * w.κ)) := Real.exp_pos _
    generalize hc : Real.exp ((k : ℝ) ^ 2 / (4 * w.κ)) = c at c0
    have dominate : ∀ r : ℕ, ((r : ℝ) + 1) ^ k ≤ c * quasiWeight w.κ r := fun r => by
      rw [← hc]
      exact pow_le_quasiWeight w.κ_pos k r
    refine ⟨w.K * c ^ w.α, fun L i M hM => ?_⟩
    refine (measure_mono ?_).trans ((w.tail_bound L i (M / c) (by positivity)).trans_eq ?_)
    · rintro ω ⟨a, r, h⟩
      refine ⟨a, r, ?_⟩
      have t0 : 0 ≤ tail (w.U L ω) i a r := by
        unfold tail opNorm
        exact norm_nonneg _
      rw [div_lt_iff₀ c0]
      calc M < ((r : ℝ) + 1) ^ k * tail (w.U L ω) i a r := h
        _ ≤ (c * quasiWeight w.κ r) * tail (w.U L ω) i a r :=
            mul_le_mul_of_nonneg_right (dominate r) t0
        _ = quasiWeight w.κ r * tail (w.U L ω) i a r * c := by ring
    · congr 1
      rw [Real.div_rpow hM.le c0.le, Real.rpow_neg c0.le w.α]
      have : 0 < c ^ w.α := Real.rpow_pos_of_pos c0 _
      field_simp

theorem IsQLAIOMLocalized.isWLAIOMLocalized [IsProbabilityMeasure μ]
    (h : IsQLAIOMLocalized μ H) : IsWLAIOMLocalized μ H := by
  obtain ⟨w⟩ := h
  exact ⟨w.toWLAIOM⟩

end MBL
