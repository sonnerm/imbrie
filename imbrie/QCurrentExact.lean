import imbrie.AJRate
import imbrie.QCurrentExactCore

/-!
# Exact endpoint for the project's quasi-polynomial locality predicate

This module imports the original AJRate chain and keeps exact diagonalization and the same entire spin frame.
It does not claim to produce the analytic RG inputs for Imbrie's model.
The definitions Config, Op, lbit, tail, quasiWeight are the original source definitions.
-/

noncomputable section
open MeasureTheory

namespace ImbrieModel.QCurrentExact
open MBL

/-- Fixed-coupling exact endpoint, from the same existing halves. -/
theorem exact_of_halves
    {E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder}
    {P : DisorderLaw} {γ ζ C₀ c₀ Kw μ : ℝ}
    (hζ : 2 ≤ ζ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hKw : 1 ≤ Kw) (hμ : 0 < μ)
    (det : AJTarget.DeterministicOn E γ Kw μ)
    (prob : AJTarget.ProbabilityOn E P γ ζ C₀ c₀) :
    IsExactQLIOMLocalized (law P) (hamiltonian γ) := by
  obtain ⟨K, _, bounds⟩ := AJRate.tail_law_le hζ hC₀ hc₀ hKw hμ
  choose V R diag tailR lawR using AJTarget.fixed_reductionOn hKw det prob
  refine ⟨{ κ := c₀/4, K := K, α := 1, κ_pos := by positivity,
            α_pos := one_pos, U := V, diagonalizes := ?_, tail_bound := ?_ }⟩
  · intro L
    exact Filter.Eventually.of_forall (diag L)
  · intro L i M hM
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact bounds P L (V L) (R L) (tailR L) (lawR L) i M hM

/-- Exact version of the user's small-coupling target. -/
def ExactQStatement (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ →
    LLA P γ ν C → IsExactQLIOMLocalized (law P) (hamiltonian γ)

/-- Zero coupling, kept separate so the nonzero-coupling RG needs no extra work. -/
theorem exact_zero (P : DisorderLaw) :
    IsExactQLIOMLocalized (law P) (hamiltonian 0) := by
  refine ⟨{ κ := 1, K := 0, α := 1, κ_pos := one_pos, α_pos := one_pos,
            U := fun _ _ => 1, diagonalizes := ?_, tail_bound := ?_ }⟩
  · intro L
    apply Filter.Eventually.of_forall
    intro ω
    simp [hamiltonian, boxHam_zero, Imbrie.inEigenbasis, bareDiagonal]
  · intro L i M hM
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro ω ⟨a, r, hlt⟩
    rw [tail_one, mul_zero] at hlt
    exact (not_lt.mpr hM.le hlt).elim

/-- Retains exactness, with precisely AJRate.TwoHalvesOnLe as its input. -/
theorem exactQ_of_twoHalvesOnLe
    {E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder}
    {P : DisorderLaw} (h : AJRate.TwoHalvesOnLe E P) : ExactQStatement P := by
  intro ν C hν
  by_cases hC : C ≤ 0
  · exact ⟨1, one_pos, fun γ _ lla => (LLAVacuous.not_LLA_of_nonpos hC lla).elim⟩
  obtain ⟨δ, hδ, run⟩ := h ν (max C 1) hν (le_max_right ..)
  refine ⟨δ/2, by positivity, ?_⟩
  intro γ small lla
  by_cases z : γ = 0
  · subst γ
    exact exact_zero P
  obtain ⟨ζ, C₀, c₀, Kw, μ, hζ, hC₀, hc₀, hKw, hμ, det, prob⟩ :=
    run γ (abs_pos.mpr z) (by linarith)
      (LLA.mono_C (lt_of_not_ge hC) (le_max_left ..) lla)
  exact exact_of_halves hζ hC₀ hc₀ hKw hμ det prob

end ImbrieModel.QCurrentExact
