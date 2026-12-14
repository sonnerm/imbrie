import imbrie.ext.anderson.Conservation

/-! The remaining quantitative spin estimate in the Anderson exact criterion. -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace Anderson

/-- An exponential mean spin-tail bound for any probability law on potentials. -/
theorem localized_of_mean_spin_decay (μ : Measure Disorder) [IsProbabilityMeasure μ]
    {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    (bound : (L : ℕ) → Fin L → Fin 3 × ℕ → Disorder → ℝ≥0∞)
    (meas : ∀ L (i : Fin L) p, Measurable (bound L i p))
    (dominates : ∀ L (i : Fin L) (p : Fin 3 × ℕ) ω,
      ENNReal.ofReal (tail (spinDressing L ω) i p.1 p.2) ≤ bound L i p ω)
    (decay : ∀ L (i : Fin L) (p : Fin 3 × ℕ),
      (∫⁻ ω, bound L i p ω ∂μ) ≤ ENNReal.ofReal (A * Real.exp (-γ * p.2))) :
    IsLIOMLocalized μ spinFamily := by
  let ξ := 2/γ
  let q := ENNReal.ofReal (Real.exp (-γ/2))
  let series := ∑' p : Fin 3 × ℕ, ENNReal.ofReal A * q^p.2
  have hq : q < 1 := by
    change ENNReal.ofReal _ < 1
    rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
    linarith
  have hseries : series ≠ ⊤ := by
    have hpow := (tsum_geometric_lt_top.mpr hq).ne
    dsimp only [series]
    rw [ENNReal.tsum_prod', tsum_fintype]
    simp only [ENNReal.tsum_mul_left]
    exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpow)
  let scale (r : ℕ) := ENNReal.ofReal (Real.exp (r/ξ))
  refine localized_of_summable_majorant μ spinFamily spinDressing (K := series.toReal)
    (ξ := ξ) (by dsimp [ξ]; positivity) ?_ (fun L i p ω => scale p.2 * bound L i p ω) ?_ ?_ ?_
  · intro L
    apply Filter.Eventually.of_forall
    intro ω
    rw [spin_diagonalization]
    exact Matrix.isDiag_diagonal _
  · intro L i p ω
    rw [weightedTail, ENNReal.ofReal_mul (Real.exp_pos _).le]
    change scale p.2 * _ ≤ scale p.2 * _
    gcongr
    exact dominates L i p ω
  · intro L i p
    exact measurable_const.mul (meas L i p)
  · intro L i
    rw [ENNReal.ofReal_toReal hseries]
    apply ENNReal.tsum_le_tsum
    intro p
    rw [lintegral_const_mul _ (meas L i p)]
    apply le_trans (b := scale p.2 * ENNReal.ofReal (A * Real.exp (-γ * p.2)))
    · gcongr
      exact decay L i p
    apply le_of_eq
    dsimp only [scale, q, ξ]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hA, ← Real.exp_nat_mul]
    congr 1
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- A uniform exponential bound on a measurable upper bound for each spin tail
yields the original exact predicate for the unit-hopping Anderson chain.
The majorants can depend on the sample, length, site, radius and Pauli axis. -/
theorem anderson_localized_of_mean_spin_decay (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    (bound : (L : ℕ) → Fin L → Fin 3 × ℕ → Disorder → ℝ≥0∞)
    (meas : ∀ L (i : Fin L) p, Measurable (bound L i p))
    (dominates : ∀ L (i : Fin L) (p : Fin 3 × ℕ) ω,
      ENNReal.ofReal (tail (spinDressing L ω) i p.1 p.2) ≤ bound L i p ω)
    (decay : ∀ L (i : Fin L) (p : Fin 3 × ℕ),
      (∫⁻ ω, bound L i p ω ∂(disorderLaw ν)) ≤ ENNReal.ofReal (A * Real.exp (-γ * p.2))) :
    IsLIOMLocalized (disorderLaw ν) spinFamily :=
  localized_of_mean_spin_decay (disorderLaw ν) hA hγ bound meas dominates decay

end Anderson
