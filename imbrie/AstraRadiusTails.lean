import imbrie.AstraRadius

/-! # Two consequences for the same frame

The first bound controls every radius past a specified distance at once.
The second allows arbitrary log-squared weights and arbitrarily high powers
in the probability estimate. It uses the strict inequality 2 < ζ.
-/

set_option autoImplicit false
noncomputable section
open MBL ImbrieModel ImbrieModel.QCurrentExact MeasureTheory Real

namespace AstraRadius

variable {A b κ p γ : ℝ} {P : DisorderLaw}

/-- The exceptional set is per site, simultaneously in all directions and
all distances at least twice the specified cutoff. -/
theorem Witness.exponential (w : Witness P γ A b) (L : ℕ) (i : Fin L) (m : ℕ) :
    law P {ω | ∃ (a : Fin 3) (r : ℕ), 2*m ≤ r ∧
      18 * Kw * exp (-(r : ℝ) / 8) < tail (w.U L ω) i a r} ≤
      ENNReal.ofReal (A * exp (-b * log (exp 1 + m) ^ ζ)) := by
  refine (measure_mono ?_).trans (w.rare L i m)
  rintro ω ⟨a, r, hr, bad⟩
  change m < w.R L i ω
  by_contra! h
  have hR : 2 * (w.R L i ω : ℝ) ≤ r := by exact_mod_cast (show 2 * w.R L i ω ≤ r by omega)
  have hk := zero_lt_one.trans_le one_le_Kw
  have pref : 2 * (w.R L i ω : ℝ) + 1 ≤ 9 * exp ((r : ℝ) / 8) := by
    linarith [add_one_le_exp ((r : ℝ) / 8), exp_pos ((r : ℝ) / 8)]
  apply bad.not_ge
  refine (w.decay L i ω a r (by omega)).trans ?_
  calc
    _ ≤ 2 * Kw * (9 * exp ((r : ℝ) / 8)) * exp (-(r : ℝ) / 4) := by
      gcongr
      linarith
    _ = 18 * Kw * exp (-(r : ℝ) / 8) := by
      rw [show -(r : ℝ) / 8 = (r : ℝ) / 8 + -(r : ℝ) / 4 by ring, exp_add]
      ring

/-- A logarithmic power strictly above two absorbs any fixed log-squared weight. -/
private theorem first_power (hA : 0 < A) (hb : 0 < b) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P γ} (w : Witness P γ A b) L i (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (w.U L ω) i a r} ≤
        ENNReal.ofReal (K / M) := by
  let D := 4 * κ * Master.qOne κ b ζ ^ 2
  obtain ⟨K, hK, bounds⟩ := AJRate.tail_law_le (le_refl (2 : ℝ))
    (show 0 < A * exp D by positivity) (show 0 < 4 * κ by positivity)
    one_le_Kw (show (0 : ℝ) < 1/2 by norm_num)
  rw [show 4 * κ / 4 = κ by ring] at bounds
  refine ⟨K, hK, ?_⟩
  intro P γ w L
  refine bounds P L (w.U L) (fun ω i => w.R L i ω)
    (Filter.Eventually.of_forall fun ω i => w.decay L i ω) ?_
  intro i m
  refine (w.rare L i m).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← exp_add, rpow_two]
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply exp_le_exp.mpr
  have hq := log_nonneg (show 1 ≤ exp 1 + m by
    linarith [one_le_exp (show (0 : ℝ) ≤ 1 by norm_num), Nat.cast_nonneg (α := ℝ) m])
  unfold D
  linarith [Master.stretched_bound hκ hb two_lt hq]

/-- Uniformly in the physical law and coupling, the original probability
bound holds for any prescribed weight and any real power at least one. -/
theorem powers (hA : 0 < A) (hb : 0 < b) (hκ : 0 < κ) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P γ} (w : Witness P γ A b) L i (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (w.U L ω) i a r} ≤
        ENNReal.ofReal (K * M ^ (-p)) := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨K, hK, bound⟩ := first_power hA hb (mul_pos hκ hp0)
  refine ⟨K * 2 ^ (p-1), by positivity, ?_⟩
  intro P γ w L i M hM
  have eq : K * 2 ^ (p-1) * M ^ (-p) = K / (M ^ p / 2 ^ (p-1)) := by
    rw [rpow_neg hM.le, div_div_eq_mul_div, div_eq_mul_inv]
  rw [eq]
  refine (measure_mono ?_).trans (bound w L i _ (by positivity))
  rintro ω ⟨a, r, h⟩
  refine ⟨a, r, (div_lt_iff₀ (by positivity)).2 ?_⟩
  let t := tail (w.U L ω) i a r
  have ht : 0 ≤ t := tail_nonneg ..
  have h2 : t ^ p ≤ t * 2 ^ (p - 1) := by
    calc
      _ = t * t ^ (p-1) := by
        have ht' : 0 < t := pos_of_mul_pos_right (hM.trans h) (quasiWeight_pos ..).le
        calc
          _ = t ^ ((1 : ℝ) + (p-1)) := by ring_nf
          _ = _ := by rw [rpow_add ht', rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow ht (WeakLink.tail_le_two ..) (sub_nonneg.mpr hp)) ht
  have hw : quasiWeight κ r ^ p = quasiWeight (κ*p) r := by
    unfold quasiWeight
    rw [← exp_mul]
    congr 1
    ring
  have hlt := rpow_lt_rpow hM.le h hp0
  rw [mul_rpow (quasiWeight_pos ..).le ht, hw] at hlt
  rw [mul_assoc]
  exact hlt.trans_le (mul_le_mul_of_nonneg_left h2 (quasiWeight_pos ..).le)

/-- Direct comparison with the inherited exact target, with the same U. -/
theorem Witness.exact (w : Witness P γ A b) (hA : 0 < A) (hb : 0 < b)
    (hκ : 0 < κ) (hp : 1 ≤ p) :
    ∃ v : ExactQLIOMWitness (law P) (hamiltonian γ), v.U = w.U ∧ v.κ = κ ∧ v.α = p := by
  obtain ⟨K, _, hK⟩ := powers hA hb hκ hp
  exact ⟨⟨κ, K, p, hκ, zero_lt_one.trans_le hp, w.U,
    fun L => Filter.Eventually.of_forall (w.diag L), hK w⟩, rfl, rfl, rfl⟩

end AstraRadius
