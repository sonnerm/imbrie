import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # Assembling certificate prices, counts and weights into a tail bound

* `union_tail`: a union bound over a graded family of witnesses (the count `exp(E n)` stays a
  hypothesis, nothing here counts certificates);
* `tail_of_certificates`: with the weight lower bound `n₀ ≥ (log(e+R)/(log(e+1)+Cs))^(1/α)/B`
  this gives `P(Big R) ≤ C exp(-c log(e+R)^(1/α))`.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ImbrieModel.CertificateAssembly

/-- Union bound over a graded family of witnesses with count `exp(E n)` and price
`exp(-h n)` at grade `n`. -/
theorem union_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {κ : ℕ → Type*}
    (W : (n : ℕ) → Finset (κ n)) (Ev : (n : ℕ) → κ n → Set Ω) {E h : ℝ} (hh : E < h)
    (card : ∀ n : ℕ, ((W n).card : ℝ) ≤ exp (E * n))
    (price : ∀ n : ℕ, ∀ T ∈ W n, μ (Ev n T) ≤ ENNReal.ofReal (exp (-h * n))) (n₀ : ℕ) :
    μ (⋃ n ≥ n₀, ⋃ T ∈ W n, Ev n T) ≤
      ENNReal.ofReal (exp (-(h - E) * n₀) / (1 - exp (-(h - E)))) := by
  have hδ : 0 < h - E := by linarith
  have q0 : 0 < exp (-(h - E)) := exp_pos _
  have q1 : exp (-(h - E)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have grade : ∀ n : ℕ, μ (⋃ T ∈ W n, Ev n T) ≤ ENNReal.ofReal (exp (-(h - E) * n)) := by
    intro n
    calc μ (⋃ T ∈ W n, Ev n T) ≤ ∑ T ∈ W n, μ (Ev n T) := measure_biUnion_finset_le _ _
      _ ≤ ∑ T ∈ W n, ENNReal.ofReal (exp (-h * n)) := Finset.sum_le_sum (price n)
      _ = ENNReal.ofReal ((W n).card * exp (-h * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (exp (E * n) * exp (-h * n)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card n) (exp_nonneg _))
      _ = ENNReal.ofReal (exp (-(h - E) * n)) := by
          rw [← Real.exp_add]; congr 2; ring
  have sub : (⋃ n ≥ n₀, ⋃ T ∈ W n, Ev n T) ⊆ ⋃ k : ℕ, ⋃ T ∈ W (n₀ + k), Ev (n₀ + k) T := by
    intro x hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨n, hn, T, hT, hx⟩ := hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨k, T, hT, hx⟩
  have term : ∀ k : ℕ, exp (-(h - E) * ((n₀ + k : ℕ) : ℝ)) =
      exp (-(h - E) * n₀) * exp (-(h - E)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hs : Summable fun k : ℕ => exp (-(h - E) * ((n₀ + k : ℕ) : ℝ)) := by
    simp only [term]
    exact (summable_geometric_of_lt_one q0.le q1).mul_left _
  calc μ (⋃ n ≥ n₀, ⋃ T ∈ W n, Ev n T)
      ≤ μ (⋃ k : ℕ, ⋃ T ∈ W (n₀ + k), Ev (n₀ + k) T) := measure_mono sub
    _ ≤ ∑' k : ℕ, μ (⋃ T ∈ W (n₀ + k), Ev (n₀ + k) T) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (exp (-(h - E) * ((n₀ + k : ℕ) : ℝ))) :=
        ENNReal.tsum_le_tsum fun k => grade (n₀ + k)
    _ = ENNReal.ofReal (∑' k : ℕ, exp (-(h - E) * ((n₀ + k : ℕ) : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => (exp_pos _).le) hs).symm
    _ = ENNReal.ofReal (exp (-(h - E) * n₀) / (1 - exp (-(h - E)))) := by
        congr 1
        simp only [term]
        rw [tsum_mul_left, tsum_geometric_of_lt_one q0.le q1]
        ring

/-- Tail bound from certificates. With `α⁻¹ = ζ`, `δ = λ/2 - E`, `L = log(e+1) + Cs`:
`μ(Big) ≤ C exp(-c log(e+R)^ζ)`, `C = 1/(1 - exp(-δ))`, `c = δ / (B L^ζ)`.
`hn₀` is the conclusion of `CertificateTail.weight_lower_bound`. -/
theorem tail_of_certificates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {κ : ℕ → Type*}
    (W : (n : ℕ) → Finset (κ n)) (Ev : (n : ℕ) → κ n → Set Ω) {E lam : ℝ} (hh : E < lam / 2)
    (card : ∀ n : ℕ, ((W n).card : ℝ) ≤ exp (E * n))
    (price : ∀ n : ℕ, ∀ T ∈ W n, μ (Ev n T) ≤ ENNReal.ofReal (exp (-(lam / 2) * n)))
    {α B Cs R : ℝ} (hB : 0 < B) (hCs : 0 ≤ Cs) (hR : 1 ≤ R) (n₀ : ℕ)
    (hn₀ : (log (exp 1 + R) / (log (exp 1 + 1) + Cs)) ^ α⁻¹ / B ≤ n₀)
    (Big : Set Ω) (hBig : Big ⊆ ⋃ n ≥ n₀, ⋃ T ∈ W n, Ev n T) :
    μ Big ≤ ENNReal.ofReal
      (1 / (1 - exp (-(lam / 2 - E))) *
        exp (-((lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹)) * log (exp 1 + R) ^ α⁻¹)) := by
  have he := exp_pos (1 : ℝ)
  have hL : 0 < log (exp 1 + 1) + Cs := by
    have : 0 < log (exp 1 + 1) := log_pos (by linarith)
    linarith
  have hu : 0 ≤ log (exp 1 + R) := (log_pos (by linarith)).le
  have hδ : 0 < lam / 2 - E := by linarith
  have q1 : exp (-(lam / 2 - E)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq : 0 < 1 - exp (-(lam / 2 - E)) := by linarith
  have main := (measure_mono hBig).trans (union_tail μ W Ev (h := lam / 2) hh card price n₀)
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLz : 0 < (log (exp 1 + 1) + Cs) ^ α⁻¹ := rpow_pos_of_pos hL _
  have key : (lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹) * log (exp 1 + R) ^ α⁻¹ =
      (lam / 2 - E) * ((log (exp 1 + R) / (log (exp 1 + 1) + Cs)) ^ α⁻¹ / B) := by
    rw [Real.div_rpow hu hL.le]
    field_simp
  have hexp : exp (-(lam / 2 - E) * n₀) ≤
      exp (-((lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹)) * log (exp 1 + R) ^ α⁻¹) := by
    apply Real.exp_le_exp.2
    have : -((lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹)) * log (exp 1 + R) ^ α⁻¹ =
        -((lam / 2 - E) * ((log (exp 1 + R) / (log (exp 1 + 1) + Cs)) ^ α⁻¹ / B)) := by
      rw [neg_mul, key]
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hn₀ hδ.le]
  calc exp (-(lam / 2 - E) * n₀) / (1 - exp (-(lam / 2 - E)))
      ≤ exp (-((lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹)) * log (exp 1 + R) ^ α⁻¹) /
          (1 - exp (-(lam / 2 - E))) := by gcongr
    _ = 1 / (1 - exp (-(lam / 2 - E))) *
        exp (-((lam / 2 - E) / (B * (log (exp 1 + 1) + Cs) ^ α⁻¹)) * log (exp 1 + R) ^ α⁻¹) := by
        ring

end ImbrieModel.CertificateAssembly
