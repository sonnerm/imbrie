import imbrie.ext.properties.QLAIOM

/-! # Log-squared weights for the hull and exterior estimates

On radii below four times a hull size, the weight is absorbed by the
log-squared hull price. On the exterior it is dominated by exponential
decay. Both inequalities hold with the same positive weight parameter.
-/

noncomputable section
namespace MBL

theorem quasiWeight_mono_radius {κ : ℝ} (hκ : 0 ≤ κ) {r s : ℕ} (h : r ≤ s) :
    quasiWeight κ r ≤ quasiWeight κ s := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r] : 1 ≤ 1 + (r:ℝ)))
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left h 1)) 2

/-- Dilation by four costs at most a factor sixteen in the log-squared exponent. -/
theorem quasiWeight_four_mul_le {κ : ℝ} (hκ : 0 ≤ κ) (m : ℕ) :
    quasiWeight κ (4*m) ≤ Real.exp (16*κ*Real.log (1+(m:ℝ))^2) := by
  apply Real.exp_le_exp.mpr
  push_cast
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have poly : 1 + 4*(m:ℝ) ≤ (1+(m:ℝ))^4 := by
    nlinarith only [pow_nonneg hm 2,pow_nonneg hm 3,pow_nonneg hm 4]
  have logle := Real.log_le_log (by positivity : 0 < 1 + 4*(m:ℝ)) poly
  rw [Real.log_pow] at logle
  have sq := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 1 + 4*(m:ℝ))) logle 2
  calc
    _ ≤ κ*((4:ℝ)*Real.log (1+(m:ℝ)))^2 := mul_le_mul_of_nonneg_left sq hκ
    _ = _ := by ring

/-- For arbitrary positive exponential rate and any nonnegative log-squared
rate, the weighted exterior exponential has a uniform explicit bound. -/
theorem quasiWeight_mul_decay_le {κ rate : ℝ} (hκ : 0 ≤ κ) (hrate : 0 < rate) (r : ℕ) :
    quasiWeight κ r * Real.exp (-rate*r) ≤ Real.exp (rate + 64*κ^2/rate) := by
  let x := 1 + (r:ℝ)
  have x1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have x0 := zero_le_one.trans x1
  have logle := Real.log_le_rpow_div x0 (by norm_num : 0 < (1/4:ℝ))
  have sq := pow_le_pow_left₀ (Real.log_nonneg x1) logle 2
  have fourth : (x ^ (1/4:ℝ))^2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul x0]
    norm_num
  have logBound : (Real.log x)^2 ≤ 16*Real.sqrt x := by
    rw [div_pow, fourth] at sq
    exact sq.trans_eq (by ring)
  unfold quasiWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have young : 16*κ*Real.sqrt x - rate*(Real.sqrt x)^2 ≤ 64*κ^2/rate := by
    apply (le_div_iff₀ hrate).mpr
    nlinarith only [sq_nonneg (rate*Real.sqrt x - 8*κ)]
  rw [Real.sq_sqrt x0] at young
  change κ*(Real.log x)^2 + -rate*(r:ℝ) ≤ _
  dsimp only [x] at young logBound ⊢
  linarith only [young, mul_le_mul_of_nonneg_left logBound hκ]

/-- A single logarithmic weight compares the exterior decay and the physical
hull price. Here the chosen logarithmic rate is one sixteenth of the hull rate. -/
theorem exists_quasiWeight_profile {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ (∀ r : ℕ, quasiWeight κ r ≤ D * Real.exp (B*r)) ∧
      ∀ m : ℕ, 2*quasiWeight κ (4*m) ≤ D * Real.exp (A*(1+Real.log (1+(m:ℝ))^2)) := by
  let κ := A/16
  let D := max 2 (Real.exp (B+64*κ^2/B))
  have hk : 0 < κ := div_pos hA (by norm_num)
  have hD : 2 ≤ D := le_max_left ..
  refine ⟨κ,D,hk,by linarith,?_,?_⟩
  · intro r
    have ext := (quasiWeight_mul_decay_le hk.le hB r).trans (le_max_right 2 _)
    change quasiWeight κ r * Real.exp (-B*r) ≤ D at ext
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at ext
    exact (div_le_iff₀ (Real.exp_pos _)).mp ext
  · intro m
    have hull := quasiWeight_four_mul_le hk.le m
    have sl : 16*κ = A := by dsimp [κ]; ring
    rw [sl] at hull
    have dil := hull.trans (Real.exp_le_exp.mpr
      (show A*Real.log (1+(m:ℝ))^2 ≤ A*(1+Real.log (1+(m:ℝ))^2) by linarith))
    exact mul_le_mul hD dil (quasiWeight_pos ..).le (by linarith)

end MBL
