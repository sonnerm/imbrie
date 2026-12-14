import imbrie.QuasiWeights

/-! # Uniform terminal bounds with the interval counting factor -/

noncomputable section
open MBL

namespace ImbrieModel.Multiscale

/-- The log-squared hull price absorbs the weight at radius eight times
the interval size, together with the number of possible nearby anchors. -/
theorem terminal_hull_profile {A : ℝ} (hA : 0 < A) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∀ m : ℕ,
      (2*(m:ℝ)+1)*(2*MBL.quasiWeight κ (8*m))*
        Real.exp (-A*(1+Real.log (1+(m:ℝ))^2)) ≤ D := by
  let κ := A/128
  have hκ : 0 < κ := by positivity
  refine ⟨κ, 4*Real.exp (1/A), hκ, by positivity, ?_⟩
  intro m
  let x := 1+(m:ℝ)
  let l := Real.log x
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hx : 0 < x := by dsimp only [x]; positivity
  have poly : 1+8*(m:ℝ) ≤ x^8 := by
    simpa [x] using one_add_mul_le_pow (a := (m:ℝ)) (by linarith) 8
  have logs := Real.log_le_log (by positivity : 0 < 1+8*(m:ℝ)) poly
  rw [Real.log_pow] at logs
  have log_nonneg : 0 ≤ Real.log (1+8*(m:ℝ)) := Real.log_nonneg (by linarith)
  have dilation : quasiWeight κ (8*m) ≤ Real.exp (64*κ*l^2) := by
    unfold quasiWeight
    push_cast
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ κ*(8*l)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ log_nonneg logs 2) hκ.le
      _ = _ := by ring
  have quadratic : l-(A/2)*l^2 ≤ 1/A := by
    apply (le_div_iff₀ hA).mpr
    nlinarith only [sq_nonneg (A*l-1)]
  have absorb : l+64*κ*l^2-A*(1+l^2) ≤ 1/A := by
    have coeff : 64*κ = A/2 := by dsimp only [κ]; ring
    rw [coeff]
    linarith only [quadratic,hA]
  change (2*(m:ℝ)+1)*(2*quasiWeight κ (8*m))*Real.exp (-A*(1+l^2)) ≤ _
  calc
    _ ≤ (2*x)*(2*Real.exp (64*κ*l^2))*Real.exp (-A*(1+l^2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have scale : 2*(m:ℝ)+1 ≤ 2*x := by dsimp only [x]; linarith
      exact mul_le_mul scale (mul_le_mul_of_nonneg_left dilation (by norm_num))
        (mul_nonneg (by norm_num) (quasiWeight_pos ..).le) (by positivity)
    _ = 4*Real.exp (l+64*κ*l^2-A*(1+l^2)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, show Real.exp l=x from Real.exp_log hx]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr absorb) (by norm_num)

/-- When the distance is at least eight interval sizes, the distance decay
absorbs both the log-squared weight and the number of possible anchors. -/
theorem terminal_pull_profile {b : ℝ} (hb : 0 < b) {κ : ℝ} (hk : 0 ≤ κ) :
    ∃ D > (0:ℝ), ∀ m n : ℕ, 8*m ≤ n →
      MBL.quasiWeight κ n * ((2*(m:ℝ)+1)*Real.exp (-b)^(n-m)) ≤ D := by
  let c := b/4
  have hc : 0 < c := by positivity
  refine ⟨(2/c+1)*Real.exp (c+64*κ^2/c), by positivity, ?_⟩
  intro m n covers
  have hmn : m ≤ n := by omega
  have size : (8:ℝ)*(m:ℝ) ≤ n := by exact_mod_cast covers
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have lin : 2*(m:ℝ)+1 ≤ (2/c+1)*Real.exp (c*n) := by
    have ex := Real.add_one_le_exp (c*n)
    have pos : 0 ≤ c*n := mul_nonneg hc.le hn
    have small : (n:ℝ) ≤ Real.exp (c*n)/c := (le_div_iff₀ hc).2 (by linarith)
    have one : 1 ≤ Real.exp (c*n) := by linarith only [ex,pos]
    calc
      _ ≤ 2*(Real.exp (c*n)/c)+Real.exp (c*n) := by
        linarith only [size, hm, small, one]
      _ = _ := by ring
  have decay : Real.exp (-b)^(n-m) ≤ Real.exp (-c*(n:ℝ))*Real.exp (-c*(n:ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hmn]
    apply Real.exp_le_exp.mpr
    dsimp only [c]
    nlinarith only [mul_le_mul_of_nonneg_left size hb.le, mul_nonneg hb.le hm]
  calc
    _ ≤ quasiWeight κ n * (((2/c+1)*Real.exp (c*n))*
      (Real.exp (-c*(n:ℝ))*Real.exp (-c*(n:ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul lin decay (by positivity) (by positivity))
        (quasiWeight_pos ..).le
    _ = (2/c+1)*(quasiWeight κ n*Real.exp (-c*(n:ℝ))) := by
      have cancel : Real.exp (c*n)*Real.exp (-c*(n:ℝ)) = 1 := by
        rw [← Real.exp_add, show c*n + -c*(n:ℝ) = 0 by ring, Real.exp_zero]
      calc
        _ = (2/c+1)*(quasiWeight κ n*Real.exp (-c*(n:ℝ)))*
            (Real.exp (c*n)*Real.exp (-c*(n:ℝ))) := by ring
        _ = _ := by rw [cancel,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (quasiWeight_mul_decay_le hk hc n) (by positivity)

end ImbrieModel.Multiscale
