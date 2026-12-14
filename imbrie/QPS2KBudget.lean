import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Uniform scalar budgets for the old/fresh-column step distinction. -/
set_option autoImplicit false

namespace QPS2K

/-- Four scalar comparisons, derived below from primitive rates.  They do not
mention any output record or any output sensitivity coefficient. -/
structure Budget (V W' Rt Ro Rp θA θO m : ℝ) : Prop where
  point : V + 2 * m ≤ W'
  atom : V * (1 + θA) + 2 * Rt * m ≤ W'
  ord : V * (1 + θO) + 2 * (Ro + Rp) * m ≤ W'
  pend : V + 2 * Rp * m ≤ W'

private theorem old_rate {W R η θ m r a : ℝ}
    (hW : 0 ≤ W) (hR : 0 ≤ R) (_hη : 0 ≤ η) (hm : 0 ≤ m)
    (hr : r ≤ R) (ha : a ≤ θ) (hmass : m ≤ η * W) :
    W * (1 + a) + 2 * r * m ≤ W * (1 + θ + 2 * R * η) := by
  have h₁ := mul_le_mul_of_nonneg_right hr hm
  have h₂ := mul_le_mul_of_nonneg_left hmass hR
  have h₃ := mul_le_mul_of_nonneg_left ha hW
  nlinarith

private theorem fresh_rate {W R η θ m r : ℝ}
    (hW : 2 * R ≤ W) (hR : 0 ≤ R) (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hm : 0 ≤ m) (hr : r ≤ R) (hmass : m ≤ 1) :
    2 * r * m ≤ W * (1 + θ + 2 * R * η) := by
  have hW0 : 0 ≤ W := le_trans (by linarith) hW
  have h₁ := mul_le_mul_of_nonneg_right hr hm
  have h₂ := mul_le_mul_of_nonneg_left hmass hR
  have h₃ : 0 ≤ θ + 2 * R * η := add_nonneg hθ (mul_nonneg (by linarith) hη)
  have h₄ := mul_nonneg hW0 h₃
  nlinarith

/-- An old column pays only its response and transfer rates. -/
theorem budget_old {W R Rt Ro Rp η θ θA θO m : ℝ}
    (hW : 2 * R ≤ W) (hR : 1 ≤ R) (hRo : 0 ≤ Ro)
    (hRt : Rt ≤ R) (hRop : Ro + Rp ≤ R)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hθA : θA ≤ θ) (hθO : θO ≤ θ)
    (hm : 0 ≤ m) (hmass : m ≤ η * W) :
    Budget W (W * (1 + θ + 2 * R * η)) Rt Ro Rp θA θO m := by
  have hR0 : 0 ≤ R := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hp : Rp ≤ R := by linarith
  refine ⟨?_, old_rate hW0 hR0 hη hm hRt hθA hmass,
    old_rate hW0 hR0 hη hm hRop hθO hmass, ?_⟩
  · simpa using old_rate hW0 hR0 hη hm hR hθ hmass
  · simpa using old_rate hW0 hR0 hη hm hp hθ hmass

/-- A fresh column spends its initial budget once; its input coefficients are
zero, and its total response is at most one. -/
theorem budget_fresh {W R Rt Ro Rp η θ θA θO m : ℝ}
    (hW : 2 * R ≤ W) (hR : 1 ≤ R) (hRo : 0 ≤ Ro)
    (hRt : Rt ≤ R) (hRop : Ro + Rp ≤ R)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hm : 0 ≤ m) (hmass : m ≤ 1) :
    Budget 0 (W * (1 + θ + 2 * R * η)) Rt Ro Rp θA θO m := by
  have hR0 : 0 ≤ R := by linarith
  have hp : Rp ≤ R := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using fresh_rate hW hR0 hη hθ hm hR hmass
  · simpa using fresh_rate hW hR0 hη hθ hm hRt hmass
  · simpa using fresh_rate hW hR0 hη hθ hm hRop hmass
  · simpa using fresh_rate hW hR0 hη hθ hm hp hmass

end QPS2K
