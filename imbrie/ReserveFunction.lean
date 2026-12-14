import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The reserve function `F(w) = exp (Cs w^α - cs)` and the concavity step `rpow_step`

Stage 1 (Proposition 7.2 of `gemini_reduction_to_theorem_M.md`): for `1 < p < 2`,
`α = log₂ p`, `cs = log (A+2)/(p-1)`, the function `F w = exp (Cs w^α - cs)` satisfies
`F (2v) = (A+2) F(v)^p`, has monotone increments on `[1,∞)` when `Cs α ≥ 1-α`, and is
superadditive: `F u + F v + A F(v)^p ≤ F (u+v)` for `1 ≤ v ≤ u`, `1 ≤ F v`.

Concavity step: `u^ρ + v^ρ - (u+v)^ρ ≥ (2 - 2^ρ) v^ρ` for `0 < ρ < 1`, `0 < v ≤ u`.
-/

namespace ImbrieModel.ReserveFunction

/-! ### A generic increment lemma -/

/-- If `f' ` is a monotone derivative of `f` on `[a,∞)`, then increments of fixed step `v`
are nondecreasing: `f (2v) - f v ≤ f (u+v) - f u` for `a ≤ v ≤ u`. -/
lemma increment_mono_of_deriv (f f' : ℝ → ℝ) (a : ℝ)
    (hd : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Ici a)) {v u : ℝ} (hav : a ≤ v) (hv0 : 0 ≤ v) (hvu : v ≤ u) :
    f (2 * v) - f v ≤ f (u + v) - f u := by
  set φ : ℝ → ℝ := fun x => f (x + v) - f x with hφ
  have hφd : ∀ x, a ≤ x → HasDerivAt φ (f' (x + v) - f' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => f (x + v)) (f' (x + v)) x :=
      HasDerivAt.comp_add_const x v (hd (x + v) (by linarith))
    exact h1.sub (hd x hx)
  have hmono : MonotoneOn φ (Set.Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · intro x hx
      exact (hφd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hφd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : a ≤ x := le_of_lt hx
      rw [(hφd x hx').deriv]
      have := hm (Set.mem_Ici.2 hx') (Set.mem_Ici.2 (by linarith : a ≤ x + v))
        (by linarith : x ≤ x + v)
      linarith
  have h := hmono (Set.mem_Ici.2 hav) (Set.mem_Ici.2 (hav.trans hvu)) hvu
  simp only [hφ] at h
  have e : v + v = 2 * v := by ring
  rw [e] at h
  linarith

/-! ### Stage 1 -/

/-- `α = log₂ p`. -/
noncomputable def alpha (p : ℝ) : ℝ := Real.logb 2 p

/-- `cs = log (A+2) / (p-1)`. -/
noncomputable def cs (A p : ℝ) : ℝ := Real.log (A + 2) / (p - 1)

/-- The reserve function `F w = exp (Cs w^α - cs)`. -/
noncomputable def F (p A Cs w : ℝ) : ℝ := Real.exp (Cs * w ^ alpha p - cs A p)

section Stage1

variable {p A Cs : ℝ}

lemma alpha_pos (hp1 : 1 < p) : 0 < alpha p :=
  Real.logb_pos (by norm_num) hp1

lemma alpha_lt_one (hp1 : 1 < p) (hp2 : p < 2) : alpha p < 1 := by
  unfold alpha
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
  simpa using hp2

/-- `2^α = p`. -/
theorem two_rpow_alpha (hp1 : 1 < p) : (2 : ℝ) ^ alpha p = p :=
  Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

lemma cs_nonneg (hA : 0 ≤ A) (hp1 : 1 < p) : 0 ≤ cs A p := by
  unfold cs
  apply div_nonneg _ (by linarith)
  exact Real.log_nonneg (by linarith)

lemma cs_mul (hp1 : 1 < p) : cs A p * (p - 1) = Real.log (A + 2) := by
  unfold cs
  field_simp [show p - 1 ≠ 0 by linarith]

/-- `F (2v) = (A+2) F(v)^p`. -/
theorem F_double (hp1 : 1 < p) (hA : 0 ≤ A) {v : ℝ} (hv : 0 < v) :
    F p A Cs (2 * v) = (A + 2) * F p A Cs v ^ p := by
  unfold F
  rw [Real.mul_rpow (by norm_num) hv.le, two_rpow_alpha hp1, ← Real.exp_mul]
  have h2 : (A + 2) = Real.exp (Real.log (A + 2)) := (Real.exp_log (by linarith)).symm
  conv_rhs => rw [h2]
  rw [← Real.exp_add]
  congr 1
  linarith [cs_mul (A := A) hp1]

/-- Derivative of `F` at positive points. -/
lemma F_hasDerivAt {w : ℝ} (hw : 0 < w) :
    HasDerivAt (F p A Cs)
      (F p A Cs w * (Cs * (alpha p * w ^ (alpha p - 1)))) w := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ alpha p) (alpha p * w ^ (alpha p - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw.ne')
  have h2 := ((h1.const_mul Cs).sub_const (cs A p)).exp
  exact h2

/-- Exponent whose exponential is `F'` up to the constant `Cs α`. -/
noncomputable def E (p A Cs w : ℝ) : ℝ :=
  Cs * w ^ alpha p - cs A p + (alpha p - 1) * Real.log w

lemma Fp_eq {w : ℝ} (hw : 0 < w) :
    F p A Cs w * (Cs * (alpha p * w ^ (alpha p - 1))) = Cs * alpha p * Real.exp (E p A Cs w) := by
  have : Real.exp ((alpha p - 1) * Real.log w) = w ^ (alpha p - 1) := by
    rw [Real.rpow_def_of_pos hw, mul_comm]
  unfold E F
  rw [Real.exp_add, this]
  ring

lemma Cs_nonneg (hp1 : 1 < p) (hp2 : p < 2) (hC : 1 - alpha p ≤ Cs * alpha p) : 0 ≤ Cs := by
  have ha := alpha_pos hp1
  have hb := alpha_lt_one hp1 hp2
  by_contra h
  have h' : Cs < 0 := not_le.1 h
  linarith [mul_neg_of_neg_of_pos h' ha]

lemma E_hasDerivAt {w : ℝ} (hw : 0 < w) :
    HasDerivAt (E p A Cs) (Cs * (alpha p * w ^ (alpha p - 1)) + (alpha p - 1) * w⁻¹) w := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ alpha p) (alpha p * w ^ (alpha p - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw.ne')
  have h2 := ((h1.const_mul Cs).sub_const (cs A p)).add
    ((Real.hasDerivAt_log hw.ne').const_mul (alpha p - 1))
  exact h2

lemma E_mono (hp1 : 1 < p) (hp2 : p < 2) (hC : 1 - alpha p ≤ Cs * alpha p) :
    MonotoneOn (E p A Cs) (Set.Ici 1) := by
  have ha := alpha_pos hp1
  have hb := alpha_lt_one hp1 hp2
  have hCs := Cs_nonneg hp1 hp2 hC
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro x hx
    have hx' : 0 < x := by have := Set.mem_Ici.1 hx; linarith
    exact (E_hasDerivAt (A := A) (Cs := Cs) hx').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := by have := Set.mem_Ioi.1 hx; linarith
    exact (E_hasDerivAt (A := A) (Cs := Cs) hx').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := Set.mem_Ioi.1 hx
    have hx' : 0 < x := by linarith
    rw [(E_hasDerivAt (A := A) (Cs := Cs) hx').deriv, Real.rpow_sub_one hx'.ne']
    have hxa : 1 ≤ x ^ alpha p := Real.one_le_rpow hx1.le ha.le
    have key : 0 ≤ Cs * alpha p * x ^ alpha p + (alpha p - 1) := by
      have : Cs * alpha p ≤ Cs * alpha p * x ^ alpha p :=
        le_mul_of_one_le_right (mul_nonneg hCs ha.le) hxa
      linarith
    have : Cs * (alpha p * (x ^ alpha p / x)) + (alpha p - 1) * x⁻¹
        = (Cs * alpha p * x ^ alpha p + (alpha p - 1)) / x := by
      field_simp
    rw [this]
    exact div_nonneg key hx'.le

lemma Fp_mono (hp1 : 1 < p) (hp2 : p < 2) (hC : 1 - alpha p ≤ Cs * alpha p) :
    MonotoneOn (fun w => F p A Cs w * (Cs * (alpha p * w ^ (alpha p - 1)))) (Set.Ici 1) := by
  have ha := alpha_pos hp1
  have hCs := Cs_nonneg hp1 hp2 hC
  intro x hx y hy hxy
  have hx' : 0 < x := by have := Set.mem_Ici.1 hx; linarith
  have hy' : 0 < y := by have := Set.mem_Ici.1 hy; linarith
  simp only
  rw [Fp_eq hx', Fp_eq hy']
  have := E_mono (A := A) (Cs := Cs) hp1 hp2 hC hx hy hxy
  have h3 : Real.exp (E p A Cs x) ≤ Real.exp (E p A Cs y) := Real.exp_le_exp.2 this
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hCs ha.le)

/-- Monotone increments of `F` on `[1,∞)`, when `Cs α ≥ 1 - α`. -/
theorem F_increment_mono (hp1 : 1 < p) (hp2 : p < 2) (hC : 1 - alpha p ≤ Cs * alpha p)
    {v u : ℝ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    F p A Cs (2 * v) - F p A Cs v ≤ F p A Cs (u + v) - F p A Cs u :=
  increment_mono_of_deriv (F p A Cs) _ 1
    (fun x hx => F_hasDerivAt (by linarith)) (Fp_mono hp1 hp2 hC) hv (by linarith) hvu

/-- The main statement: `F u + F v + A F(v)^p ≤ F (u+v)` for `1 ≤ v ≤ u`, `1 ≤ F v`. -/
theorem F_superadditive (hp1 : 1 < p) (hp2 : p < 2) (hA : 0 ≤ A)
    (hC : 1 - alpha p ≤ Cs * alpha p) {u v : ℝ} (hv : 1 ≤ v) (hvu : v ≤ u)
    (hF : 1 ≤ F p A Cs v) :
    F p A Cs u + F p A Cs v + A * F p A Cs v ^ p ≤ F p A Cs (u + v) := by
  have h1 := F_increment_mono (A := A) (Cs := Cs) hp1 hp2 hC hv hvu
  have h2 := F_double (A := A) (Cs := Cs) hp1 hA (by linarith : 0 < v)
  have h3 : F p A Cs v ≤ F p A Cs v ^ p := by
    calc F p A Cs v = F p A Cs v ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ F p A Cs v ^ p := Real.rpow_le_rpow_of_exponent_le hF hp1.le
  rw [h2] at h1
  linarith [h1, h3]

lemma F_mono (hp1 : 1 < p) (hp2 : p < 2) (hC : 1 - alpha p ≤ Cs * alpha p) :
    MonotoneOn (F p A Cs) (Set.Ici 0) := by
  have ha := alpha_pos hp1
  have hCs := Cs_nonneg hp1 hp2 hC
  intro x hx y hy hxy
  unfold F
  apply Real.exp_le_exp.2
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Set.mem_Ici.1 hx) hxy ha.le) hCs) _

/-- Symmetric form with the minimum, for arbitrary `u, v ≥ 1` with `1 ≤ F u`, `1 ≤ F v`. -/
theorem F_superadditive_min (hp1 : 1 < p) (hp2 : p < 2) (hA : 0 ≤ A)
    (hC : 1 - alpha p ≤ Cs * alpha p) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hFu : 1 ≤ F p A Cs u) (hFv : 1 ≤ F p A Cs v) :
    F p A Cs u + F p A Cs v + A * (min (F p A Cs u) (F p A Cs v)) ^ p ≤ F p A Cs (u + v) := by
  rcases le_total v u with h | h
  · have hm : F p A Cs v ≤ F p A Cs u :=
      F_mono (A := A) (Cs := Cs) hp1 hp2 hC (Set.mem_Ici.2 (by linarith))
        (Set.mem_Ici.2 (by linarith)) h
    rw [min_eq_right hm]
    exact F_superadditive hp1 hp2 hA hC hv h hFv
  · have hm : F p A Cs u ≤ F p A Cs v :=
      F_mono (A := A) (Cs := Cs) hp1 hp2 hC (Set.mem_Ici.2 (by linarith))
        (Set.mem_Ici.2 (by linarith)) h
    rw [min_eq_left hm]
    have := F_superadditive hp1 hp2 hA hC hu h hFu
    rw [add_comm v u] at this
    linarith

/-- `log w ≤ w^α / (α e)` for `w > 0`, `α > 0`. -/
lemma log_le_rpow_div {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    Real.log w ≤ w ^ α / (α * Real.exp 1) := by
  have hwa : 0 < w ^ α := Real.rpow_pos_of_pos hw α
  have h1 : Real.log (w ^ α / Real.exp 1) ≤ w ^ α / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hwa (Real.exp_pos 1))
  rw [Real.log_div hwa.ne' (Real.exp_pos 1).ne', Real.log_rpow hw, Real.log_exp] at h1
  rw [le_div_iff₀ (mul_pos hα (Real.exp_pos 1))]
  have he := Real.exp_pos 1
  have : (α * Real.log w) * Real.exp 1 ≤ w ^ α := by
    have h2 : α * Real.log w ≤ w ^ α / Real.exp 1 := by linarith
    rwa [le_div_iff₀ he] at h2
  linarith

/-- Linear lower bound: for `Λ ≥ 1`, `Cs ≥ cs + log Λ + 1/(α e)` gives `Λ w ≤ F w` on `w ≥ 1`.
(The threshold stated in the brief is correct.) -/
theorem linear_le_F (hp1 : 1 < p) (hA : 0 ≤ A) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hC : cs A p + Real.log Λ + 1 / (alpha p * Real.exp 1) ≤ Cs) {w : ℝ} (hw : 1 ≤ w) :
    Λ * w ≤ F p A Cs w := by
  have ha := alpha_pos hp1
  have hc0 := cs_nonneg hA hp1
  have hw0 : 0 < w := by linarith
  have hl : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have hwa : 1 ≤ w ^ alpha p := Real.one_le_rpow hw ha.le
  have hlog := log_le_rpow_div ha hw0
  have hΛ0 : 0 < Λ := by linarith
  have : Λ * w = Real.exp (Real.log Λ + Real.log w) := by
    rw [Real.exp_add, Real.exp_log hΛ0, Real.exp_log hw0]
  rw [this]
  unfold F
  apply Real.exp_le_exp.2
  have e1 : w ^ alpha p / (alpha p * Real.exp 1) = (1 / (alpha p * Real.exp 1)) * w ^ alpha p := by
    ring
  rw [e1] at hlog
  have hB : 0 ≤ cs A p + Real.log Λ := by linarith
  have hB1 : cs A p + Real.log Λ ≤ (cs A p + Real.log Λ) * w ^ alpha p :=
    le_mul_of_one_le_right hB hwa
  have hCw := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ w ^ alpha p)
  linarith

end Stage1

lemma two_rpow_lt_two {ρ : ℝ} (hρ : ρ < 1) : (2 : ℝ) ^ ρ < 2 := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hρ
  simpa using this

/-- Concavity step: for `u ≥ v > 0`, `u^ρ + v^ρ - (u+v)^ρ ≥ (2 - 2^ρ) v^ρ`. -/
lemma rpow_step {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    (2 - (2 : ℝ) ^ ρ) * v ^ ρ ≤ u ^ ρ + v ^ ρ - (u + v) ^ ρ := by
  have hmain := increment_mono_of_deriv (fun x : ℝ => -(x ^ ρ))
    (fun x : ℝ => -(ρ * x ^ (ρ - 1))) v
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (by linarith : x ≠ 0))).neg)
    (by
      intro x hx y hy hxy
      have hx' : 0 < x := lt_of_lt_of_le hv (Set.mem_Ici.1 hx)
      simp only
      have : y ^ (ρ - 1) ≤ x ^ (ρ - 1) :=
        Real.rpow_le_rpow_of_nonpos hx' hxy (by linarith)
      exact neg_le_neg (mul_le_mul_of_nonneg_left this h0.le))
    le_rfl hv.le hvu
  beta_reduce at hmain
  rw [Real.mul_rpow (by norm_num) hv.le] at hmain
  linarith

end ImbrieModel.ReserveFunction
