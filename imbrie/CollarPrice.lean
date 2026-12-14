import imbrie.CollarGeometry
import imbrie.ScaleClass

/-! # Paying the scale-one hull price -/

open MBL MeasureTheory BoundedMBL.Multiscale
open scoped ENNReal

noncomputable section
namespace ImbrieModel.Multiscale

/-- A large enough logarithmic coupling pays the anchored first-collar
estimate for every size bin, including the event of a component of any size. -/
theorem law_first_collar_hullPrice (P : DisorderLaw) {t : ℝ} (p : Prices t)
    (ht : 40 ≤ t) (density : 24 * (P.densityBound : ℝ) ≤ Real.exp (t/40))
    (factor : 24 ≤ p.hullFactor) (rate : p.hullRate ≤ 1/1200)
    {L : ℕ} (o : ℤ) (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ firstCollarComponents (Real.exp (-t/20)) o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m := by
  let ε := Real.exp (-t/20)
  let q := 2 * (3 * (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε)))
  have tid : 0 ≤ t := by linarith
  have qreal : q = ENNReal.ofReal (24 * (P.densityBound : ℝ) * ε) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    dsimp [q]
    ring
  have qrate : q ≤ ENNReal.ofReal (Real.exp (-t/40)) := by
    rw [qreal]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (t/40) * ε := mul_le_mul_of_nonneg_right density (Real.exp_pos _).le
      _ = _ := by dsimp [ε]; rw [← Real.exp_add]; congr 1; ring
  have qsmall : q ≤ 2⁻¹ := by
    apply qrate.trans
    have ex : Real.exp (-t/40) ≤ 1/2 := by
      rw [show -t/40 = -(t/40) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (t/40)]
    refine (ENNReal.ofReal_le_ofReal ex).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [one_div]
  have law0 := law_first_collar_nearHull_le P ε o i m qsmall
  let n := max 1 (m/3)
  have enough : m+1 ≤ 6*n := by dsimp [n]; omega
  have enoughReal : (m:ℝ)+1 ≤ 6*(n:ℝ) := by exact_mod_cast enough
  have qp : q^n ≤ ENNReal.ofReal (Real.exp (-(t/240)*((m:ℝ)+1))) := by
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-t/40)))^n := pow_le_pow_left' qrate _
      _ = ENNReal.ofReal (Real.exp (-t/40*(n:ℝ))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left enoughReal tid]))
  refine law0.trans ?_
  change 24*q^n ≤ _
  refine (mul_le_mul_right qp 24).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  unfold hullPrice
  apply ENNReal.ofReal_le_ofReal
  let x : ℝ := 1+(m:ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have xpos : 0 < x := by linarith
  have logpos : 0 ≤ Real.log x := Real.log_nonneg hx
  have log_bound : Real.log x ≤ 2 * Real.sqrt x := by
    have k := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr xpos)
    rw [Real.log_sqrt xpos.le] at k
    linarith
  have log_sq : 1 + Real.log x ^ 2 ≤ 5*x := by
    have k := pow_le_pow_left₀ logpos log_bound 2
    nlinarith only [k, Real.sq_sqrt xpos.le, hx]
  have exponent : p.hullRate*t*(1+Real.log x^2) ≤ (t/240)*x := by
    calc
      _ ≤ p.hullRate*t*(5*x) := mul_le_mul_of_nonneg_left log_sq
        (mul_nonneg p.hullRate_pos.le tid)
      _ ≤ (1/1200)*t*(5*x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate tid) (by positivity)
      _ = _ := by ring
  change 24 * Real.exp (-(t/240)*((m:ℝ)+1)) ≤
    p.hullFactor * Real.exp (-p.hullRate*t*(1+Real.log x^2))
  rw [add_comm (m : ℝ) 1]
  exact mul_le_mul factor (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    (by linarith)

end ImbrieModel.Multiscale
