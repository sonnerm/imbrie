import imbrie.FirstScaleWeights
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summable spatial-weight losses and cumulative field-response costs -/

noncomputable section
namespace ImbrieModel.Multiscale.RegularWeights

def weight (k : ℕ) : ℝ := 1+(1/2:ℝ)^k
def decay (c t : ℝ) (k : ℕ) := Real.exp (-c*t*k)
def budget (M c t : ℝ) (k : ℕ) := M*∏ j ∈ Finset.range k, (1+decay c t j)

theorem weight_loss (k : ℕ) : weight k-weight (k+1) = (1/2:ℝ)^(k+1) := by
  simp only [weight,pow_succ]
  ring

theorem weight_strict (k : ℕ) : weight (k+1)<weight k := by
  apply sub_pos.mp
  rw [weight_loss]
  positivity

theorem budget_pos {M c t : ℝ} (hM : 0<M) (k : ℕ) : 0<budget M c t k := by
  unfold budget decay
  positivity

theorem budget_succ (M c t : ℝ) (k : ℕ) : budget M c t (k+1) = budget M c t k*(1+decay c t k) := by
  simp [budget,Finset.prod_range_succ,mul_assoc]

theorem budget_bound {M c t : ℝ} (hM : 0≤M) (cold : Real.exp (-c*t) ≤ 1/2) (k : ℕ) :
    budget M c t k ≤ M*Real.exp 2 := by
  apply mul_le_mul_of_nonneg_left _ hM
  refine (Real.prod_one_add_le_exp_sum _ (by intro j; exact (Real.exp_pos _).le)).trans ?_
  apply Real.exp_le_exp.mpr
  apply (Finset.sum_le_sum (g:=fun j => (1/2:ℝ)^j) ?_).trans (sum_geometric_two_le _)
  intro j _
  simpa [decay,← Real.exp_nat_mul,mul_comm (j:ℝ)] using pow_le_pow_left₀ (Real.exp_pos _).le cold j

/-- A single threshold pays for the inverse loss of spatial weight at all
positive orders, even after all previous field costs have accumulated. -/
theorem uniform_loss (M c : ℝ) (hM : 0<M) (hc : 0<c) :
    ∃ T : ℝ, ∀ t≥T, ∀ k : ℕ, 1≤k →
      36*(4*Real.exp 1*budget M c t k/(weight k-weight (k+1)))*Real.exp (-2*c*t*k)
        ≤ decay c t k ∧ decay c t k ≤ 1 ∧ budget M c t k ≤ M*Real.exp 2 := by
  let D := max 1 (288*Real.exp 1*(M*Real.exp 2))
  have one : 1≤D := le_max_left .. 
  have pos : 0<D := zero_lt_one.trans_le one
  refine ⟨Real.log (2*D)/c,?_⟩
  intro t high k hk
  have expct : 2*D ≤ Real.exp (c*t) := by
    rw [← Real.exp_log (by positivity : 0<2*D)]
    exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hc).1 high])
  have cold : Real.exp (-c*t) ≤ 1/2 := by
    rw [neg_mul,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have power : D*2^k ≤ Real.exp (c*t*k) := by
    calc
      _ ≤ D^k*2^k := mul_le_mul_of_nonneg_right (le_self_pow₀ one (by omega)) (by positivity)
      _ = (2*D)^k := by rw [mul_pow,mul_comm]
      _ ≤ (Real.exp (c*t))^k := pow_le_pow_left₀ (by positivity) expct _
      _ = _ := by rw [←Real.exp_nat_mul]; congr 1; ring
  have bk := budget_bound hM.le cold k
  have old : 288*Real.exp 1*budget M c t k ≤ D := (mul_le_mul_of_nonneg_left bk (by positivity)).trans
    (le_max_right ..)
  have coef : 36*(4*Real.exp 1*budget M c t k/(weight k-weight (k+1))) ≤ Real.exp (c*t*k) := by
    apply le_trans _ power
    rw [weight_loss]
    rw [one_div,inv_pow,div_inv_eq_mul,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right old (by positivity : (0:ℝ)≤2^k)]
  refine ⟨(mul_le_mul_of_nonneg_right coef (Real.exp_pos _).le).trans_eq ?_,?_,bk⟩
  · rw [←Real.exp_add]; unfold decay; congr 1; ring
  · unfold decay
    rw [show -c*t*(k:ℝ) = (k:ℝ)*(-c*t) by ring,Real.exp_nat_mul]
    exact pow_le_one₀ (Real.exp_pos _).le (cold.trans (by norm_num))

end ImbrieModel.Multiscale.RegularWeights
