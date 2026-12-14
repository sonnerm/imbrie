import imbrie.I1BRun
import imbrie.I1GateDer

/-!
# I1BModel: one-qubit Pauli matrices, gate cutoff, and constants (`C0`) of the one-site model

Round of 2026-12-07, worker B1. One site (`Q = Fin 2`) Pauli matrices `σx`, `σz`, the gate cutoff
`ϑ0` and its derivative bound `Cϑ0`, the prefix cutoff `cut0`, and the run constants `C0` (`I1BRun.Consts`).
-/

set_option autoImplicit false

noncomputable section

namespace I1BModel

open I1BRun MeasureTheory

/-! ## 1. One qubit -/

abbrev Q := Fin 2
abbrev Mat := Matrix Q Q ℂ

def σx : Mat := Matrix.of fun i j => if i = j then 0 else 1
def σz : Mat := Matrix.diagonal fun i => if i = 0 then 1 else -1

theorem σx_mul_σx : σx * σx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_star : star σx = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, Matrix.star_apply]

theorem σz_star : star σz = σz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, Matrix.star_apply]

/-! ## 2. The functions of the model -/

/-- The gate function `ϑ(s) = smoothTransition(2 − 4s)`. -/
abbrev ϑ0 : ℝ → ℝ := I1GateDer.cutoff

theorem ϑ0_range (s : ℝ) : 0 ≤ ϑ0 s ∧ ϑ0 s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_Cϑ : ∃ C : ℝ, ∀ s, |deriv ϑ0 s| ≤ C := by
  have hd0 : ∀ s : ℝ, 1 / 2 < s → deriv I1GateDer.cutoff s = 0 := by
    intro s hs
    have h : I1GateDer.cutoff =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using I1GateDer.cutoff_eq_zero (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  have hd1 : ∀ s : ℝ, s < 1 / 4 → deriv I1GateDer.cutoff s = 0 := by
    intro s hs
    have h : I1GateDer.cutoff =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr using I1GateDer.cutoff_eq_one (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    I1GateDer.cutoff_contDiff.continuous_deriv_one.continuousOn
  refine ⟨max C 0, fun s => ?_⟩
  by_cases h1 : s < 1 / 4
  · rw [hd1 s h1, abs_zero]; exact le_max_right _ _
  by_cases h2 : 1 / 2 < s
  · rw [hd0 s h2, abs_zero]; exact le_max_right _ _
  · exact (hC s ⟨not_lt.1 h1, not_lt.1 h2⟩).trans (le_max_left _ _)

def Cϑ0 : ℝ := Classical.choose exists_Cϑ

theorem Cϑ0_spec (s : ℝ) : |deriv ϑ0 s| ≤ Cϑ0 := Classical.choose_spec exists_Cϑ s

theorem Cϑ0_nonneg : 0 ≤ Cϑ0 := (abs_nonneg _).trans (Cϑ0_spec 0)

theorem ϑ0_deriv_zero (s : ℝ) (hs : 1 / 2 < s) : deriv ϑ0 s = 0 := by
  have h : I1GateDer.cutoff =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr using I1GateDer.cutoff_eq_zero (le_of_lt hr)
  rw [h.deriv_eq, deriv_const]

/-- The prefix cutoff `χ` (RS 1.1 step 1). -/
def cut0 : I1P3Aux.Cutoff := Classical.choose I1P3Aux.exists_cutoff

/-! ## 3. The constants -/

/-- `μ_0 = δ_0`: `Ψ_B` is the identity, `c_ψ = 0`. -/
abbrev μ0 : Measure ℝ := Measure.dirac 0

theorem m1_zero : ∫ t, |t| ∂μ0 = 0 := by
  rw [TC.W1_moment]
  simp

def θm0 (_ : ℕ) : ℝ :=
  2 * Cϑ0 * ((1 : ℕ) : ℝ) * (3 + 0) / 1 + 2 * (∫ t, |t| ∂μ0) * (3 / 2 / 1 + 0 * 1 / 1 ^ 2)

def θs0 (_ : ℕ) : ℝ := 2 * Cϑ0 * ((1 : ℕ) : ℝ) * (3 + 0) / 1 + 3 / 1

def Θ0 (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (θm0 j + θs0 j)

theorem θm0_nonneg (j : ℕ) : 0 ≤ θm0 j := by
  unfold θm0
  rw [m1_zero]
  have := Cϑ0_nonneg
  positivity

theorem θs0_nonneg (j : ℕ) : 0 ≤ θs0 j := by
  unfold θs0
  have := Cϑ0_nonneg
  positivity

def Kp0 : ℝ := 2 * (4 * cut0.X1 + 2) / 1 * (1 / 4 : ℝ) ^ (1 - (1 / 2 : ℝ))

def S0 : I1Ser.SerPar where
  Kpre := max Kp0 1
  Cser := 1
  τ0 := 1
  ε := 1 / 4
  κ := 0
  Θ := Θ0
  a := fun j => 2 ^ j
  Kpre_nonneg := le_max_of_le_right zero_le_one
  Cser_nonneg := zero_le_one
  τ0_pos := one_pos
  τ0_le := le_rfl
  ε_pos := by norm_num
  ε_le := by norm_num
  κ_nonneg := le_rfl
  Θ_nonneg k := Finset.sum_nonneg fun j _ => add_nonneg (θm0_nonneg j) (θs0_nonneg j)
  a_nonneg j := by positivity

theorem S0_K_mono : Monotone S0.K :=
  monotone_nat_of_le_succ (S0.K_mono le_rfl)

theorem S0_K_one_le (k : ℕ) : 1 ≤ S0.K k :=
  (le_max_right Kp0 1).trans (S0_K_mono (Nat.zero_le k))

/-- `Γ = γ/ε`, chosen small enough for the budget. -/
def Γ0 : ℝ := 1 / (180 * S0.K 3)

theorem Γ0_pos : 0 < Γ0 := by
  have := S0_K_one_le 3
  unfold Γ0
  positivity

def P0 : I1P3Aux.Par where
  cut := cut0
  γ := Γ0 / 4
  ε := 1 / 4
  κ := 1 / 2
  τ0 := 1
  γ_nonneg := by have := Γ0_pos; positivity
  ε_pos := by norm_num
  ε_le := by norm_num
  κ_nonneg := by norm_num
  κ_le := by norm_num
  τ0_pos := one_pos
  τ0_le := le_rfl

theorem P0_Kpre : P0.Kpre = Kp0 := rfl

/-- The budget of the model: only grade `2` carries a pointed name. -/
theorem hbud0 (k q : ℕ) (hq : 1 ≤ q) (hk : k = 0 ∨ (1 / 2 : ℝ) * S0.a (k - 1) ≤ q) :
    (2 * 1 * q + 1) * (if q = 2 then (2 : ℝ) else 0) * (q * Γ0 ^ q * S0.K k) ≤ (1 / 3 : ℝ) ^ q := by
  by_cases h2 : q = 2
  · subst h2
    have hi : (if (2 : ℕ) = 2 then (2 : ℝ) else 0) = 2 := by simp
    rw [hi]
    have hk3 : k ≤ 3 := by
      rcases hk with h | h
      · omega
      · by_contra hk
        have h4 : 3 ≤ k - 1 := by omega
        have : (2 : ℝ) ^ 3 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) h4
        have ha : S0.a (k - 1) = 2 ^ (k - 1) := rfl
        rw [ha] at h
        norm_num at h this
        linarith
    have hK := S0_K_mono hk3
    have hK1 := S0_K_one_le 3
    have hKk := S0_K_one_le k
    have hΓ : Γ0 ^ 2 * S0.K k ≤ 1 / (180 ^ 2 * S0.K 3) := by
      unfold Γ0
      rw [div_pow, one_pow, mul_pow, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (S0.K k), sq (S0.K 3),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hK (by positivity)
    have h180 : 1 / (180 ^ 2 * S0.K 3) ≤ 1 / 180 ^ 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    push_cast
    linarith
  · have hi : (if q = 2 then (2 : ℝ) else 0) = 0 := by simp [h2]
    rw [hi, mul_zero, zero_mul]
    positivity

/-- **The constants of the model.** -/
def C0 : Consts where
  S := S0
  P := P0
  Γ := Γ0
  Ksh := 1
  Cχ := 0
  cR := 1
  Cres := 1
  Cd := 0
  Ra := 0
  Rb := 0
  ϑ := ϑ0
  Cϑ := Cϑ0
  μ := μ0
  μ_prob := inferInstance
  μ_int := TC.W1_integrable 0
  cq := 0
  glo _ := 1
  gsl _ := 0
  Kref _ := 1
  pmax _ := 1
  θm := θm0
  θs := θs0
  Cbox := 1
  inv q := if q = 2 then 2 else 0
  bt := 1 / 3
  β' := 1 / 2
  hPε := rfl
  hPτ := rfl
  hΓ := by
    show Γ0 = Γ0 / 4 / (1 / 4)
    ring
  hKpre := by rw [P0_Kpre]; exact le_max_left _ _
  hKpre1 := le_max_right _ _
  hKsh := one_pos
  hCχ := le_rfl
  hcR := le_rfl
  hCser := by
    show (1 : ℝ) = 1 * max 1 (22 * 0 / 1)
    norm_num
  hCd := le_rfl
  hRa := le_rfl
  hRb := le_rfl
  hcRdef := by norm_num
  hres := by norm_num
  hϑd := I1GateDer.cutoff_contDiff.differentiable one_ne_zero
  hϑb := Cϑ0_spec
  hϑz := ϑ0_deriv_zero
  hϑr := ϑ0_range
  hcq := le_rfl
  hglo _ := one_pos
  hgsl _ := le_rfl
  hKref _ := zero_le_one
  hθm _ := le_rfl
  hθs _ := le_rfl
  hΘm k := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (θs0_nonneg j)
  hΘs k := Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (θm0_nonneg j)
  hCbox := one_pos
  hinv q := by split_ifs <;> norm_num
  hbt := ⟨by norm_num, le_rfl⟩
  hbud := hbud0

end I1BModel
