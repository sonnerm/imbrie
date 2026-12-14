import imbrie.PXCountDefs

/-! # PXCount · closing the constants of 6.41–6.45, the schedule, the dyadic instance -/

open Real

noncomputable section
namespace PX.Count

/-- `σ_5 = Σ_{n≥1} (1+n)^5 θ^n` (6.44), indexed from `n = 0` as `Σ_n (n+2)^5 θ^{n+1}`. -/
def sig5 (θ : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ 5 * θ ^ (n + 1)

/-- `Ξ = Σ_{j_1,j_2 ≥ 0} (1+j_1+j_2)^5 θ^{j_1+j_2}` (6.41). -/
def Xi (θ : ℝ) : ℝ := ∑' j : ℕ × ℕ, (1 + (j.1 : ℝ) + j.2) ^ 5 * θ ^ (j.1 + j.2)

/-- `c_+ = Σ_{j≥1} (1 + 2 C_ph j) θ^j` (6.33), indexed from `0`. -/
def cplus (K : Consts) (θ : ℝ) : ℝ := ∑' j : ℕ, (1 + 2 * (K.Cph : ℝ) * ((j : ℝ) + 1)) * θ ^ (j + 1)

/-- `Y = 2 K_sh K_e C_ph^3 Ξ` (6.42). -/
def Yc (K : Consts) (θ : ℝ) : ℝ := 2 * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3 * Xi θ

/-- An explicit sufficient smallness for (C-res). -/
def theta0 (K : Consts) : ℝ := 1 / (1024 * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3)

theorem sig5_term_le {θ : ℝ} (h0 : 0 ≤ θ) (n : ℕ) :
    ((n : ℝ) + 2) ^ 5 * θ ^ (n + 1) ≤ (32 * θ) ^ (n + 1) := by
  have h : ((n : ℝ) + 2) ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    exact_mod_cast this
  have h2 : ((n : ℝ) + 2) ^ 5 ≤ 32 ^ (n + 1) := by
    calc ((n : ℝ) + 2) ^ 5 ≤ ((2 : ℝ) ^ (n + 1)) ^ 5 := by gcongr
      _ = 32 ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow]
  gcongr

theorem sig5_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 64) : sig5 θ ≤ 64 * θ := by
  have hr : 32 * θ < 1 := by linarith
  have hg : Summable fun n : ℕ => (32 * θ) ^ (n + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (by positivity) hr).mul_right (32 * θ)
  have hs : Summable fun n : ℕ => ((n : ℝ) + 2) ^ 5 * θ ^ (n + 1) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (sig5_term_le h0) hg
  have h3 : ∑' n : ℕ, (32 * θ) ^ (n + 1) = 32 * θ * (1 - 32 * θ)⁻¹ := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr]; ring
  unfold sig5
  calc _ ≤ ∑' n : ℕ, (32 * θ) ^ (n + 1) := hs.tsum_le_tsum (sig5_term_le h0) hg
    _ = 32 * θ * (1 - 32 * θ)⁻¹ := h3
    _ ≤ 64 * θ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      nlinarith

theorem Xi_term_le {θ : ℝ} (h0 : 0 ≤ θ) (j : ℕ × ℕ) :
    (1 + (j.1 : ℝ) + j.2) ^ 5 * θ ^ (j.1 + j.2) ≤ (32 * θ) ^ j.1 * (32 * θ) ^ j.2 := by
  have h : (1 + (j.1 : ℝ) + j.2) ≤ 2 ^ (j.1 + j.2) := by
    have h0' : 1 + (j.1 + j.2) ≤ 2 ^ (j.1 + j.2) := by
      have := Nat.lt_two_pow_self (n := j.1 + j.2)
      omega
    have h' : ((1 + (j.1 + j.2) : ℕ) : ℝ) ≤ ((2 ^ (j.1 + j.2) : ℕ) : ℝ) := by exact_mod_cast h0'
    push_cast at h'
    linarith
  have h2 : (1 + (j.1 : ℝ) + j.2) ^ 5 ≤ 32 ^ (j.1 + j.2) := by
    calc (1 + (j.1 : ℝ) + j.2) ^ 5 ≤ ((2 : ℝ) ^ (j.1 + j.2)) ^ 5 := by gcongr
      _ = 32 ^ (j.1 + j.2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← pow_add, mul_pow]
  gcongr

theorem Xi_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 64) : Xi θ ≤ 4 := by
  have hr : 32 * θ < 1 := by linarith
  have hg : Summable fun n : ℕ => (32 * θ) ^ n := summable_geometric_of_lt_one (by positivity) hr
  have hg2 : Summable fun j : ℕ × ℕ => (32 * θ) ^ j.1 * (32 * θ) ^ j.2 :=
    Summable.mul_of_nonneg hg hg (fun n => by positivity) (fun n => by positivity)
  have hs : Summable fun j : ℕ × ℕ => (1 + (j.1 : ℝ) + j.2) ^ 5 * θ ^ (j.1 + j.2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (Xi_term_le h0) hg2
  have h3 : ∑' j : ℕ × ℕ, (32 * θ) ^ j.1 * (32 * θ) ^ j.2 = ((1 - 32 * θ)⁻¹) * (1 - 32 * θ)⁻¹ := by
    rw [← tsum_mul_tsum_of_summable_norm (f := fun n : ℕ => (32 * θ) ^ n)
      (g := fun n : ℕ => (32 * θ) ^ n)]
    · rw [tsum_geometric_of_lt_one (by positivity) hr]
    · simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 32 * θ)] using hg
    · simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 32 * θ)] using hg
  unfold Xi
  calc _ ≤ ∑' j : ℕ × ℕ, (32 * θ) ^ j.1 * (32 * θ) ^ j.2 := hs.tsum_le_tsum (Xi_term_le h0) hg2
    _ = _ := h3
    _ ≤ 4 := by
      have hp : 0 < 1 - 32 * θ := by linarith
      have : (1 - 32 * θ)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hp (by norm_num)]; linarith
      have h0' : 0 ≤ (1 - 32 * θ)⁻¹ := by positivity
      nlinarith

/-- **(C-res) from an explicit `θ_0`**: `θ ≤ 1/(1024 K_sh K_e C_ph^3)` gives `Y σ_5 ≤ 1/2`. -/
theorem cres_of_le_theta0 (K : Consts) (hK : K.Ok) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ theta0 K) :
    Yc K θ * sig5 θ ≤ 1 / 2 := by
  obtain ⟨_, hC, hE, hKs, _⟩ := hK
  have hC' : (1 : ℝ) ≤ K.Cph := by exact_mod_cast hC
  have hE' : (1 : ℝ) ≤ K.Ke := by exact_mod_cast hE
  have hP : 1 ≤ K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (K.Cph : ℝ) ^ 3 := one_le_pow₀ hC'
    have h1 : (1 : ℝ) ≤ K.Ksh * K.Ke := one_le_mul_of_one_le_of_one_le hKs hE'
    exact one_le_mul_of_one_le_of_one_le h1 this
  have hPpos : 0 < K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3 := by linarith
  have hth : θ ≤ 1 / (1024 * (K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3)) := by
    have : theta0 K = 1 / (1024 * (K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3)) := by
      unfold theta0; congr 1; ring
    rwa [← this]
  have hth64 : θ ≤ 1 / 64 := by
    refine hth.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hX := Xi_le h0 hth64
  have hS := sig5_le h0 hth64
  have hX0 : 0 ≤ Xi θ := tsum_nonneg fun j => by positivity
  have hS0 : 0 ≤ sig5 θ := tsum_nonneg fun j => by positivity
  have hθP : θ * (1024 * (K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hth; exact hth
  unfold Yc
  have e : 2 * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3 * Xi θ = 2 * (K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3) * Xi θ := by ring
  rw [e]
  set P := K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3
  calc 2 * P * Xi θ * sig5 θ ≤ 2 * P * 4 * (64 * θ) := by
        have : 0 ≤ 2 * P := by positivity
        gcongr
    _ = 512 * (θ * P) := by ring
    _ ≤ 1 / 2 := by nlinarith

/-- The dyadic schedule `a_k = 2^k` has `Λ` finite. -/
theorem dyadic_eq (k : ℕ) : log (exp 1 * ((2 ^ k : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) =
    (1 / 2) ^ k + log 2 * ((k : ℝ) * (1 / 2) ^ k) := by
  push_cast
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
  field_simp
  rw [← mul_pow]; norm_num

theorem dyadic_summable : Summable fun k : ℕ => log (exp 1 * ((2 ^ k : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
  simp_rw [dyadic_eq]
  have h1 : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)).congr fun k => by simp
  exact h1.add (h2.mul_left _)

/-- and `Λ = 2 + 2 log 2`. -/
theorem dyadic_Lam : Lam (fun k => 2 ^ k) = 2 + 2 * log 2 := by
  unfold Lam
  simp_rw [dyadic_eq]
  have h1 : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun k : ℕ => (k : ℝ) * ((1 : ℝ) / 2) ^ k :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)).congr fun k => by simp
  rw [Summable.tsum_add h1 (h2.mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]
  norm_num
  ring

/-- `C_res := 4 + 2Y(6 + 2c_+)` (6.45). -/
def CresOf (K : Consts) (θ : ℝ) : ℝ := 4 + 2 * Yc K θ * (6 + 2 * cplus K θ)

/-- `C_ref := 3 + c_+ + C_res σ_5` (6.45). -/
def CrefOf (K : Consts) (θ : ℝ) : ℝ := 3 + cplus K θ + CresOf K θ * sig5 θ

/-- **6.45, closing the constants**: under (C-res) `Y σ_5 ≤ 1/2`, the choices `C_res`, `C_ref`
satisfy the residual condition of 6.42 and the table condition of 6.44. -/
theorem closing (K : Consts) (hKsh : 0 ≤ K.Ksh) {θ : ℝ} (h0 : 0 ≤ θ)
    (hres : Yc K θ * sig5 θ ≤ 1 / 2) :
    2 + Yc K θ * (3 + cplus K θ + CrefOf K θ) ≤ CresOf K θ ∧
      3 + cplus K θ + CresOf K θ * sig5 θ ≤ CrefOf K θ := by
  have hXi : 0 ≤ Xi θ := tsum_nonneg fun j => by positivity
  have hY : 0 ≤ Yc K θ := by unfold Yc; positivity
  have hc : 0 ≤ cplus K θ := tsum_nonneg fun j => by positivity
  have hC : 0 ≤ CresOf K θ := by unfold CresOf; positivity
  refine ⟨?_, le_rfl⟩
  have key := mul_le_mul_of_nonneg_right hres hC
  unfold CrefOf
  unfold CresOf at key ⊢
  nlinarith

/-- **6.45 with the explicit `θ_0`**: for `0 ≤ θ ≤ 1/(1024 K_sh K_e C_ph^3)` both conditions
hold with `C_res = CresOf K θ`, `C_ref = CrefOf K θ`. -/
theorem closing_of_le_theta0 (K : Consts) (hK : K.Ok) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ theta0 K) :
    2 + Yc K θ * (3 + cplus K θ + CrefOf K θ) ≤ CresOf K θ ∧
      3 + cplus K θ + CresOf K θ * sig5 θ ≤ CrefOf K θ :=
  closing K (le_trans zero_le_one hK.Ksh_ge) h0 (cres_of_le_theta0 K hK h0 h1)

end PX.Count
