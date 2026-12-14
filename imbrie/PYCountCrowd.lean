import imbrie.PXCountConst

/-! # PXCount · the crowding factor `c_2(θ) = Σ_r (r+1)^2 θ^r` (crowding amendment 3.3.1)

Facts used by the crowded shell inventory (`Pass.shellInv_le`) and by the bridge to `Params`:
summability for `0 ≤ θ < 1`, `c2 0 = 1`, `1 ≤ c2 θ`, `c2 θ ≤ 2` for `θ ≤ 1/8`, the `ℝ≥0∞` form
of the series, and `P_sh` of the crowded constants. -/

open scoped ENNReal

noncomputable section
namespace PX.Count

theorem c2_term_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (r : ℕ) : 0 ≤ ((r : ℝ) + 1) ^ 2 * θ ^ r := by
  positivity

theorem c2_summable {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable fun r : ℕ => ((r : ℝ) + 1) ^ 2 * θ ^ r := by
  have hn : ‖θ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1' := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0' := summable_geometric_of_lt_one h0 h1
  have := (h2.add (h1'.mul_left 2)).add h0'
  refine this.congr fun r => ?_
  ring

theorem c2_zero : c2 0 = 1 := by
  unfold c2
  rw [tsum_eq_single 0]
  · simp
  · intro r hr; simp [hr]

theorem one_le_c2 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : 1 ≤ c2 θ := by
  unfold c2
  have := (c2_summable h0 h1).le_tsum 0 (fun r _ => c2_term_nonneg h0 r)
  simpa using this

/-- `c_2(θ) ≤ 1/(1 - 4θ) ≤ 2` for `θ ≤ 1/8` (`(r+1)^2 ≤ 4^r`). -/
theorem c2_le_two {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 8) : c2 θ ≤ 2 := by
  have h4 : 4 * θ < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ 4 * θ) h4
  have hle : ∀ r : ℕ, ((r : ℝ) + 1) ^ 2 * θ ^ r ≤ (4 * θ) ^ r := by
    intro r
    have hr : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
      have : (r : ℝ) + 1 ≤ 2 ^ r := by
        have := Nat.lt_two_pow_self (n := r)
        exact_mod_cast this
      calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hr (pow_nonneg h0 r)
  unfold c2
  calc ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * θ ^ r ≤ ∑' r : ℕ, (4 * θ) ^ r :=
        (c2_summable h0 (by linarith)).tsum_le_tsum hle hg.summable
    _ = (1 - 4 * θ)⁻¹ := hg.tsum_eq
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- The series in `ℝ≥0∞`. -/
theorem c2_ennreal {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∑' r : ℕ, ((((r + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ^ r) = ENNReal.ofReal (c2 θ) := by
  unfold c2
  rw [ENNReal.ofReal_tsum_of_nonneg (fun r => c2_term_nonneg h0 r) (c2_summable h0 h1)]
  refine tsum_congr fun r => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h0]
  congr 1
  rw [← ENNReal.ofReal_natCast]; push_cast; rfl

theorem Psh_crowd (K : Consts) (c : ℝ) (q : ℕ) : Psh (K.crowd c) q = c * Psh K q := by
  unfold Psh Consts.crowd; ring

theorem Cinvt_crowd_le (K : Consts) (hK : K.Ok) {c c' : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c') :
    Cinvt (K.crowd c) ≤ Cinvt (K.crowd c') := by
  unfold Cinvt Kcnt Consts.crowd
  apply max_le_max le_rfl
  apply add_le_add le_rfl
  have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have : (1 : ℝ) ≤ (K.s : ℝ) := by exact_mod_cast hK.s_pos
  have : (1 : ℝ) ≤ (K.Ke : ℝ) := by exact_mod_cast hK.Ke_pos
  have : (1 : ℝ) ≤ (K.Cph : ℝ) := by exact_mod_cast hK.Cph_pos
  have := hK.Ksh_ge; have := hK.Cres_ge
  apply Real.log_le_log
  · positivity
  · have hpos : (0 : ℝ) ≤ 33 * (3 + K.Cres) * (5760 * Real.exp 1 ^ 2 * K.s * K.Ksh * K.Ke *
      (K.Cph : ℝ) ^ 3) := by positivity
    have e1 : 33 * (3 + K.Cres) * (5760 * Real.exp 1 ^ 2 * K.s * (c * K.Ksh) * K.Ke *
        (K.Cph : ℝ) ^ 3) = c * (33 * (3 + K.Cres) * (5760 * Real.exp 1 ^ 2 * K.s * K.Ksh * K.Ke *
        (K.Cph : ℝ) ^ 3)) := by ring
    have e2 : 33 * (3 + K.Cres) * (5760 * Real.exp 1 ^ 2 * K.s * (c' * K.Ksh) * K.Ke *
        (K.Cph : ℝ) ^ 3) = c' * (33 * (3 + K.Cres) * (5760 * Real.exp 1 ^ 2 * K.s * K.Ksh * K.Ke *
        (K.Cph : ℝ) ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hcc hpos

/-- **6.45 with a larger `C_res`** (for the crowded instance, where (C-lo) asks
`C_lo ≤ 16 C_res`): under `Y σ_5 ≤ 1/2`, any `C ≥ CresOf K θ` closes the residual condition with
`C_ref = 3 + c_+ + C σ_5` (the table condition then holds with equality). -/
theorem closing_of_ge (K : Consts) (hKsh : 0 ≤ K.Ksh) {θ : ℝ} (h0 : 0 ≤ θ)
    (hres : Yc K θ * sig5 θ ≤ 1 / 2) {C : ℝ} (hC : CresOf K θ ≤ C) :
    2 + Yc K θ * (3 + cplus K θ + (3 + cplus K θ + C * sig5 θ)) ≤ C := by
  have hXi : 0 ≤ Xi θ := tsum_nonneg fun j => by positivity
  have hY : 0 ≤ Yc K θ := by unfold Yc; positivity
  have hc : 0 ≤ cplus K θ := tsum_nonneg fun j => by positivity
  have hC0 : 0 ≤ CresOf K θ := by unfold CresOf; positivity
  have key := mul_le_mul_of_nonneg_right hres (hC0.trans hC)
  unfold CresOf at hC
  nlinarith

end PX.Count
