import imbrie.PXBridge
import imbrie.PXCountConst
import imbrie.PXCountWord

noncomputable section
namespace PX.RunInst
open ImbrieModel

def θ0 : ℝ := 1 / 10 ^ 12
def Kb : Count.Consts := ⟨3, 3, 27, 1, 0⟩
def K0 : Count.Consts := ⟨3, 3, 27, 1, Count.CresOf Kb θ0⟩
def ε0 : ℝ := θ0 * Real.exp (-(Count.Cinvt K0 * Count.Lam (fun k => 2 ^ k)))

def P0 (χ : Birth.Stage.Cutoff) : Params where
  s := 3
  a := fun k => 2 ^ k
  Cph := 3
  χ := χ
  Ksh := 1
  Cres := Count.CresOf K0 θ0
  Cref := Count.CrefOf K0 θ0
  Cinvt := Count.Cinvt K0
  κ := 1
  B := 2
  ε := ε0

theorem θ0_pos : 0 < θ0 := by unfold θ0; positivity
theorem θ0_lt : θ0 < 1 := by unfold θ0; norm_num

theorem K0_ok : K0.Ok := by
  refine ⟨by simp [K0], by simp [K0], by simp [K0], by simp [K0], ?_⟩
  show (1 : ℝ) ≤ Count.CresOf Kb θ0
  have hX : 0 ≤ Count.Xi θ0 := tsum_nonneg fun j => by have := θ0_pos; positivity
  have hY : 0 ≤ Count.Yc Kb θ0 := by
    unfold Count.Yc; have := hX; simp only [Kb]; norm_num; positivity
  have hc : 0 ≤ Count.cplus Kb θ0 := tsum_nonneg fun j => by
    have := θ0_pos; simp only [Kb]; positivity
  unfold Count.CresOf; nlinarith

theorem Cres_ge : 2 ≤ Count.CresOf K0 θ0 := by
  have hX : 0 ≤ Count.Xi θ0 := tsum_nonneg fun j => by have := θ0_pos; positivity
  have hY : 0 ≤ Count.Yc K0 θ0 := by
    unfold Count.Yc; simp only [K0]; norm_num; positivity
  have hc : 0 ≤ Count.cplus K0 θ0 := tsum_nonneg fun j => by
    have := θ0_pos; simp only [K0]; positivity
  unfold Count.CresOf; nlinarith

theorem Cref_ge : 0 ≤ Count.CrefOf K0 θ0 := by
  have hY : 0 ≤ Count.cplus K0 θ0 := tsum_nonneg fun j => by
    have := θ0_pos; simp only [K0]; positivity
  have hs : 0 ≤ Count.sig5 θ0 := tsum_nonneg fun j => by have := θ0_pos; positivity
  have := Cres_ge
  unfold Count.CrefOf; nlinarith

theorem Cinvt_ge : 15 ≤ Count.Cinvt K0 := le_max_left _ _

theorem Lam_nonneg : 0 ≤ Count.Lam (fun k => 2 ^ k) := by
  rw [Count.dyadic_Lam]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem ε0_pos : 0 < ε0 := by unfold ε0; have := θ0_pos; positivity

theorem ε0_lt : ε0 < 1 := by
  unfold ε0
  have h1 : Real.exp (-(Count.Cinvt K0 * Count.Lam (fun k => 2 ^ k))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Cinvt_ge; have := Lam_nonneg
    have : 0 ≤ Count.Cinvt K0 * Count.Lam (fun k => 2 ^ k) := by positivity
    linarith
  have := θ0_pos; have := θ0_lt
  calc θ0 * _ ≤ θ0 * 1 := by gcongr
    _ < 1 := by linarith

theorem valid (χ : Birth.Stage.Cutoff) : (P0 χ).Valid where
  three_le_s := le_refl _
  one_le_a0 := le_rfl
  a_mono := fun m n h => Nat.pow_lt_pow_right (by norm_num) h
  a_step := fun k => by
    rw [Params.ashell_of_top _ rfl]; show 2 ^ (k + 1) ≤ 2 ^ k + 2 ^ k; rw [pow_succ]; omega
  β_pos := by show (0 : ℝ) < 1 / 2; norm_num
  β_lt_one := by show (1 / 2 : ℝ) < 1; norm_num
  δaux_pos := by show (0 : ℝ) < 1; norm_num
  δaux_le_one := by show (1 : ℝ) ≤ 1; exact le_rfl
  Cph := by show (3 : ℝ) ≤ 3; exact le_rfl
  Ksh := by show (1 : ℝ) ≤ 1; exact le_rfl
  Cres := Cres_ge
  Cref := Cref_ge
  κ_pos := one_pos
  one_lt_B := by show (1 : ℝ) < 2; norm_num
  ε_pos := ε0_pos
  ε_lt_one := ε0_lt

theorem compat (χ : Birth.Stage.Cutoff) : (P0 χ).Compat K0 := by
  rw [Params.compat_of_top _ rfl]
  refine ⟨rfl, by show ((3 : ℕ) : ℝ) = 3; norm_num, rfl, rfl, ?_, le_rfl⟩
  show ((27 : ℕ) : ℝ) = 3 * ((3 : ℕ) : ℝ) ^ 2
  norm_num

theorem qstar_eq (χ : Birth.Stage.Cutoff) : (P0 χ).qstar = θ0 := by
  have hΓ : (P0 χ).Γ = ε0 := by
    show ε0 ^ ((2 : ℝ) - 1) = ε0
    norm_num
  have hΛ : (P0 χ).Λ = Count.Lam (fun k => 2 ^ k) := by
    rw [Params.Λ_of_top _ rfl]; rfl
  unfold Params.qstar
  rw [hΓ, hΛ]
  show Real.exp (Count.Cinvt K0 * Count.Lam (fun k => 2 ^ k)) * ε0 = θ0
  unfold ε0
  rw [mul_left_comm, ← Real.exp_add]; simp

theorem small (χ : Birth.Stage.Cutoff) : (P0 χ).Small θ0 := by
  have hc := compat χ
  have hcl := Count.closing_of_le_theta0 K0 K0_ok (θ := θ0) θ0_pos.le (by
    unfold Count.theta0 K0 θ0; norm_num)
  rw [Params.small_of_top _ rfl]
  refine ⟨θ0_pos, by unfold θ0; norm_num, ?_, ?_, ?_, by rw [qstar_eq]⟩
  · rw [Params.Y_eq _ K0 hc, Params.cplus_eq _ K0 hc]; exact hcl.1
  · rw [Params.cplus_eq _ K0 hc, Params.σ5_eq_sig5]; exact hcl.2
  · exact Count.dyadic_summable

/-! ### The series -/

def μ : ℝ := 1 / 300000
def ν : ℝ := 1 / 1000

theorem term_le (k p : ℕ) :
    (if 2 ^ k ≤ p then 2 * (3 : ℝ) * p * Real.exp (1 * 3 * p) * Count.Psh K0 p * θ0 ^ p else 0)
      ≤ 5832 * μ ^ (k + 1) * ν ^ p := by
  have hμ : 0 ≤ μ := by unfold μ; norm_num
  have hν : 0 ≤ ν := by unfold ν; norm_num
  split_ifs with h
  swap
  · positivity
  have hkp : k + 1 ≤ p := lt_of_lt_of_le Nat.lt_two_pow_self h
  have hpx : (p : ℝ) + 1 ≤ 2 ^ p := by
    have := Nat.lt_two_pow_self (n := p)
    exact_mod_cast this
  have hP : Count.Psh K0 p ≤ 972 * ((p : ℝ) + 1) ^ 6 := by
    unfold Count.Psh K0
    simp only
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have : (2 * (3 : ℝ) * p + 1) ^ 2 ≤ 36 * ((p : ℝ) + 1) ^ 2 := by
      nlinarith
    calc (1 : ℝ) * ((27 : ℕ) : ℝ) * ((p : ℝ) + 1) ^ 4 * (2 * ((3 : ℕ) : ℝ) * p + 1) ^ 2
        ≤ 1 * 27 * ((p : ℝ) + 1) ^ 4 * (36 * ((p : ℝ) + 1) ^ 2) := by
          push_cast; gcongr
      _ = 972 * ((p : ℝ) + 1) ^ 6 := by ring
  have he : Real.exp (1 * 3 * p) ≤ 21 ^ p := by
    have : Real.exp (1 * 3 * p) = (Real.exp 3) ^ p := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    have h3 : Real.exp 3 ≤ 21 := by
      have := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    gcongr
  have hθ : θ0 ^ p = (1 / 10 ^ 12) ^ p := rfl
  have hpp : (p : ℝ) ≤ (p : ℝ) + 1 := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hPn := Count.Psh_nonneg K0 K0_ok p
  have hθp : 0 ≤ θ0 ^ p := pow_nonneg θ0_pos.le _
  calc 2 * (3 : ℝ) * p * Real.exp (1 * 3 * p) * Count.Psh K0 p * θ0 ^ p
      ≤ 2 * 3 * ((p : ℝ) + 1) * 21 ^ p * (972 * ((p : ℝ) + 1) ^ 6) * θ0 ^ p := by
        gcongr
    _ = 5832 * (((p : ℝ) + 1) ^ 7 * 21 ^ p * θ0 ^ p) := by ring
    _ ≤ 5832 * ((2 ^ p) ^ 7 * 21 ^ p * θ0 ^ p) := by gcongr
    _ = 5832 * ((2688 / 10 ^ 12 : ℝ)) ^ p := by
        rw [hθ, ← pow_mul, mul_comm p 7, pow_mul, ← mul_pow, ← mul_pow]
        norm_num
    _ ≤ 5832 * (μ * ν) ^ p := by
        gcongr
        unfold μ ν; norm_num
    _ = 5832 * (μ ^ p * ν ^ p) := by rw [mul_pow]
    _ ≤ 5832 * (μ ^ (k + 1) * ν ^ p) := by
        have := pow_le_pow_of_le_one hμ (by unfold μ; norm_num : μ ≤ 1) hkp
        have := pow_nonneg hν p
        gcongr
    _ = _ := by ring

theorem term_nonneg (k p : ℕ) :
    0 ≤ (if 2 ^ k ≤ p then 2 * (3 : ℝ) * p * Real.exp (1 * 3 * p) * Count.Psh K0 p * θ0 ^ p
      else 0) := by
  split_ifs
  · have := Count.Psh_nonneg K0 K0_ok p
    have := θ0_pos
    positivity
  · exact le_rfl

theorem inner_summable (k : ℕ) : Summable fun p : ℕ =>
    (if 2 ^ k ≤ p then 2 * (3 : ℝ) * p * Real.exp (1 * 3 * p) * Count.Psh K0 p * θ0 ^ p else 0) := by
  have hν : Summable fun p : ℕ => 5832 * μ ^ (k + 1) * ν ^ p :=
    (summable_geometric_of_lt_one (by unfold ν; norm_num) (by unfold ν; norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (term_nonneg k) (term_le k) hν

theorem inner_le (k : ℕ) : (∑' p : ℕ,
    (if 2 ^ k ≤ p then 2 * (3 : ℝ) * p * Real.exp (1 * 3 * p) * Count.Psh K0 p * θ0 ^ p else 0))
      ≤ 5832 * μ ^ (k + 1) * (1 - ν)⁻¹ := by
  have hν : Summable fun p : ℕ => 5832 * μ ^ (k + 1) * ν ^ p :=
    (summable_geometric_of_lt_one (by unfold ν; norm_num) (by unfold ν; norm_num)).mul_left _
  calc _ ≤ ∑' p : ℕ, 5832 * μ ^ (k + 1) * ν ^ p := (inner_summable k).tsum_le_tsum (term_le k) hν
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by unfold ν; norm_num) (by unfold ν; norm_num)]

theorem outer_summable : Summable fun k : ℕ => 5832 * μ ^ (k + 1) * (1 - ν)⁻¹ := by
  have : Summable fun k : ℕ => μ ^ k :=
    summable_geometric_of_lt_one (by unfold μ; norm_num) (by unfold μ; norm_num)
  have := (this.mul_left (5832 * μ * (1 - ν)⁻¹))
  refine this.congr fun k => ?_
  ring

theorem hs1 (χ : Birth.Stage.Cutoff) : ∀ k, Summable fun p : ℕ => if (P0 χ).ashell k ≤ p then
    2 * (P0 χ).Cph * p * Real.exp (1 * (P0 χ).Cph * p) * Count.Psh (K0.crowd (P0 χ).cfac) p * (P0 χ).qstar ^ p else 0 := by
  intro k
  simp only [Params.ashell_of_top _ (rfl : (P0 χ).kc = ⊤), Params.cfac_of_top _ (rfl : (P0 χ).kc = ⊤),
    Count.Consts.crowd_one]
  rw [qstar_eq]
  exact inner_summable k

theorem hs2 (χ : Birth.Stage.Cutoff) : Summable fun k => ∑' p : ℕ, if (P0 χ).ashell k ≤ p then
    2 * (P0 χ).Cph * p * Real.exp (1 * (P0 χ).Cph * p) * Count.Psh (K0.crowd (P0 χ).cfac) p * (P0 χ).qstar ^ p else 0 := by
  simp only [Params.ashell_of_top _ (rfl : (P0 χ).kc = ⊤), Params.cfac_of_top _ (rfl : (P0 χ).kc = ⊤),
    Count.Consts.crowd_one]
  rw [qstar_eq]
  exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun p => term_nonneg k p) inner_le
    outer_summable

theorem hβ (χ : Birth.Stage.Cutoff) : (∑' k, ∑' p : ℕ, if (P0 χ).ashell k ≤ p then
    2 * (P0 χ).Cph * p * Real.exp (1 * (P0 χ).Cph * p) * Count.Psh (K0.crowd (P0 χ).cfac) p * (P0 χ).qstar ^ p else 0) ≤ 1 / 4 := by
  have h2 := hs2 χ
  simp only [Params.ashell_of_top _ (rfl : (P0 χ).kc = ⊤), Params.cfac_of_top _ (rfl : (P0 χ).kc = ⊤),
      Count.Consts.crowd_one] at h2 ⊢
  rw [qstar_eq] at h2 ⊢
  calc _ ≤ ∑' k : ℕ, 5832 * μ ^ (k + 1) * (1 - ν)⁻¹ := h2.tsum_le_tsum inner_le outer_summable
    _ = 5832 * μ * (1 - ν)⁻¹ * (1 - μ)⁻¹ := by
      have : ∀ k : ℕ, 5832 * μ ^ (k + 1) * (1 - ν)⁻¹ = (5832 * μ * (1 - ν)⁻¹) * μ ^ k := by
        intro k; ring
      simp_rw [this]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by unfold μ; norm_num) (by unfold μ; norm_num)]
    _ ≤ 1 / 4 := by unfold μ ν; norm_num

end PX.RunInst
