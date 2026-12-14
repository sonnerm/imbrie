import imbrie.PXStrong
import imbrie.PYCountCrowd

/-! # PX · bridge C1: the `Params` constants against the `PXCount` constants -/

noncomputable section
open Finset

namespace PX

/-- `Valid` gives the schedule (Sch) of `PXCount` (`a_0 = 1`, `a_k < a_{k+1} ≤ a_k + a′_k`,
`a′_k ≤ a_k`). -/
theorem Params.Valid.schedule {P : Params} (hv : P.Valid) (ha0 : P.a 0 = 1) :
    Count.Schedule P.a P.ashell :=
  ⟨ha0, fun k => hv.a_mono (Nat.lt_succ_self k), hv.a_step, Params.ashell_le_a hv⟩

namespace Params
variable (P : Params)

theorem Ξ_eq_Xi (θ : ℝ) : Params.Ξ θ = Count.Xi θ := by
  unfold Params.Ξ Count.Xi; rfl

theorem σ5_eq_sig5 (θ : ℝ) : Params.σ5 θ = Count.sig5 θ := by
  unfold Params.σ5 Count.sig5; simp_rw [add_comm (2 : ℝ)]

theorem cplus_eq (K : Count.Consts) (h : P.Compat K) (θ : ℝ) :
    P.cplus θ = Count.cplus K θ := by
  have := h.2.1
  unfold Params.cplus Count.cplus; rw [this]

theorem Y_eq (K : Count.Consts) (h : P.Compat K) (θ : ℝ) :
    P.Y θ = Count.Yc K θ := by
  obtain ⟨_, hC, hKs, _, hKe, _⟩ := h
  unfold Params.Y Count.Yc; rw [← hC, ← hKs, ← hKe, Ξ_eq_Xi]

/-- `Dprev k = D_{k-1}` as the exponential of the partial sum (needs only `Cinvt` as exponent). -/
theorem Dprev_eq_exp (k : ℕ) :
    P.Dprev k =
      Real.exp (P.Cinvt * ∑ j ∈ range k, Real.log (Real.exp 1 * P.ashell j) / P.ashell j) := by
  induction k with
  | zero => simp [Params.Dprev]
  | succ k ih =>
    rw [Params.Dprev, ih, sum_range_succ, mul_add, Real.exp_add, mul_div_assoc]

theorem Dpre_le_Dprev (K : Count.Consts) (hv : P.Valid) (h : Count.Cinvt K ≤ P.Cinvt) (k : ℕ) :
    Count.Dpre K P.ashell k ≤ P.Dprev k := by
  rw [Dprev_eq_exp, Count.Dpre]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right h
  apply sum_nonneg
  intro j _
  have h1 : (1 : ℝ) ≤ P.ashell j := by exact_mod_cast hv.one_le_ashell j
  have : 0 ≤ Real.log (Real.exp 1 * P.ashell j) := Real.log_nonneg (by
    have := Real.add_one_le_exp (1 : ℝ); nlinarith)
  positivity

theorem Λ_eq_Lam : P.Λ = Count.Lam P.ashell := rfl

theorem Dprev_le_exp (hv : P.Valid)
    (hs : Summable fun k => Real.log (Real.exp 1 * P.ashell k) / P.ashell k)
    (hC : 0 ≤ P.Cinvt) (k : ℕ) : P.Dprev k ≤ Real.exp (P.Cinvt * P.Λ) := by
  rw [Dprev_eq_exp]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC
  apply hs.sum_le_tsum
  intro j _
  have h1 : (1 : ℝ) ≤ P.ashell j := by exact_mod_cast hv.one_le_ashell j
  have : 0 ≤ Real.log (Real.exp 1 * P.ashell j) := Real.log_nonneg (by
    have := Real.add_one_le_exp (1 : ℝ); nlinarith)
  positivity

/-! ### Crowding amendment: reduction to the spec at `k_c = ⊤` -/

/-- **Reduction (`k_c = ⊤`)**: `Λᶜ = Λ`. -/
theorem Λ_of_top (h : P.kc = ⊤) : P.Λ = ∑' k, Real.log (Real.exp 1 * P.a k) / P.a k := by
  unfold Params.Λ; simp only [ashell_of_top P h]

theorem cfac_of_top (h : P.kc = ⊤) : P.cfac = 1 := by unfold cfac; simp [h]

theorem cfac_of_ne_top (h : P.kc ≠ ⊤) : P.cfac = 2 := by unfold cfac; simp [h]

theorem one_le_cfac : 1 ≤ P.cfac := by unfold cfac; split_ifs <;> norm_num

/-- **Reduction (`k_c = ⊤`)**: `Compat` is the spec's. -/
theorem compat_of_top (h : P.kc = ⊤) (K : Count.Consts) :
    P.Compat K ↔ K.s = P.s ∧ (K.Cph : ℝ) = P.Cph ∧ K.Ksh = P.Ksh ∧ K.Cres = P.Cres ∧
      (K.Ke : ℝ) = P.Ke ∧ Count.Cinvt K ≤ P.Cinvt := by
  unfold Compat; rw [cfac_of_top P h, Count.Consts.crowd_one]

/-- **Reduction (`k_c = ⊤`)**: `Small` is the spec's (the crowding clauses are void). -/
theorem small_of_top (h : P.kc = ⊤) (θ0 : ℝ) :
    P.Small θ0 ↔ 0 < θ0 ∧ θ0 ≤ 1 / 100 ∧ 2 + P.Y θ0 * (3 + P.cplus θ0 + P.Cref) ≤ P.Cres ∧
      3 + P.cplus θ0 + P.Cres * σ5 θ0 ≤ P.Cref ∧
      Summable (fun k => Real.log (Real.exp 1 * P.a k) / P.a k) ∧ P.qstar ≤ θ0 := by
  have e : (fun k => Real.log (Real.exp 1 * P.ashell k) / P.ashell k) =
      fun k => Real.log (Real.exp 1 * P.a k) / P.a k := by
    funext k; rw [ashell_of_top P h]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, -, -⟩; exact ⟨h1, h2, h3, h4, e ▸ h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, e ▸ h5, h6, fun h' => absurd h h', fun h' => absurd h h'⟩

end Params

namespace Params
variable {P : Params}

theorem θc_nonneg {θ0 : ℝ} (hS : P.Small θ0) : 0 ≤ P.θc θ0 := by
  unfold θc; split_ifs
  · exact le_rfl
  · exact hS.θ_pos.le

theorem θc_lt_one {θ0 : ℝ} (hS : P.Small θ0) : P.θc θ0 < 1 := by
  unfold θc; split_ifs
  · norm_num
  · linarith [hS.θ_le]

theorem one_le_c2_θc {θ0 : ℝ} (hS : P.Small θ0) : 1 ≤ Count.c2 (P.θc θ0) :=
  Count.one_le_c2 (θc_nonneg hS) (θc_lt_one hS)

/-- `c_2(θ_c) ≤ cfac`: `c_2(0) = 1`, `c_2(θ_0) ≤ 2` for `θ_0 ≤ 1/100`. -/
theorem c2_θc_le_cfac {θ0 : ℝ} (hS : P.Small θ0) : Count.c2 (P.θc θ0) ≤ P.cfac := by
  unfold θc cfac; split_ifs
  · rw [Count.c2_zero]
  · exact Count.c2_le_two hS.θ_pos.le (by linarith [hS.θ_le])

/-- The inventory exponent with the crowded shell factor of the run is at most `C_invt`. -/
theorem Compat.cinvt_crowd {K : Count.Consts} {θ0 : ℝ} (hK0 : K.Ok) (hS : P.Small θ0)
    (hK : P.Compat K) : Count.Cinvt (K.crowd (Count.c2 (P.θc θ0))) ≤ P.Cinvt :=
  (Count.Cinvt_crowd_le K hK0 (one_le_c2_θc hS) (c2_θc_le_cfac hS)).trans hK.2.2.2.2.2

/-- (C-aux) at every clock: `D_{k-1} δ_aux ≤ θ_0` when crowding is on. -/
theorem Dprev_mul_δaux_le {θ0 : ℝ} (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hkc : P.kc ≠ ⊤) (k : ℕ) : P.Dprev k * P.δaux ≤ θ0 :=
  (mul_le_mul_of_nonneg_right (Dprev_le_exp P hP hS.Λ_summable hC k) hP.δaux_pos.le).trans
    (hS.aux hkc)

end Params

end PX
