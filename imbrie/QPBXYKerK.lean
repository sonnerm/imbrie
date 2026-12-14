import imbrie.QPBXW3
import imbrie.QPDerFd
import imbrie.QPBXDivDiff
import imbrie.QPBXWO

/-! # QPBXYKerK · package Y5 (KER-K): an explicit constant `K` for `QPBXW3.dd_const` at the
witness cutoff, `log K ≤ 10^5`. -/

set_option autoImplicit false
noncomputable section
open ImbrieModel
open Birth.Stage (Cutoff)

namespace QPBXYKerK

open QPDerFd

/-- `y^n · A B /(A+B)^2 ≤ 4^n (n+1)!` with `y = x⁻¹`. -/
lemma key_bound_n (n : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (x⁻¹) ^ n * (expNegInvGlue x * expNegInvGlue (1 - x) /
      (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by
  have h1x : 0 < 1 - x := by linarith
  rw [glue_pos h0, glue_pos h1x]
  set A := Real.exp (-x⁻¹) with hA
  set B := Real.exp (-(1 - x)⁻¹) with hB
  have hApos : 0 < A := Real.exp_pos _
  have hBpos : 0 < B := Real.exp_pos _
  have hr1 : A * B / (A + B) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [sq_nonneg (A - B), show (A - B) ^ 2 = (A + B) ^ 2 - 4 * (A * B) by ring]
  have hr2 : A * B / (A + B) ^ 2 ≤ A / B := by
    rw [div_le_div_iff₀ (by positivity) hBpos]
    have hB2 : B ^ 2 ≤ (A + B) ^ 2 := by gcongr; linarith
    calc A * B * B = A * B ^ 2 := by ring
      _ ≤ A * (A + B) ^ 2 := by gcongr
  have hr0 : 0 ≤ A * B / (A + B) ^ 2 := by positivity
  have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hx0 : 0 ≤ x⁻¹ := by positivity
  rcases le_or_gt (1 / 2) x with hx | hx
  · have hy2 : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h0 (by norm_num)]; linarith
    calc (x⁻¹) ^ n * (A * B / (A + B) ^ 2) ≤ 2 ^ n * 1 := by
          gcongr
          linarith
      _ ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by
          rw [mul_one]
          calc (2:ℝ) ^ n ≤ 4 ^ n := by gcongr; norm_num
            _ = 4 ^ n * 1 := by ring
            _ ≤ _ := by gcongr
  · have hy : 2 < x⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) h0]; linarith
    set y := x⁻¹ with hy'
    have hAB : A / B ≤ Real.exp (2 - y) := by
      rw [hA, hB, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have : (1 - x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1x (by norm_num)]; linarith
      linarith
    rcases le_or_gt y 4 with h4 | h4
    · calc y ^ n * (A * B / (A + B) ^ 2) ≤ 4 ^ n * 1 := by
            have : 0 ≤ y := by linarith
            gcongr
            linarith
        _ ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by
            gcongr
    · have hz : (2:ℝ) ≤ y - 2 := by linarith
      have hq := Real.pow_div_factorial_le_exp (y - 2) (by linarith) (n + 1)
      have hexp : Real.exp (2 - y) * Real.exp (y - 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hep : 0 < Real.exp (y - 2) := Real.exp_pos _
      have hep2 : 0 < Real.exp (2 - y) := Real.exp_pos _
      have hfpos : (0:ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hlow : (y - 2) ^ (n + 1) ≤ ((n + 1).factorial : ℝ) * Real.exp (y - 2) := by
        rwa [div_le_iff₀ hfpos, mul_comm] at hq
      have h4' : 0 ≤ (y - 2) ^ n * Real.exp (2 - y) := by positivity
      have h3 : (y - 2) ^ n * Real.exp (2 - y) * 2 ≤ ((n + 1).factorial : ℝ) := by
        have : (y - 2) ^ n * Real.exp (2 - y) * (y - 2) ≤ ((n + 1).factorial : ℝ) := by
          calc (y - 2) ^ n * Real.exp (2 - y) * (y - 2) = (y - 2) ^ (n + 1) * Real.exp (2 - y) := by ring
            _ ≤ ((n + 1).factorial : ℝ) * Real.exp (y - 2) * Real.exp (2 - y) := by gcongr
            _ = ((n + 1).factorial : ℝ) := by rw [mul_assoc, mul_comm (Real.exp (y - 2)), hexp, mul_one]
        exact (mul_le_mul_of_nonneg_left hz h4').trans this
      have hyn : y ^ n ≤ 2 ^ n * (y - 2) ^ n := by
        rw [← mul_pow]; gcongr; linarith
      calc y ^ n * (A * B / (A + B) ^ 2) ≤ y ^ n * Real.exp (2 - y) := by
            gcongr; exact hr2.trans hAB
        _ ≤ 2 ^ n * (y - 2) ^ n * Real.exp (2 - y) := by gcongr
        _ = 2 ^ n * ((y - 2) ^ n * Real.exp (2 - y)) := by ring
        _ ≤ 2 ^ n * ((n + 1).factorial : ℝ) := by
            gcongr; linarith
        _ ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by gcongr; norm_num

/-- the log-derivative of the transition. -/
def Hd (y : ℝ) : ℝ := (y⁻¹) ^ 2 + ((1 - y)⁻¹) ^ 2

lemma hasDerivAt_S {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt Real.smoothTransition
      (Real.smoothTransition x * (1 - Real.smoothTransition x) * Hd x) x := by
  have h1x : 0 < 1 - x := by linarith
  have := smoothTransition_hasDerivAt h0 h1
  convert this using 1
  have hA := (expNegInvGlue.pos_of_pos h0).ne'
  have hB := (expNegInvGlue.pos_of_pos h1x).ne'
  have hAB : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1x)).ne'
  unfold Real.smoothTransition Hd
  field_simp
  ring

lemma hasDerivAt_Hd {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt Hd (-2 * (x⁻¹) ^ 3 + 2 * ((1 - x)⁻¹) ^ 3) x := by
  have h1x : 0 < 1 - x := by linarith
  have e1 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 2) (-2 * (x⁻¹) ^ 3) x := by
    have := (hasDerivAt_inv h0.ne').fun_pow 2
    refine this.congr_deriv ?_
    have hx := h0.ne'
    field_simp
    norm_num
    rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
  have e2 : HasDerivAt (fun y : ℝ => ((1 - y)⁻¹) ^ 2) (2 * ((1 - x)⁻¹) ^ 3) x := by
    have h : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have := (h.fun_inv h1x.ne').fun_pow 2
    refine this.congr_deriv ?_
    have hx := h1x.ne'
    field_simp
    norm_num
    rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
  exact e1.add e2

/-- `S''` bound inside `(0,1)`. -/
lemma deriv2_smooth_inside {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |deriv (deriv Real.smoothTransition) x| ≤ 129024 := by
  have h1x : 0 < 1 - x := by linarith
  have hev : deriv Real.smoothTransition =ᶠ[nhds x]
      fun y => Real.smoothTransition y * (1 - Real.smoothTransition y) * Hd y := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (hasDerivAt_S hy.1 hy.2).deriv
  have hSx := hasDerivAt_S h0 h1
  have hHx := hasDerivAt_Hd h0 h1
  have hq : HasDerivAt (fun y => Real.smoothTransition y * (1 - Real.smoothTransition y) * Hd y) _ x :=
    (hSx.mul (hSx.const_sub 1)).mul hHx
  rw [hev.deriv_eq, hq.deriv]
  simp only [Pi.mul_apply]
  have s0 : 0 ≤ Real.smoothTransition x := Real.smoothTransition.nonneg x
  have s1 : Real.smoothTransition x ≤ 1 := Real.smoothTransition.le_one x
  have eA : Real.smoothTransition x * (1 - Real.smoothTransition x) =
      expNegInvGlue x * expNegInvGlue (1 - x) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by
    have hA := (expNegInvGlue.pos_of_pos h0).ne'
    have hB := (expNegInvGlue.pos_of_pos h1x).ne'
    have hAB : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
      (add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1x)).ne'
    unfold Real.smoothTransition
    field_simp
    ring
  obtain ⟨S, hS⟩ : ∃ S, S = Real.smoothTransition x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = S * (1 - S) := ⟨_, rfl⟩
  rw [← hS] at s0 s1 eA ⊢
  have r0 : 0 ≤ r := by rw [hr]; exact mul_nonneg s0 (by linarith)
  have kA : ∀ n : ℕ, (x⁻¹) ^ n * r ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by
    intro n
    have := key_bound_n n h0 h1
    rwa [hr, eA]
  have kB : ∀ n : ℕ, ((1 - x)⁻¹) ^ n * r ≤ 4 ^ n * ((n + 1).factorial : ℝ) := by
    intro n
    have := key_bound_n n h1x (by linarith : 1 - x < 1)
    rw [sub_sub_cancel, mul_comm (expNegInvGlue (1 - x)), add_comm (expNegInvGlue (1 - x))] at this
    rwa [hr, eA]
  have hH : Hd x = x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := rfl
  have px : 0 ≤ x⁻¹ := by positivity
  have py : 0 ≤ (1 - x)⁻¹ := by positivity
  generalize Hd x = H at *
  generalize x⁻¹ = u at *
  generalize (1 - x)⁻¹ = v at *
  have k4a : u ^ 4 * r ≤ 30720 := (kA 4).trans (by norm_num [Nat.factorial])
  have k4b : v ^ 4 * r ≤ 30720 := (kB 4).trans (by norm_num [Nat.factorial])
  have k3a : u ^ 3 * r ≤ 1536 := (kA 3).trans (by norm_num [Nat.factorial])
  have k3b : v ^ 3 * r ≤ 1536 := (kB 3).trans (by norm_num [Nat.factorial])
  simp only [← hr]
  have e : (r * H * (1 - S) + S * -(r * H)) * H + r * (-2 * u ^ 3 + 2 * v ^ 3) =
      r * H ^ 2 * (1 - 2 * S) + r * (-2 * u ^ 3 + 2 * v ^ 3) := by ring
  rw [e]
  have b1 : |r * H ^ 2 * (1 - 2 * S)| ≤ 122880 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * H ^ 2)]
    have : |1 - 2 * S| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : H ^ 2 ≤ 2 * u ^ 4 + 2 * v ^ 4 := by
      rw [hH]
      linarith [sq_nonneg (u ^ 2 - v ^ 2),
        show (u ^ 2 - v ^ 2) ^ 2 = 2 * u ^ 4 + 2 * v ^ 4 - (u ^ 2 + v ^ 2) ^ 2 by ring]
    calc r * H ^ 2 * |1 - 2 * S| ≤ r * H ^ 2 * 1 := by gcongr
      _ ≤ r * (2 * u ^ 4 + 2 * v ^ 4) := by rw [mul_one]; gcongr
      _ ≤ 122880 := by
          rw [show r * (2 * u ^ 4 + 2 * v ^ 4) = 2 * (u ^ 4 * r) + 2 * (v ^ 4 * r) by ring]
          linarith
  have b2 : |r * (-2 * u ^ 3 + 2 * v ^ 3)| ≤ 6144 := by
    rw [abs_mul, abs_of_nonneg r0]
    have : |-2 * u ^ 3 + 2 * v ^ 3| ≤ 2 * u ^ 3 + 2 * v ^ 3 := by
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg px 3
      have hv3 : 0 ≤ v ^ 3 := pow_nonneg py 3
      rw [abs_le]; constructor <;> linarith
    calc r * |-2 * u ^ 3 + 2 * v ^ 3| ≤ r * (2 * u ^ 3 + 2 * v ^ 3) := by gcongr
      _ ≤ 6144 := by
          rw [show r * (2 * u ^ 3 + 2 * v ^ 3) = 2 * (u ^ 3 * r) + 2 * (v ^ 3 * r) by ring]
          linarith
  have := abs_add_le (r * H ^ 2 * (1 - 2 * S)) (r * (-2 * u ^ 3 + 2 * v ^ 3))
  linarith

lemma deriv2_outside {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : deriv (deriv Real.smoothTransition) x = 0 := by
  have hf : Continuous (deriv (deriv Real.smoothTransition)) :=
    (QPBXDivDiff.cd_deriv (QPBXDivDiff.cd_deriv Real.smoothTransition.contDiff)).continuous
  have hT : IsClosed {y : ℝ | deriv (deriv Real.smoothTransition) y = 0} :=
    isClosed_eq hf continuous_const
  have key : ∀ y : ℝ, (y < 0 ∨ 1 < y) → deriv (deriv Real.smoothTransition) y = 0 := by
    intro y hy
    have h1 : deriv Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds
        (show y ∈ Set.Iio (0:ℝ) ∪ Set.Ioi 1 from hy)] with z hz
      exact deriv_smooth_outside (by rcases hz with hz | hz
                                     · left; exact le_of_lt hz
                                     · right; exact le_of_lt hz)
    rw [h1.deriv_eq]; simp
  rcases h with h | h
  · rcases lt_or_eq_of_le h with h | h
    · exact key x (Or.inl h)
    · subst h
      have : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by rw [closure_Iio]; simp
      exact (hT.closure_subset_iff.2 (fun y hy => key y (Or.inl hy))) this
  · rcases lt_or_eq_of_le h with h | h
    · exact key x (Or.inr h)
    · subst h
      have : (1 : ℝ) ∈ closure (Set.Ioi (1 : ℝ)) := by rw [closure_Ioi]; simp
      exact (hT.closure_subset_iff.2 (fun y hy => key y (Or.inr hy))) this

/-- **The curvature of the witness cutoff.** -/
theorem witness_deriv2_le (t : ℝ) : |deriv (deriv Cutoff.witness.χ) t| ≤ 1032224 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv Real.smoothTransition) :=
    QPBXDivDiff.cd_diff (QPBXDivDiff.cd_deriv Real.smoothTransition.contDiff)
  have hc : ∀ t : ℝ, HasDerivAt Cutoff.witness.χ (deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const 1)
    exact HasDerivAt.comp (h := fun t : ℝ => t ^ 2 - 1) t (hd (t ^ 2 - 1)).hasDerivAt h1
  have e : deriv Cutoff.witness.χ = fun t => deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t) := by
    funext t; exact (hc t).deriv
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).sub_const 1)
  have h3 : HasDerivAt (fun t : ℝ => deriv Real.smoothTransition (t ^ 2 - 1))
      (deriv (deriv Real.smoothTransition) (t ^ 2 - 1) * (2 * t)) t :=
    HasDerivAt.comp (h := fun t : ℝ => t ^ 2 - 1) t (hd1 (t ^ 2 - 1)).hasDerivAt h1
  have h4 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t)) _ t :=
    h3.mul h4
  rw [e, h2.deriv]
  by_cases h : 0 < t ^ 2 - 1 ∧ t ^ 2 - 1 < 1
  · have a1 := deriv2_smooth_inside h.1 h.2
    have a2 := deriv_smooth_inside h.1 h.2
    have ht2 : t ^ 2 ≤ 2 := by linarith [h.2]
    have e2 : deriv (deriv Real.smoothTransition) (t ^ 2 - 1) * (2 * t) * (2 * t) +
        deriv Real.smoothTransition (t ^ 2 - 1) * 2 =
        deriv (deriv Real.smoothTransition) (t ^ 2 - 1) * (4 * t ^ 2) +
        deriv Real.smoothTransition (t ^ 2 - 1) * 2 := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_nonneg (sq_nonneg t),
      abs_of_pos (two_pos : (0:ℝ) < 2)]
    have hb1 := mul_le_mul a1 (by linarith : 4 * t ^ 2 ≤ 8) (by positivity) (by norm_num : (0:ℝ) ≤ 129024)
    linarith
  · have hout : t ^ 2 - 1 ≤ 0 ∨ 1 ≤ t ^ 2 - 1 := by
      rcases not_and_or.mp h with h | h
      · left; exact not_lt.mp h
      · right; exact not_lt.mp h
    rw [deriv2_outside hout, deriv_smooth_outside hout]
    simp

open QPBXDivDiff in
theorem G_bounds (t : ℝ) (ht : |t| ≤ 3) :
    |G Cutoff.witness t| ≤ 1 ∧ |deriv (G Cutoff.witness) t| ≤ 193 ∧
      |deriv (deriv (G Cutoff.witness)) t| ≤ 1032610 := by
  by_cases h1 : |t| < 1
  · obtain ⟨a, b, c⟩ := G_flat Cutoff.witness h1
    rw [a, b, c]; norm_num
  · rw [not_lt] at h1
    have ht0 : t ≠ 0 := by rintro rfl; simp at h1; linarith
    have hχ : Differentiable ℝ Cutoff.witness.χ := cd_diff Cutoff.witness.smooth
    have hχ1 : Differentiable ℝ (deriv Cutoff.witness.χ) := cd_diff (cd_deriv Cutoff.witness.smooth)
    have hG : ∀ s : ℝ, s ≠ 0 → HasDerivAt (G Cutoff.witness)
        ((deriv Cutoff.witness.χ s * s - Cutoff.witness.χ s) / s ^ 2) s := by
      intro s hs
      have := (hχ s).hasDerivAt.div (hasDerivAt_id s) hs
      refine (this.congr_deriv ?_ : HasDerivAt (G Cutoff.witness) _ s)
      simp
    have hev : deriv (G Cutoff.witness) =ᶠ[nhds t]
        fun s => (deriv Cutoff.witness.χ s * s - Cutoff.witness.χ s) / s ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds ht0] with s hs
      exact (hG s hs).deriv
    have hn : HasDerivAt (fun s => deriv Cutoff.witness.χ s * s - Cutoff.witness.χ s)
        (deriv (deriv Cutoff.witness.χ) t * t) t := by
      have := (((hχ1 t).hasDerivAt.mul (hasDerivAt_id t)).sub (hχ t).hasDerivAt)
      refine this.congr_deriv ?_
      simp
    have hd2 : HasDerivAt (fun s => (deriv Cutoff.witness.χ s * s - Cutoff.witness.χ s) / s ^ 2) _ t :=
      hn.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
    rw [hev.deriv_eq]
    have a1 := witness_deriv_le t
    have a2 := witness_le_one t
    have a3 := witness_deriv2_le t
    have hat : 1 ≤ |t| := h1
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hnb : |deriv Cutoff.witness.χ t * t - Cutoff.witness.χ t| ≤ 193 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul a1 ht (abs_nonneg t) (by norm_num)
      linarith
    have hn1 : 1 ≤ t ^ 2 := by rw [hsq]; exact one_le_pow₀ hat
    refine ⟨?_, ?_, ?_⟩
    · unfold G
      rw [abs_div, div_le_one (by positivity)]
      linarith
    · rw [(hG t ht0).deriv, abs_div, div_le_iff₀ (by positivity), abs_of_nonneg (by positivity : (0:ℝ) ≤ t ^ 2)]
      linarith
    · rw [hd2.deriv]
      have e3 : (deriv (deriv Cutoff.witness.χ) t * t * t ^ 2 -
          (deriv Cutoff.witness.χ t * t - Cutoff.witness.χ t) * (((2:ℕ):ℝ) * t ^ (2 - 1))) / (t ^ 2) ^ 2 =
          (deriv (deriv Cutoff.witness.χ) t * t * t ^ 2 -
          (deriv Cutoff.witness.χ t * t - Cutoff.witness.χ t) * (2 * t)) / (t ^ 4) := by
        norm_num; ring
      rw [e3, abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 4), div_le_iff₀ (by positivity)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (two_pos : (0:ℝ) < 2)]
      have hq : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
      have hq2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have b1 : |deriv (deriv Cutoff.witness.χ) t| * |t| * t ^ 2 ≤ 1032224 * t ^ 4 := by
        have h1' : |t| * t ^ 2 ≤ t ^ 4 := by
          rw [← hq, ← hq2, show |t| * |t| ^ 2 = |t| ^ 3 by ring]
          exact pow_le_pow_right₀ hat (by norm_num)
        calc |deriv (deriv Cutoff.witness.χ) t| * |t| * t ^ 2
            = |deriv (deriv Cutoff.witness.χ) t| * (|t| * t ^ 2) := by ring
          _ ≤ 1032224 * t ^ 4 := mul_le_mul a3 h1' (by positivity) (by norm_num)
      have b2 : |deriv Cutoff.witness.χ t * t - Cutoff.witness.χ t| * (2 * |t|) ≤ 386 * t ^ 4 := by
        have h1' : |t| ≤ t ^ 4 := by
          rw [← hq]
          simpa using pow_le_pow_right₀ hat (show 1 ≤ 4 by norm_num)
        calc |deriv Cutoff.witness.χ t * t - Cutoff.witness.χ t| * (2 * |t|)
            ≤ 193 * (2 * t ^ 4) := mul_le_mul hnb (by linarith) (by positivity) (by norm_num)
          _ = 386 * t ^ 4 := by ring
      linarith

/-! ## The decay package with explicit constants (copies of `QPBXDivDiff` with `C` a parameter) -/

section Copies
open QPBXDivDiff ImbrieModel.RecordStage

theorem G_decay' (c : Cutoff) (C B0 B1 B2 : ℝ) (hC2 : 2 ≤ C) (hC0 : 3 * B0 ≤ C) (hC1 : 9 * B1 ≤ C)
    (hC3 : 27 * B2 ≤ C) (e0 : ∀ t : ℝ, |t| ≤ 3 → |G c t| ≤ B0)
    (e1 : ∀ t : ℝ, |t| ≤ 3 → |deriv (G c) t| ≤ B1)
    (e2 : ∀ t : ℝ, |t| ≤ 3 → |deriv (deriv (G c)) t| ≤ B2) : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧
    |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3 := by
  intro t
  by_cases ht : |t| ≤ 3
  · have e0 := e0 t ht
    have e1 := e1 t ht
    have e2 := e2 t ht
    have hr := ρ_ge t ht
    have hC0' : (0 : ℝ) ≤ C := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hr hC0'
      linarith
    · have hr2 : (1 / 3 : ℝ) ^ 2 ≤ ρ t ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
      have := mul_le_mul_of_nonneg_left hr2 hC0'
      linarith
    · have hr3 : (1 / 3 : ℝ) ^ 3 ≤ ρ t ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
      have := mul_le_mul_of_nonneg_left hr3 hC0'
      linarith
  · rw [not_le] at ht
    obtain ⟨a, b, d⟩ := G_far c (by linarith)
    have hρe : ρ t = |t|⁻¹ := ρ_eq t (by linarith)
    have hp : 0 < |t| := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [a, abs_inv, hρe]
      exact le_mul_of_one_le_left (inv_pos.mpr hp).le (by linarith)
    · rw [b, abs_neg, abs_inv, abs_pow, hρe, inv_pow]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · rw [d, abs_div, abs_pow, hρe, inv_pow, abs_of_pos (two_pos : (0:ℝ) < 2), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hC2 (by positivity)

theorem G_first_le' (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    ∀ x y : ℝ, |first (G c) x y| ≤ (8 * C) * ρ x * ρ y := by
  intro x y
  have hρx := ρ_pos x; have hρy := ρ_pos y
  have hAx := A_pos x; have hAy := A_pos y
  by_cases hfar : A x + A y ≤ 8 * |x - y|
  · have hxy : x ≠ y := by
      rintro rfl
      simp at hfar; linarith
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    simp only [first, hxy, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := (hC x).1; have e2 := (hC y).1
    have := abs_sub (G c x) (G c y)
    have h3 := ρ_add x y
    have h4 : (A x + A y) * (ρ x * ρ y) ≤ 8 * |x - y| * (ρ x * ρ y) :=
      mul_le_mul_of_nonneg_right hfar (by positivity)
    have h5 : C * ρ x + C * ρ y = C * ((A x + A y) * (ρ x * ρ y)) := by rw [← mul_add, h3]; ring
    have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ C)
    linarith [show C * (8 * |x - y| * (ρ x * ρ y)) = 8 * C * ρ x * ρ y * |x - y| by ring]
  · rw [not_le] at hfar
    obtain ⟨n1, n2, -⟩ := near_facts x y y hfar (by simp)
    have key := first_le_of (G_smooth c) x y |x - y| (3 * C * ρ x * ρ y) le_rfl (by
      intro ξ hξ
      obtain ⟨-, -, n3⟩ := near_facts x y ξ hfar hξ
      have h6 : ρ ξ ≤ 7 / 5 * ρ y := ρ_xi y ξ n3
      have h7 : ρ y ≤ 9 / 7 * ρ x := ρ_comp x y n1.le
      refine le_trans (hC ξ).2.1 ?_
      have hρξ := ρ_pos ξ
      have hsq : ρ ξ ^ 2 ≤ (7 / 5 * ρ y) ^ 2 := pow_le_pow_left₀ hρξ.le h6 2
      have h8 : ρ y ^ 2 ≤ 9 / 7 * ρ x * ρ y := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h7 hρy.le
      have h9 : ρ ξ ^ 2 ≤ 3 * (ρ x * ρ y) := by
        have : (7 / 5 * ρ y) ^ 2 = 49 / 25 * ρ y ^ 2 := by ring
        have : 0 ≤ ρ x * ρ y := (mul_pos hρx hρy).le
        linarith
      have h10 := mul_le_mul_of_nonneg_left h9 (by linarith : (0:ℝ) ≤ C)
      linarith [show C * (3 * (ρ x * ρ y)) = 3 * C * ρ x * ρ y by ring])
    refine le_trans key ?_
    have : 0 ≤ C * (ρ x * ρ y) := mul_nonneg (by linarith) (mul_pos hρx hρy).le
    linarith [show 3 * C * ρ x * ρ y = 3 * (C * (ρ x * ρ y)) by ring,
      show 8 * C * ρ x * ρ y = 8 * (C * (ρ x * ρ y)) by ring]

theorem G_first_zero' (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    ∀ y : ℝ, |first (G c) 0 y| ≤ C * ρ y ^ 2 := by
  intro y
  have hρy := ρ_pos y
  by_cases hy : |y| < 1
  · by_cases hy0 : y = 0
    · subst hy0
      have h1 := (G_flat c (t := 0) (by simp)).2.1
      simp [first, h1]
      positivity
    · have h0 := (G_flat c (t := 0) (by simp)).1
      simp [first, Ne.symm hy0, h0, (G_flat c hy).1]
      positivity
  · rw [not_lt] at hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have hd : 0 < |y| := abs_pos.mpr hy0
    have h0 := (G_flat c (t := 0) (by simp)).1
    simp only [first, Ne.symm hy0, ite_false, h0, zero_sub, zero_sub, abs_div, abs_neg]
    rw [div_le_iff₀ hd]
    have e := (hC y).1
    have hρ := ρ_eq y hy
    have : ρ y * |y| = 1 := by rw [hρ]; field_simp
    rw [sq, mul_assoc, mul_assoc, this, mul_one]
    exact e

theorem G_second_le' (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    ∀ x y z : ℝ, |second (G c) x y z| ≤ (8 * (8 * C) + 5 * C) * ρ x * ρ y * ρ z := by
  have hF := G_first_le' c C hC2 hC
  have hK1 : 0 ≤ 8 * C := by linarith
  intro x y z
  generalize 8 * C = K1 at hF hK1 ⊢
  have hρx := ρ_pos x; have hρy := ρ_pos y; have hρz := ρ_pos z
  have hP := mul_pos (mul_pos hρx hρy) hρz
  have hAx := A_pos x; have hAy := A_pos y; have hAz := A_pos z
  by_cases hxy : A x + A y ≤ 8 * |x - y|
  · have hne : x ≠ y := by
      rintro rfl
      simp at hxy; linarith
    have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [(second_symm (G c) x y z).2]
    simp only [second, hne, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := hF x z; have e2 := hF y z
    have := abs_sub (first (G c) x z) (first (G c) y z)
    have h3 := ρ_add x y
    have h4 : (A x + A y) * (ρ x * ρ y * ρ z) ≤ 8 * |x - y| * (ρ x * ρ y * ρ z) :=
      mul_le_mul_of_nonneg_right hxy hP.le
    have h5 : K1 * ρ x * ρ z + K1 * ρ y * ρ z = K1 * ((A x + A y) * (ρ x * ρ y * ρ z)) := by
      rw [show K1 * ρ x * ρ z + K1 * ρ y * ρ z = K1 * ρ z * (ρ x + ρ y) by ring, h3]; ring
    have h6 := mul_le_mul_of_nonneg_left h4 hK1
    have h7 : 0 ≤ 5 * C * ρ x * ρ y * ρ z * |x - y| := by positivity
    linarith [show (8 * K1 + 5 * C) * ρ x * ρ y * ρ z * |x - y| =
      K1 * (8 * |x - y| * (ρ x * ρ y * ρ z)) + 5 * C * ρ x * ρ y * ρ z * |x - y| by ring]
  by_cases hyz : A y + A z ≤ 8 * |y - z|
  · have hne : y ≠ z := by
      rintro rfl
      simp at hyz; linarith
    have hd : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [(second_symm (G c) x y z).1]
    simp only [second, hne, ite_false]
    rw [abs_div, div_le_iff₀ hd]
    have e1 := hF y x; have e2 := hF z x
    have := abs_sub (first (G c) y x) (first (G c) z x)
    have h3 := ρ_add y z
    have h4 : (A y + A z) * (ρ x * ρ y * ρ z) ≤ 8 * |y - z| * (ρ x * ρ y * ρ z) :=
      mul_le_mul_of_nonneg_right hyz hP.le
    have h5 : K1 * ρ y * ρ x + K1 * ρ z * ρ x = K1 * ((A y + A z) * (ρ x * ρ y * ρ z)) := by
      rw [show K1 * ρ y * ρ x + K1 * ρ z * ρ x = K1 * ρ x * (ρ y + ρ z) by ring, h3]; ring
    have h6 := mul_le_mul_of_nonneg_left h4 hK1
    have h7 : 0 ≤ 5 * C * ρ x * ρ y * ρ z * |y - z| := by positivity
    linarith [show (8 * K1 + 5 * C) * ρ x * ρ y * ρ z * |y - z| =
      K1 * (8 * |y - z| * (ρ x * ρ y * ρ z)) + 5 * C * ρ x * ρ y * ρ z * |y - z| by ring]
  · rw [not_le] at hxy hyz
    have hyz' : 8 * |z - y| < A z + A y := by rw [abs_sub_comm, add_comm]; exact hyz
    obtain ⟨nx1, nx2, -⟩ := near_facts x y y hxy (by simp)
    obtain ⟨nz1, nz2, -⟩ := near_facts z y y hyz' (by simp)
    have hx7 := ρ_comp x y nx1.le
    have hz7 := ρ_comp z y nz1.le
    have hM : ∀ r : ℝ, |x - y| ≤ r → |z - y| ≤ r → (∀ ξ, |ξ - y| ≤ r → 5 * A y < 7 * A ξ) →
        |second (G c) x y z| ≤ (8 * K1 + 5 * C) * ρ x * ρ y * ρ z := by
      intro r hx hz hξ
      have := second_le_of (G_smooth c) x y z r (5 * C * ρ x * ρ y * ρ z) hx hz (by
        intro ξ hξ'
        have h6 : ρ ξ ≤ 7 / 5 * ρ y := ρ_xi y ξ (hξ ξ hξ')
        have hρξ := ρ_pos ξ
        refine le_trans (hC ξ).2.2 ?_
        have h3 : ρ ξ ^ 3 ≤ (7 / 5 * ρ y) ^ 3 := pow_le_pow_left₀ hρξ.le h6 3
        have h9 : ρ y ^ 3 ≤ (9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z) := by
          have h2 : ρ y * ρ y ≤ (9 / 7 * ρ x) * (9 / 7 * ρ z) := mul_le_mul hx7 hz7 hρy.le (by positivity)
          have h3' := mul_le_mul_of_nonneg_right h2 hρy.le
          linarith [show ρ y ^ 3 = ρ y * ρ y * ρ y by ring,
            show (9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z) = (9 / 7 * ρ x) * (9 / 7 * ρ z) * ρ y by ring]
        have h3' : ρ ξ ^ 3 ≤ 5 * (ρ x * ρ y * ρ z) := by
          have : (7 / 5 * ρ y) ^ 3 = 343 / 125 * ρ y ^ 3 := by ring
          have : (9 / 7 * ρ x) * ρ y * (9 / 7 * ρ z) = 81 / 49 * (ρ x * ρ y * ρ z) := by ring
          have : 0 ≤ ρ x * ρ y * ρ z := hP.le
          linarith
        have h4' := mul_le_mul_of_nonneg_left h3' (by linarith : (0:ℝ) ≤ C)
        linarith [show C * (5 * (ρ x * ρ y * ρ z)) = 5 * C * ρ x * ρ y * ρ z by ring])
      refine le_trans this ?_
      have : 0 ≤ 8 * K1 * ρ x * ρ y * ρ z := by positivity
      linarith [show (8 * K1 + 5 * C) * ρ x * ρ y * ρ z =
        8 * K1 * ρ x * ρ y * ρ z + 5 * C * ρ x * ρ y * ρ z by ring]
    rcases le_total |x - y| |z - y| with h | h
    · refine hM |z - y| h le_rfl (fun ξ hξ => ?_)
      exact (near_facts z y ξ hyz' hξ).2.2
    · refine hM |x - y| le_rfl h (fun ξ hξ => ?_)
      exact (near_facts x y ξ hxy hξ).2.2

theorem G_second_zero' (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    ∀ y z : ℝ, |second (G c) 0 y z| ≤ (C + 8 * C) * ρ y * ρ z * (ρ y + ρ z) := by
  have hF := G_first_le' c C hC2 hC
  have hZ := G_first_zero' c C hC2 hC
  have hK1 : 0 ≤ 8 * C := by linarith
  have hK0 : 0 ≤ C := by linarith
  generalize 8 * C = K1 at hF hK1 ⊢
  generalize C = K0 at hZ hK0 ⊢
  have aux : ∀ y z : ℝ, 1 ≤ |z| →
      |second (G c) 0 y z| ≤ (K0 + K1) * ρ y * ρ z * (ρ y + ρ z) := by
    intro y z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hd : 0 < |z| := abs_pos.mpr hz0
    have hρz := ρ_pos z; have hρy := ρ_pos y
    have hz1 : ρ z * |z| = 1 := by rw [ρ_eq z hz]; field_simp
    simp only [second, Ne.symm hz0, ite_false]
    rw [abs_div, div_le_iff₀ (by simpa using hd)]
    have e1 := hZ y
    have e2 := hF z y
    have := abs_sub (first (G c) 0 y) (first (G c) z y)
    simp only [zero_sub, abs_neg]
    have key : (K0 + K1) * ρ y * ρ z * (ρ y + ρ z) * |z| = (K0 + K1) * ρ y * (ρ y + ρ z) := by
      linear_combination ((K0 + K1) * ρ y * (ρ y + ρ z)) * hz1
    rw [key]
    have hp1 : 0 ≤ K0 * (ρ y * ρ z) := mul_nonneg hK0 (mul_pos hρy hρz).le
    have hp2 : 0 ≤ K1 * (ρ y * ρ y) := mul_nonneg hK1 (mul_pos hρy hρy).le
    linarith [show (K0 + K1) * ρ y * (ρ y + ρ z) =
      K0 * ρ y ^ 2 + K1 * ρ z * ρ y + K0 * (ρ y * ρ z) + K1 * (ρ y * ρ y) by ring]
  intro y z
  by_cases hz : 1 ≤ |z|
  · exact aux y z hz
  · by_cases hy : 1 ≤ |y|
    · rw [(second_symm (G c) 0 y z).2]
      exact (aux z y hy).trans (le_of_eq (by ring))
    · rw [not_le] at hy hz
      rw [second_flat c (by simp) hy hz]
      simp
      have := ρ_pos y; have := ρ_pos z
      positivity

theorem G_second_zero2' (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    ∀ z : ℝ, |second (G c) 0 0 z| ≤ C * ρ z ^ 3 := by
  have hZ := G_first_zero' c C hC2 hC
  have hK0 : 0 ≤ C := by linarith
  generalize C = K0 at hZ hK0 ⊢
  intro z
  have hρz := ρ_pos z
  by_cases hz : 1 ≤ |z|
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hd : 0 < |z| := abs_pos.mpr hz0
    have hz1 : ρ z * |z| = 1 := by rw [ρ_eq z hz]; field_simp
    have h0 : first (G c) 0 0 = 0 := by
      simp [first, (G_flat c (t := 0) (by simp)).2.1]
    simp only [second, Ne.symm hz0, ite_false, h0, zero_sub, abs_div, abs_neg]
    rw [div_le_iff₀ hd, first_symm (G c) z 0]
    have e := hZ z
    have key : K0 * ρ z ^ 3 * |z| = K0 * ρ z ^ 2 := by
      linear_combination (K0 * ρ z ^ 2) * hz1
    rw [key]
    simpa using e
  · rw [not_le] at hz
    rw [second_flat c (by simp) (by simp) hz]
    simp
    positivity

theorem fW_bounds (c : Cutoff) (C : ℝ) (hC2 : 2 ≤ C) (hC : ∀ t : ℝ, |G c t| ≤ C * ρ t ∧ |deriv (G c) t| ≤ C * ρ t ^ 2 ∧ |deriv (deriv (G c)) t| ≤ C * ρ t ^ 3) :
    (∀ δ x : ℝ, 0 < δ → |PX.fW c δ x| ≤ C * QPBXW.rowF δ x) ∧
    (∀ δ x y : ℝ, 0 < δ → |first (PX.fW c δ) x y| ≤ 8 * C * QPBXW.rowF δ x * QPBXW.rowF δ y) ∧
    (∀ δ y : ℝ, 0 < δ → |first (PX.fW c δ) 0 y| ≤ C * QPBXW.rowF δ y ^ 2) ∧
    (∀ δ x y z : ℝ, 0 < δ → |second (PX.fW c δ) x y z| ≤
      (8 * (8 * C) + 5 * C) * QPBXW.rowF δ x * QPBXW.rowF δ y * QPBXW.rowF δ z) ∧
    (∀ δ y z : ℝ, 0 < δ → |second (PX.fW c δ) 0 y z| ≤
      (C + 8 * C) * QPBXW.rowF δ y * QPBXW.rowF δ z * (QPBXW.rowF δ y + QPBXW.rowF δ z)) ∧
    (∀ δ z : ℝ, 0 < δ → |second (PX.fW c δ) 0 0 z| ≤ C * QPBXW.rowF δ z ^ 3) := by
  have hF := G_first_le' c C hC2 hC
  have hZ := G_first_zero' c C hC2 hC
  have hS := G_second_le' c C hC2 hC
  have hSz := G_second_zero' c C hC2 hC
  have hSz2 := G_second_zero2' c C hC2 hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ x hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, abs_mul, abs_of_pos hu]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hC (δ⁻¹ * x)).1 hu.le).trans (le_of_eq (by ring))
  · intro δ x y hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, first_scale _ _ _ hu.ne', abs_mul, abs_of_pos (mul_pos hu hu)]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hF (δ⁻¹ * x) (δ⁻¹ * y)) (mul_pos hu hu).le).trans
      (le_of_eq (by ring))
  · intro δ y hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, first_scale _ _ _ hu.ne', abs_mul, abs_of_pos (mul_pos hu hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hZ (δ⁻¹ * y)) (mul_pos hu hu).le).trans
      (le_of_eq (by ring))
  · intro δ x y z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ]
    exact (mul_le_mul_of_nonneg_left (hS (δ⁻¹ * x) (δ⁻¹ * y) (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans (le_of_eq (by ring))
  · intro δ y z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hSz (δ⁻¹ * y) (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans (le_of_eq (by ring))
  · intro δ z hδ
    have hu : 0 < δ⁻¹ := inv_pos.mpr hδ
    rw [fW_eq c hδ, second_scale _ _ _ hu.ne', abs_mul,
      abs_of_pos (mul_pos (mul_pos hu hu) hu)]
    simp only [rowF_eq hδ, mul_zero]
    exact (mul_le_mul_of_nonneg_left (hSz2 (δ⁻¹ * z))
      (mul_pos (mul_pos hu hu) hu).le).trans (le_of_eq (by ring))


end Copies

section DD
open scoped Classical
open PX QPBXW QPBXW3
open ImbrieModel.RecordStage (first second)

theorem dd_explicit (c : Cutoff) (Kf K1 K0 K2 Kz Kw : ℝ)
    (hKf : ∀ δ x : ℝ, 0 < δ → |PX.fW c δ x| ≤ Kf * rowF δ x)
    (hK1 : ∀ δ x y : ℝ, 0 < δ → |RecordStage.first (PX.fW c δ) x y| ≤ K1 * rowF δ x * rowF δ y)
    (hK0 : ∀ δ y : ℝ, 0 < δ → |RecordStage.first (PX.fW c δ) 0 y| ≤ K0 * rowF δ y ^ 2)
    (hK2 : ∀ δ x y z : ℝ, 0 < δ →
      |RecordStage.second (PX.fW c δ) x y z| ≤ K2 * rowF δ x * rowF δ y * rowF δ z)
    (hKz : ∀ δ y z : ℝ, 0 < δ → |RecordStage.second (PX.fW c δ) 0 y z| ≤
      Kz * rowF δ y * rowF δ z * (rowF δ y + rowF δ z))
    (hKw : ∀ δ z : ℝ, 0 < δ → |RecordStage.second (PX.fW c δ) 0 0 z| ≤ Kw * rowF δ z ^ 3) :
    DDb c (2 * (|Kf| + |K1| + |K0| + |K2| + |Kz| + |Kw|)) := by
  have D := QPBXDivDiff.divDiffFacts c
  have a1 := abs_nonneg Kf
  have a2 := abs_nonneg K1
  have a3 := abs_nonneg K0
  have a4 := abs_nonneg K2
  have a5 := abs_nonneg Kz
  have a6 := abs_nonneg Kw
  refine ⟨by positivity, ?_⟩
  intro δ hδ val
  have hp : ∀ x, 0 < rowF δ x := rowF_pos hδ
  set K : ℝ := 2 * (|Kf| + |K1| + |K0| + |K2| + |Kz| + |Kw|) with hKdef
  have kf : Kf ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k1 : K1 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k0 : K0 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have k2 : K2 ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have kz : 2 * |Kz| ≤ K := by rw [hKdef]; linarith
  have kw : Kw ≤ K := (le_abs_self _).trans (by rw [hKdef]; linarith)
  have K0nn : 0 ≤ K := by rw [hKdef]; positivity
  have firstz : ∀ y : ℝ, |first (fW c δ) 0 y| ≤ K * (rowF δ y * rowF δ y * 1) := by
    intro y
    have h := hK0 δ y hδ
    rw [sq] at h
    exact le_K (p := rowF δ y * rowF δ y * 1) (by rw [mul_one]; exact h)
      (by have := hp y; positivity) k0
  have secz : ∀ y z : ℝ, |second (fW c δ) 0 y z| ≤
      K * (rowF δ y * rowF δ z * rowF δ (if |y| ≤ |z| then y else z)) := by
    intro y z
    have h := sec0 c hδ Kz (fun y z => hKz δ y z hδ) y z
    refine le_K (p := rowF δ y * rowF δ z * rowF δ (if |y| ≤ |z| then y else z)) ?_
      (by have := hp y; have := hp z; have := hp (if |y| ≤ |z| then y else z); positivity) kz
    exact h
  have secz2 : ∀ z : ℝ, |second (fW c δ) 0 0 z| ≤ K * (rowF δ z * rowF δ z * rowF δ z) := by
    intro z
    have h := hKw δ z hδ
    refine le_K (p := rowF δ z * rowF δ z * rowF δ z) ?_ (by have := hp z; positivity) kw
    calc _ ≤ _ := h
      _ = _ := by ring
  have sy : ∀ x y z : ℝ, second (fW c δ) x y z = second (fW c δ) y x z ∧
      second (fW c δ) x y z = second (fW c δ) x z y := fun x y z => D.second_symm δ x y z hδ
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [QPBXT.mtrans, rowP]
    split_ifs with h
    · rw [h]
      simp only [List.map_nil, List.prod_nil, mul_one, D.zero δ 0 hδ (by simpa using hδ.le)]
      simpa using K0nn
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact le_K (hKf δ _ hδ) (hp _).le kf
  · intro a b
    simp only [QPBXT.mtrans, rowP]
    split_ifs with ha hb hb
    · rw [ha, hb, first_00 c hδ]
      simpa using K0nn
    · rw [ha]
      simpa using firstz (val b)
    · rw [ImbrieModel.RecordStage.first_symm, hb]
      simpa using firstz (val a)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have := hK1 δ (val a) (val b) hδ
      have h1 := hp (val a)
      have h2 := hp (val b)
      refine le_K (p := rowF δ (val a) * rowF δ (val b)) (by linarith [this]) (by positivity) k1
  · intro a b d
    simp only [QPBXT.mtrans, rowP]
    have ite_val : ∀ (a b : QPT2Cat.KRow) (y z : ℝ), val a = y → val b = z →
        val (if |y| ≤ |z| then a else b) = if |y| ≤ |z| then y else z := by
      intro a b y z h1 h2
      split_ifs <;> simp [*]
    have fin3 : ∀ (y z : ℝ) (a b : QPT2Cat.KRow), val a = y → val b = z →
        |second (fW c δ) 0 y z| ≤
          K * (rowF δ y * (rowF δ z * rowF δ (val (if |y| ≤ |z| then a else b)))) := by
      intro y z a b h1 h2
      rw [ite_val a b y z h1 h2]
      refine (secz y z).trans (le_of_eq ?_)
      ring
    by_cases ha : val a = 0
    · by_cases hb : val b = 0
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd, second_000 c hδ]
          exact K0nn
        · simp [List.filter, ha, hb, hd]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy 0 (val b) 0).2]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
        · simp [List.filter, ha, hb, hd]
          have := fin3 (val b) (val d) b d rfl rfl
          simpa using this
    · by_cases hb : val b = 0
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) 0 0).1, (sy 0 (val a) 0).2]
          refine (secz2 _).trans (le_of_eq ?_)
          ring
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) 0 (val d)).1]
          have := fin3 (val a) (val d) a d rfl rfl
          simpa using this
      · by_cases hd : val d = 0
        · simp [List.filter, ha, hb, hd]
          rw [(sy (val a) (val b) 0).2, (sy (val a) 0 (val b)).1]
          have := fin3 (val a) (val b) a b rfl rfl
          simpa using this
        · simp [List.filter, ha, hb, hd]
          have := hK2 δ (val a) (val b) (val d) hδ
          refine le_K (p := rowF δ (val a) * (rowF δ (val b) * rowF δ (val d))) ?_
            (by have := hp (val a); have := hp (val b); have := hp (val d); positivity) k2
          calc _ ≤ _ := this
            _ = _ := by ring

end DD

/-- the decay constant of `G` for the witness cutoff -/
def C0 : ℝ := 27880470

theorem decayW : ∀ t : ℝ, |QPBXDivDiff.G Cutoff.witness t| ≤ C0 * QPBXDivDiff.ρ t ∧
    |deriv (QPBXDivDiff.G Cutoff.witness) t| ≤ C0 * QPBXDivDiff.ρ t ^ 2 ∧
    |deriv (deriv (QPBXDivDiff.G Cutoff.witness)) t| ≤ C0 * QPBXDivDiff.ρ t ^ 3 :=
  G_decay' Cutoff.witness C0 1 193 1032610 (by norm_num [C0]) (by norm_num [C0]) (by norm_num [C0])
    (by norm_num [C0]) (fun t ht => (G_bounds t ht).1) (fun t ht => (G_bounds t ht).2.1)
    (fun t ht => (G_bounds t ht).2.2)

/-- **KER-K.** An explicit `K` in `QPBXW3.dd_const` for the witness cutoff, `log K ≤ 10^5`. -/
theorem kerK : ∃ K : ℝ, 0 ≤ K ∧ Real.log K ≤ 10 ^ 5 ∧ QPBXW3.DDb Cutoff.witness K := by
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := fW_bounds Cutoff.witness C0 (by norm_num [C0]) decayW
  have hC : (0:ℝ) ≤ C0 := by norm_num [C0]
  have hD := dd_explicit Cutoff.witness C0 (8 * C0) C0 (8 * (8 * C0) + 5 * C0) (C0 + 8 * C0) C0
    (fun δ x h => by simpa using b0 δ x h) (fun δ x y h => by simpa using b1 δ x y h)
    (fun δ y h => b2 δ y h) (fun δ x y z h => b3 δ x y z h) (fun δ y z h => b4 δ y z h)
    (fun δ z h => b5 δ z h)
  refine ⟨_, hD.1, ?_, hD⟩
  have hK : 2 * (|C0| + |8 * C0| + |C0| + |8 * (8 * C0) + 5 * C0| + |C0 + 8 * C0| + |C0|) ≤ 2 ^ 40 := by
    simp only [C0]; norm_num [abs_of_nonneg]
  have hpos : 0 < 2 * (|C0| + |8 * C0| + |C0| + |8 * (8 * C0) + 5 * C0| + |C0 + 8 * C0| + |C0|) := by
    simp only [C0]; norm_num [abs_of_nonneg]
  calc _ ≤ Real.log ((2:ℝ) ^ 40) := Real.log_le_log hpos hK
    _ = 40 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 10 ^ 5 := by linarith [Real.log_two_lt_d9]

end QPBXYKerK
