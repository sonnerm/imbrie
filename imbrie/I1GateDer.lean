import imbrie.I1Gate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# I1GateDer: the derivative of the gate (W6 (gate))

Source: `imbrie/i1_bounds.md` 5.2, **W6 (gate)**: `|∂_xχ_B| ≤ C_ϑ p_B (2‖∂_xK_B^{ph}‖ + |∂_xg_B|)/g_B`.
Along a differentiable path of eigenvalues `λ^y_a(t)` and thresholds `g(t) > 0`:
`|f_p′(x)| ≤ 2p f_p(x)` and `|x f_p′(x)| ≤ 2p f_p(x)` (`p ≥ 1`), so
`|d𝖲/dt| ≤ 2p 𝖲 (D + |ġ|)/g`, `D = max_{y, a ≠ a'} |λ̇^y_a − λ̇^y_{a'}|`; and for `χ = ϑ(𝖲)` with `ϑ′`
supported in `𝖲 ≤ 1/2`, `|χ̇| ≤ ‖ϑ′‖_∞ p (D + |ġ|)/g`. With Weyl (`D ≤ 2‖∂K‖` almost everywhere,
`BoundedMBL.OrderedHermitianWeyl.sorted_sub_le`) this is W6 (gate) with `C_ϑ = ‖ϑ′‖_∞`; note that no
factor counts the pairs.
-/

namespace I1GateDer

open I1Gate

/-- The derivative of `f_p`. -/
theorem hasDerivAt_fp_aux (p : ℕ) (x : ℝ) :
    HasDerivAt (fp p) (-(2 * p : ℝ) * x ^ (2 * p - 1) * fp p x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ (2 * p)) (((2 * p : ℕ) : ℝ) * x ^ (2 * p - 1)) x :=
    (hasDerivAt_pow (2 * p) x).const_add 1
  have h2 := h1.fun_inv (den_pos p x).ne'
  have hfun : fp p = fun y : ℝ => (1 + y ^ (2 * p))⁻¹ := by
    funext y
    rw [fp, one_div]
  rw [hfun]
  convert h2 using 1
  rw [div_eq_mul_inv, inv_pow]
  push_cast
  ring

/-- `|x|^{2p−1} f_p(x) ≤ 1`. -/
theorem abs_pow_pred_mul_fp_le (p : ℕ) (x : ℝ) : |x| ^ (2 * p - 1) * fp p x ≤ 1 := by
  have hden := den_pos p x
  rw [fp, mul_one_div, div_le_one hden, ← pow_abs_two_mul]
  rcases le_total |x| 1 with h | h
  · have h1 := pow_le_one₀ (n := 2 * p - 1) (abs_nonneg x) h
    have h2 := pow_nonneg (abs_nonneg x) (2 * p)
    linarith
  · have h1 := pow_le_pow_right₀ h (Nat.sub_le (2 * p) 1)
    linarith

/-- `|x|^{2p} f_p(x) ≤ 1`. -/
theorem abs_pow_mul_fp_le (p : ℕ) (x : ℝ) : |x| ^ (2 * p) * fp p x ≤ 1 := by
  have hden := den_pos p x
  rw [fp, mul_one_div, div_le_one hden, pow_abs_two_mul]
  linarith

theorem abs_deriv_fp_le {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    |deriv (fp p) x| ≤ 2 * p * fp p x := by
  rw [(hasDerivAt_fp_aux p x).deriv]
  have hf := fp_nonneg p x
  have hA := abs_pow_pred_mul_fp_le p x
  have h2p : (0 : ℝ) ≤ 2 * p * fp p x := mul_nonneg (by positivity) hf
  have he : |-(2 * p : ℝ) * x ^ (2 * p - 1) * fp p x ^ 2| =
      (2 * p * fp p x) * (|x| ^ (2 * p - 1) * fp p x) := by
    rw [abs_mul, abs_mul, abs_neg, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * p),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ fp p x ^ 2)]
    ring
  rw [he]
  calc (2 * p * fp p x) * (|x| ^ (2 * p - 1) * fp p x) ≤ (2 * p * fp p x) * 1 :=
        mul_le_mul_of_nonneg_left hA h2p
    _ = 2 * p * fp p x := mul_one _

theorem abs_mul_deriv_fp_le {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    |x * deriv (fp p) x| ≤ 2 * p * fp p x := by
  rw [(hasDerivAt_fp_aux p x).deriv]
  have hf := fp_nonneg p x
  have hB := abs_pow_mul_fp_le p x
  have h2p : (0 : ℝ) ≤ 2 * p * fp p x := mul_nonneg (by positivity) hf
  have hpow : |x| * |x| ^ (2 * p - 1) = |x| ^ (2 * p) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have he : |x * (-(2 * p : ℝ) * x ^ (2 * p - 1) * fp p x ^ 2)| =
      (2 * p * fp p x) * (|x| ^ (2 * p) * fp p x) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * p),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ fp p x ^ 2), ← hpow]
    ring
  rw [he]
  calc (2 * p * fp p x) * (|x| ^ (2 * p) * fp p x) ≤ (2 * p * fp p x) * 1 :=
        mul_le_mul_of_nonneg_left hB h2p
    _ = 2 * p * fp p x := mul_one _

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]
  exact abs_add_le a (-b)

theorem termDer_split (c u u' g g' : ℝ) (hg : g ≠ 0) :
    c * ((u' * g - u * g') / g ^ 2) = c * u' / g - (u / g * c) * g' / g := by
  field_simp

/-- One term of the gate sum along a path: `s ↦ f_p(u(s)/g(s))` is differentiable at `t`. -/
theorem hasDerivAt_term (p : ℕ) {u g : ℝ → ℝ} {u' g' t : ℝ} (hg : 0 < g t)
    (hu : HasDerivAt u u' t) (hgd : HasDerivAt g g' t) :
    HasDerivAt (fun s => fp p (u s / g s))
      (deriv (fp p) (u t / g t) * ((u' * g t - u t * g') / g t ^ 2)) t := by
  have hq : HasDerivAt (fun s => u s / g s) ((u' * g t - u t * g') / g t ^ 2) t :=
    hu.fun_div hgd hg.ne'
  exact HasDerivAt.comp (h₂ := fp p) (h := fun s => u s / g s) t
    (hasDerivAt_fp_aux p (u t / g t)).differentiableAt.hasDerivAt hq

/-- The bound for one term: `|d/dt f_p(u/g)| ≤ 2p (D + |ġ|)/g · f_p(u/g)` when `|u̇| ≤ D`. -/
theorem abs_termDer_le {p : ℕ} (hp : 1 ≤ p) {u u' g g' D : ℝ} (hg : 0 < g) (hD : |u'| ≤ D) :
    |deriv (fp p) (u / g) * ((u' * g - u * g') / g ^ 2)| ≤
      2 * p * (D + |g'|) / g * fp p (u / g) := by
  rw [termDer_split _ u u' g g' hg.ne']
  have h1 := abs_deriv_fp_le hp (u / g)
  have h2 := abs_mul_deriv_fp_le hp (u / g)
  have hf := fp_nonneg p (u / g)
  have hc0 : (0 : ℝ) ≤ 2 * p * fp p (u / g) := mul_nonneg (by positivity) hf
  have e1 : |deriv (fp p) (u / g)| * |u'| ≤ (2 * p * fp p (u / g)) * D :=
    mul_le_mul h1 hD (abs_nonneg _) hc0
  have e2 : |u / g * deriv (fp p) (u / g)| * |g'| ≤ (2 * p * fp p (u / g)) * |g'| :=
    mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  calc |deriv (fp p) (u / g) * u' / g - (u / g * deriv (fp p) (u / g)) * g' / g|
      ≤ |deriv (fp p) (u / g) * u' / g| + |(u / g * deriv (fp p) (u / g)) * g' / g| :=
        abs_sub_le_add _ _
    _ = |deriv (fp p) (u / g)| * |u'| / g + |u / g * deriv (fp p) (u / g)| * |g'| / g := by
        rw [abs_div, abs_div, abs_mul, abs_mul (u / g * deriv (fp p) (u / g)), abs_of_pos hg]
    _ ≤ (2 * p * fp p (u / g)) * D / g + (2 * p * fp p (u / g)) * |g'| / g :=
        add_le_add (div_le_div_of_nonneg_right e1 hg.le) (div_le_div_of_nonneg_right e2 hg.le)
    _ = 2 * p * (D + |g'|) / g * fp p (u / g) := by ring

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- `|d𝖲/dt| ≤ 2p 𝖲 (D + |ġ|)/g`. -/
theorem abs_deriv_gateSum_le {p : ℕ} (hp : 1 ≤ p) (lam : ι → d → ℝ → ℝ) (lam' : ι → d → ℝ)
    (g : ℝ → ℝ) (g' : ℝ) (t : ℝ) (hg : 0 < g t)
    (hlam : ∀ y a, HasDerivAt (lam y a) (lam' y a) t) (hgd : HasDerivAt g g' t)
    (D : ℝ) (hD : ∀ y a a', a ≠ a' → |lam' y a - lam' y a'| ≤ D) :
    ∃ S' : ℝ, HasDerivAt (fun s => gateSum p (g s) (fun y a => lam y a s)) S' t ∧
      |S'| ≤ 2 * p * gateSum p (g t) (fun y a => lam y a t) * (D + |g'|) / g t := by
  have hterm : ∀ y a a', HasDerivAt (fun s => fp p ((lam y a s - lam y a' s) / g s))
      (deriv (fp p) ((lam y a t - lam y a' t) / g t) *
        (((lam' y a - lam' y a') * g t - (lam y a t - lam y a' t) * g') / g t ^ 2)) t :=
    fun y a a' => hasDerivAt_term p hg ((hlam y a).fun_sub (hlam y a')) hgd
  have hbound : ∀ y a, ∀ a' ∈ Finset.univ.erase a,
      |deriv (fp p) ((lam y a t - lam y a' t) / g t) *
        (((lam' y a - lam' y a') * g t - (lam y a t - lam y a' t) * g') / g t ^ 2)| ≤
      2 * p * (D + |g'|) / g t * fp p ((lam y a t - lam y a' t) / g t) :=
    fun y a a' ha' => abs_termDer_le hp hg (hD y a a' (Finset.ne_of_mem_erase ha').symm)
  refine ⟨∑ y, ∑ a, ∑ a' ∈ Finset.univ.erase a,
      deriv (fp p) ((lam y a t - lam y a' t) / g t) *
        (((lam' y a - lam' y a') * g t - (lam y a t - lam y a' t) * g') / g t ^ 2), ?_, ?_⟩
  · exact HasDerivAt.fun_sum fun y _ => HasDerivAt.fun_sum fun a _ =>
      HasDerivAt.fun_sum fun a' _ => hterm y a a'
  · calc |∑ y, ∑ a, ∑ a' ∈ Finset.univ.erase a,
          deriv (fp p) ((lam y a t - lam y a' t) / g t) *
            (((lam' y a - lam' y a') * g t - (lam y a t - lam y a' t) * g') / g t ^ 2)|
        ≤ ∑ y, ∑ a, ∑ a' ∈ Finset.univ.erase a,
          |deriv (fp p) ((lam y a t - lam y a' t) / g t) *
            (((lam' y a - lam' y a') * g t - (lam y a t - lam y a' t) * g') / g t ^ 2)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a _ =>
              Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, ∑ a, ∑ a' ∈ Finset.univ.erase a,
          2 * p * (D + |g'|) / g t * fp p ((lam y a t - lam y a' t) / g t) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun a' ha' => hbound y a a' ha'
      _ = 2 * p * (D + |g'|) / g t * gateSum p (g t) (fun y a => lam y a t) := by
          simp only [gateSum, Finset.mul_sum]
      _ = 2 * p * gateSum p (g t) (fun y a => lam y a t) * (D + |g'|) / g t := by ring

/-- W6 (gate) along a path: `|χ̇| ≤ ‖ϑ′‖_∞ p (D + |ġ|)/g`. -/
theorem abs_deriv_gate_le {p : ℕ} (hp : 1 ≤ p) (lam : ι → d → ℝ → ℝ) (lam' : ι → d → ℝ)
    (g : ℝ → ℝ) (g' : ℝ) (t : ℝ) (hg : 0 < g t)
    (hlam : ∀ y a, HasDerivAt (lam y a) (lam' y a) t) (hgd : HasDerivAt g g' t)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ y a a', a ≠ a' → |lam' y a - lam' y a'| ≤ D)
    (ϑ : ℝ → ℝ) (Cϑ : ℝ) (hϑd : Differentiable ℝ ϑ) (hϑb : ∀ s, |deriv ϑ s| ≤ Cϑ)
    (hϑz : ∀ s, 1 / 2 < s → deriv ϑ s = 0) :
    |deriv (fun s => ϑ (gateSum p (g s) (fun y a => lam y a s))) t| ≤
      Cϑ * p * (D + |g'|) / g t := by
  obtain ⟨S', hS, hb⟩ := abs_deriv_gateSum_le hp lam lam' g g' t hg hlam hgd D hD
  have hd : deriv (fun s => ϑ (gateSum p (g s) (fun y a => lam y a s))) t =
      deriv ϑ (gateSum p (g t) (fun y a => lam y a t)) * S' :=
    (HasDerivAt.comp t (hϑd _).hasDerivAt hS).deriv
  rw [hd, abs_mul]
  have hC : 0 ≤ Cϑ := (abs_nonneg _).trans (hϑb 0)
  have hDg : 0 ≤ D + |g'| := add_nonneg hD0 (abs_nonneg _)
  rcases lt_or_ge (1 / 2 : ℝ) (gateSum p (g t) (fun y a => lam y a t)) with h | h
  · rw [hϑz _ h, abs_zero, zero_mul]
    exact div_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg p)) hDg) hg.le
  · calc |deriv ϑ (gateSum p (g t) (fun y a => lam y a t))| * |S'|
        ≤ Cϑ * (2 * p * gateSum p (g t) (fun y a => lam y a t) * (D + |g'|) / g t) :=
          mul_le_mul (hϑb _) hb (abs_nonneg _) hC
      _ ≤ Cϑ * (2 * p * (1 / 2) * (D + |g'|) / g t) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          refine div_le_div_of_nonneg_right ?_ hg.le
          refine mul_le_mul_of_nonneg_right ?_ hDg
          exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = Cϑ * p * (D + |g'|) / g t := by ring

/-! ### Non-degenerate instances -/

/-- A smooth cutoff: `1` on `(−∞, 1/4]`, `0` on `[1/2, ∞)`. -/
noncomputable def cutoff (s : ℝ) : ℝ := Real.smoothTransition (2 - 4 * s)

theorem cutoff_contDiff : ContDiff ℝ 1 cutoff :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem cutoff_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : cutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_zero {s : ℝ} (hs : 1 / 2 ≤ s) : cutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The hypotheses on `ϑ` in `I1Gate.gap_of_gate_pos`, `I1Gate.gate_eq_one` and `abs_deriv_gate_le`
hold together for a cutoff that is not constant. -/
theorem exists_cutoff : ∃ (ϑ : ℝ → ℝ) (Cϑ : ℝ), Differentiable ℝ ϑ ∧ (∀ s, |deriv ϑ s| ≤ Cϑ) ∧
    (∀ s, 1 / 2 < s → deriv ϑ s = 0) ∧ (∀ s, s ≤ 1 / 4 → ϑ s = 1) ∧
    (∀ s, 1 / 2 ≤ s → ϑ s = 0) := by
  have hd0 : ∀ s : ℝ, 1 / 2 < s → deriv cutoff s = 0 := by
    intro s hs
    have h : cutoff =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using cutoff_eq_zero (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  have hd1 : ∀ s : ℝ, s < 1 / 4 → deriv cutoff s = 0 := by
    intro s hs
    have h : cutoff =ᶠ[nhds s] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr using cutoff_eq_one (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    cutoff_contDiff.continuous_deriv_one.continuousOn
  refine ⟨cutoff, max C 0, cutoff_contDiff.differentiable one_ne_zero, ?_, hd0,
    fun s hs => cutoff_eq_one hs, fun s hs => cutoff_eq_zero hs⟩
  intro s
  by_cases h1 : s < 1 / 4
  · rw [hd1 s h1, abs_zero]
    exact le_max_right _ _
  by_cases h2 : 1 / 2 < s
  · rw [hd0 s h2, abs_zero]
    exact le_max_right _ _
  · exact (hC s ⟨not_lt.1 h1, not_lt.1 h2⟩).trans (le_max_left _ _)

/-- One block with the two levels `0, s` and the constant threshold `g = 1`: at `s = 2`, `p = 1`
the gate sum is `2/5`, inside the transition region `(1/4, 1/2)` of the cutoff. -/
example : gateSum (ι := Fin 1) (d := Fin 2) 1 1 (fun _ a => ((a : ℕ) : ℝ) * 2) = 2 / 5 := by
  rw [gateSum_one_two]
  norm_num [fp]

/-- The hypotheses of `abs_deriv_gate_le` hold on that path (`D = 1`, `ġ = 0`) with the cutoff of
`exists_cutoff`; the conclusion reads `|χ̇(2)| ≤ C_ϑ`. -/
example : ∃ (ϑ : ℝ → ℝ) (Cϑ : ℝ), (∀ s, s ≤ 1 / 4 → ϑ s = 1) ∧ (∀ s, 1 / 2 ≤ s → ϑ s = 0) ∧
    |deriv (fun s : ℝ =>
      ϑ (gateSum (ι := Fin 1) (d := Fin 2) 1 1 (fun _ a => ((a : ℕ) : ℝ) * s))) 2| ≤ Cϑ := by
  obtain ⟨ϑ, C, hd, hb, hz, h1, h0⟩ := exists_cutoff
  refine ⟨ϑ, C, h1, h0, ?_⟩
  have h := abs_deriv_gate_le (ι := Fin 1) (d := Fin 2) (p := 1) le_rfl
    (fun _ a s => ((a : ℕ) : ℝ) * s) (fun _ a => ((a : ℕ) : ℝ)) (fun _ => 1) 0 2 one_pos
    (fun _ a => by simpa using (hasDerivAt_id (2 : ℝ)).const_mul ((a : ℕ) : ℝ))
    (hasDerivAt_const 2 1) 1 zero_le_one
    (fun _ a a' _ => by fin_cases a <;> fin_cases a' <;> simp) ϑ C hd hb hz
  simpa using h

end I1GateDer
