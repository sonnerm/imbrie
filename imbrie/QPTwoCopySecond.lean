import imbrie.PZFourier

/-!
# QPTwoCopySecond: two-copy second-divided-difference shell modulus

This file adds only new declarations and uses the ORIGINAL cutoff, Fourier
kernel, confluent divided difference and Schur map from `imbrie.PZFourier`.

The target is the previously missing `m = 2` matrix modulus identified in
`QPS2Shell.lean` and `QP_S2J_log.md`, section 8(3). The theorem uses differences
between the two copies, quotienting an independent scalar shift at each energy
corner. Its energy cost is `c3 * δ⁻⁴`; the numerator cost is `(c2/2) * δ⁻³`.
It does not by itself construct the complete record-level `PassMod.shell` field.
-/
noncomputable section
open MeasureTheory
namespace PZ
open ImbrieModel.Birth.Stage

/-- Third absolute moment of the exact source Fourier kernel. Its integrability
is already `kχ_moment_integrable χ 3`; no new analytic hypothesis is introduced. -/
def c3 (χ : Cutoff) : ℝ := ∫ t : ℝ, |t| ^ 3 * ‖kχ χ t‖
theorem c3_nonneg (χ : Cutoff) : 0 ≤ c3 χ := integral_nonneg fun _ => by positivity
end PZ


noncomputable section
open Complex
open scoped Matrix.Norms.L2Operator
namespace TD
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exact Bochner representation behind the Fourier criterion, with
integrability exported for use in two-copy differences. -/
theorem schur_integral_rep {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (a : Ω → ℂ) (ψ : Ω → ℝ → ℂ) (φ : ℝ → ℂ) (e : n → ℝ)
    (X : Matrix n n ℂ)
    (hint : ∀ x, Integrable (fun ω => a ω * ψ ω x) ρ)
    (hrep : ∀ x, φ x = ∫ ω, a ω * ψ ω x ∂ρ) :
    Integrable (fun ω => a ω • schur e (ψ ω) X) ρ ∧
      schur e φ X = ∫ ω, a ω • schur e (ψ ω) X ∂ρ := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  set F : Ω → Matrix n n ℂ := fun ω => a ω • schur e (ψ ω) X with hFdef
  set G : n → n → Ω → Matrix n n ℂ := fun i j ω =>
    (a ω * ψ ω (e i - e j) * X i j) • Matrix.single i j (1 : ℂ) with hGdef
  have hGint : ∀ i j, Integrable (G i j) ρ := fun i j =>
    ((hint _).mul_const _).smul_const _
  have hF : F = fun ω => ∑ i, ∑ j, G i j ω := by
    funext ω
    ext i j
    simp [F, G, schur, Matrix.sum_apply, Matrix.single_apply, mul_assoc, ite_and]
  have hFint : Integrable F ρ := by
    rw [hF]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hGint i j
  have hS : schur e φ X = ∫ ω, F ω ∂ρ := by
    rw [hF, integral_finsetSum (f := fun i ω => ∑ j, G i j ω) _
      fun i _ => integrable_finsetSum _ fun j _ => hGint i j]
    have hGj : ∀ i, ∫ ω, ∑ j, G i j ω ∂ρ = ∑ j, ∫ ω, G i j ω ∂ρ := fun i =>
      integral_finsetSum (f := fun j ω => G i j ω) _ fun j _ => hGint i j
    simp_rw [hGj, hGdef, integral_smul_const, integral_mul_const, ← hrep]
    ext i j
    simp [schur, Matrix.sum_apply, Matrix.single_apply, ite_and]
  exact ⟨hFint, hS⟩

end TD



noncomputable section
open Matrix

namespace TwoCopyShell
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem phase_sub_le (t x y : ℝ) :
    ‖cexp (I * t * x) - cexp (I * t * y)‖ ≤ |t| * |x - y| := by
  have he : cexp (I * t * x) - cexp (I * t * y) =
      (cexp (I * ((t * (x - y) : ℝ) : ℂ)) - 1) * cexp (I * t * y) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, TD.norm_cexp_I, mul_one]
  simpa only [Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (x - y)))

theorem phase_diagonal_norm_le (e : n → ℝ) (t : ℝ) :
    ‖diagonal (fun u => cexp (I * t * e u))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u => (TD.norm_cexp_I t (e u)).le

theorem phase_diagonal_sub_norm_le (e e' : n → ℝ) (t : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (he : ∀ u, |e' u - e u| ≤ M) :
    ‖diagonal (fun u => cexp (I * t * e' u)) -
      diagonal (fun u => cexp (I * t * e u))‖ ≤ |t| * M := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) hM)).mpr fun u => ?_
  exact (phase_sub_le t (e' u) (e u)).trans
    (mul_le_mul_of_nonneg_left (he u) (abs_nonneg _))

theorem conjugation_difference_le (U V Y : Matrix n n ℂ)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖V * Y * Vᴴ - U * Y * Uᴴ‖ ≤ 2 * ‖V - U‖ * ‖Y‖ := by
  have heq : V * Y * Vᴴ - U * Y * Uᴴ =
      (V - U) * Y * Vᴴ + U * Y * (Vᴴ - Uᴴ) := by
    noncomm_ring
  rw [heq]
  have h1 : ‖(V - U) * Y * Vᴴ‖ ≤ ‖V - U‖ * ‖Y‖ := by
    calc
      _ ≤ (‖V - U‖ * ‖Y‖) * ‖Vᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (‖V - U‖ * ‖Y‖) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := mul_one _
  have h2 : ‖U * Y * (Vᴴ - Uᴴ)‖ ≤ ‖V - U‖ * ‖Y‖ := by
    calc
      _ ≤ (‖U‖ * ‖Y‖) * ‖Vᴴ - Uᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖U‖ * ‖Y‖) * ‖V - U‖ := by
        rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
      _ ≤ (1 * ‖Y‖) * ‖V - U‖ := by gcongr
      _ = _ := by ring
  exact (norm_add_le _ _).trans (by nlinarith)

omit [Fintype n] [DecidableEq n] in
theorem schur_exp_shift (e : n → ℝ) (c t : ℝ) (Y : Matrix n n ℂ) :
    TD.schur (fun u => e u - c) (fun x => cexp (I * t * x)) Y =
      TD.schur e (fun x => cexp (I * t * x)) Y := by
  ext u v
  simp only [TD.schur, Matrix.of_apply]
  rw [show (e u - c) - (e v - c) = e u - e v by ring]

/-- The Fourier conjugations compare the two copies after removing any common
scalar energy shift. The estimate is independent of matrix dimension. -/
theorem schur_exp_sub_le (e e' : n → ℝ) (Y : Matrix n n ℂ) (t : ℝ)
    {M c : ℝ} (hM : 0 ≤ M) (he : ∀ u, |e' u - e u - c| ≤ M) :
    ‖TD.schur e' (fun x => cexp (I * t * x)) Y -
      TD.schur e (fun x => cexp (I * t * x)) Y‖ ≤ 2 * |t| * M * ‖Y‖ := by
  rw [← schur_exp_shift e' c t Y]
  rw [TD.schur_exp_eq, TD.schur_exp_eq]
  have hclose : ∀ u, |(e' u - c) - e u| ≤ M := by
    intro u
    rw [show (e' u - c) - e u = e' u - e u - c by ring]
    exact he u
  have hd := phase_diagonal_sub_norm_le e (fun u => e' u - c) t hM hclose
  have hb := conjugation_difference_le
    (diagonal (fun u => cexp (I * t * e u)))
    (diagonal (fun u => cexp (I * t * ((e' u - c : ℝ) : ℂ)))) Y
    (phase_diagonal_norm_le e t) (phase_diagonal_norm_le (fun u => e' u - c) t)
  refine hb.trans ?_
  calc
    _ ≤ 2 * (|t| * M) * ‖Y‖ := by gcongr
    _ = _ := by ring

/-- The exact Bochner representation, including integrability of the
matrix-valued integrand. This is proved by finite matrix units. -/
theorem fourier_rep_schur (e : n → ℝ) (φ : ℝ → ℂ) (k : ℝ → ℂ)
    (hk : Integrable k) (hφ : ∀ x, φ x = ∫ t, k t * cexp (I * t * x))
    (Y : Matrix n n ℂ) :
    Integrable (fun t => k t • TD.schur e (fun x => cexp (I * t * x)) Y) ∧
      TD.schur e φ Y = ∫ t, k t • TD.schur e (fun x => cexp (I * t * x)) Y := by
  exact TD.schur_integral_rep volume k (fun t x => cexp (I * t * x)) φ e Y
    (fun x => hk.mul_bdd (by fun_prop)
      (Filter.Eventually.of_forall fun t => (TD.norm_cexp_I t x).le)) hφ

/-- Two-copy Fourier multiplier estimate. The kernel's first absolute moment
controls a change of energies modulo an arbitrary common scalar shift. -/
theorem schur_fourier_sub_le (e e' : n → ℝ) (φ : ℝ → ℂ) (k : ℝ → ℂ)
    (hk : Integrable k) (hk1 : Integrable (fun t : ℝ => |t| * ‖k t‖))
    (hφ : ∀ x, φ x = ∫ t, k t * cexp (I * t * x))
    (Y : Matrix n n ℂ) {M c : ℝ} (hM : 0 ≤ M)
    (he : ∀ u, |e' u - e u - c| ≤ M) :
    ‖TD.schur e' φ Y - TD.schur e φ Y‖ ≤
      2 * (∫ t, |t| * ‖k t‖) * M * ‖Y‖ := by
  obtain ⟨hf, hrep⟩ := fourier_rep_schur e φ k hk hφ Y
  obtain ⟨hf', hrep'⟩ := fourier_rep_schur e' φ k hk hφ Y
  rw [hrep', hrep, ← integral_sub hf' hf]
  have hdom := hk1.const_mul (2 * M * ‖Y‖)
  have hb : ‖∫ t, k t • TD.schur e' (fun x => cexp (I * t * x)) Y -
      k t • TD.schur e (fun x => cexp (I * t * x)) Y‖ ≤
      ∫ t, (2 * M * ‖Y‖) * (|t| * ‖k t‖) := by
    apply norm_integral_le_of_norm_le hdom
    exact Filter.Eventually.of_forall fun t => by
      rw [← smul_sub, norm_smul]
      calc
        _ ≤ ‖k t‖ * (2 * |t| * M * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (schur_exp_sub_le e e' Y t hM he) (norm_nonneg _)
        _ = _ := by ring
  rw [integral_const_mul] at hb
  convert hb using 1
  ring

end TwoCopyShell


/-! The second divided-difference simplex identity and its two-copy modulus.
All matrices carry the L2 operator norm. Scalar shifts are quotiented separately
at each of the three energy corners.
-/
noncomputable section
open scoped Classical

namespace TwoCopyShell
open ImbrieModel.Birth.Stage ImbrieModel.RecordStage
variable {n : Type*} [Fintype n] [DecidableEq n]

def simplexEnergy (g₂ g₁ g₀ : n → ℝ) (α β : ℝ) (u : n) : ℝ :=
  g₁ u + α * (g₀ u - g₁ u) + α * β * (g₂ u - g₀ u)

def secondSchur (f : ℝ → ℝ) (g₂ g₁ g₀ : n → ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => (second f (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v

/-- Entrywise continuous energies give an operator-norm continuous Schur map
in finite dimension. The proof uses finite sums of fixed matrix units, so no
entrywise norm is silently substituted for the operator norm. -/
theorem continuous_schur {Ω : Type*} [TopologicalSpace Ω]
    (e : Ω → n → ℝ) (he : ∀ u, Continuous fun p => e p u)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (Y : Matrix n n ℂ) :
    Continuous fun p => TD.schur (e p) φ Y := by
  have hrep : (fun p => TD.schur (e p) φ Y) =
      fun p => ∑ u, ∑ v, (φ (e p u - e p v) * Y u v) • Matrix.single u v (1 : ℂ) := by
    funext p
    ext u v
    simp [TD.schur, Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hrep]
  exact continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    ((hφ.comp ((he u).sub (he v))).mul continuous_const).smul continuous_const

/-- Matrix Hermite–Genocchi identity, retaining the exact source confluent
`second` definition including all repeated-node cases. -/
theorem second_schur_integral (f : ℝ → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (g₂ g₁ g₀ : n → ℝ) (Y : Matrix n n ℂ) :
    secondSchur f g₂ g₁ g₀ Y =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1,
        α • TD.schur (simplexEnergy g₂ g₁ g₀ α β)
          (fun x => ((deriv (deriv f) x : ℝ) : ℂ)) Y := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have h2s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1s).2
  set F : ℝ → ℝ → Matrix n n ℂ := fun α β =>
    α • TD.schur (fun u => g₁ u + α * (g₀ u - g₁ u) + α * β * (g₂ u - g₀ u))
      (fun x => ((deriv (deriv f) x : ℝ) : ℂ)) Y with hFdef
  set G : n → n → ℝ → ℝ → Matrix n n ℂ := fun u v α β =>
    (((α * deriv (deriv f) ((g₁ u - g₁ v) + α * ((g₀ u - g₀ v) - (g₁ u - g₁ v)) +
      α * β * ((g₂ u - g₂ v) - (g₀ u - g₀ v))) : ℝ) : ℂ) * Y u v) •
      Matrix.single u v (1 : ℂ) with hGdef
  have hGc2 : ∀ u v, Continuous (fun p : ℝ × ℝ => G u v p.1 p.2) := fun u v => by
    dsimp [G]
    exact ((ofRealCLM.continuous.comp (continuous_fst.mul (h2s.continuous.comp (by fun_prop)))).mul
      continuous_const).smul continuous_const
  have hFG : ∀ α β, F α β = ∑ u, ∑ v, G u v α β := by
    intro α β; ext u v
    simp only [F, G, TD.schur, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, Complex.real_smul, smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one]
    have he : g₁ u + α * (g₀ u - g₁ u) + α * β * (g₂ u - g₀ u) -
        (g₁ v + α * (g₀ v - g₁ v) + α * β * (g₂ v - g₀ v)) =
        (g₁ u - g₁ v) + α * ((g₀ u - g₀ v) - (g₁ u - g₁ v)) +
          α * β * ((g₂ u - g₂ v) - (g₀ u - g₀ v)) := by ring
    rw [he]
    push_cast; ring
  have hS2 : Matrix.of (fun u v =>
      (second f (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v) =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α β := by
    have hinter : ∀ α, (∫ β in (0 : ℝ)..1, F α β) =
        ∑ u, ∑ v, ∫ β in (0 : ℝ)..1, G u v α β := by
      intro α
      have hGβ : ∀ u v, Continuous (G u v α) := fun u v =>
        (hGc2 u v).comp (by fun_prop : Continuous fun β : ℝ => (α, β))
      simp_rw [hFG α]
      rw [intervalIntegral.integral_finsetSum (fun u _ =>
        Continuous.intervalIntegrable (continuous_finsetSum _ fun v _ => hGβ u v) _ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact intervalIntegral.integral_finsetSum fun v _ => (hGβ u v).intervalIntegrable _ _
    simp_rw [hinter]
    rw [intervalIntegral.integral_finsetSum (fun u _ =>
      Continuous.intervalIntegrable (continuous_finsetSum _ fun v _ =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hGc2 u v) 0 1) _ _)]
    have hrow : ∀ u, (∫ α in (0 : ℝ)..1, ∑ v, ∫ β in (0 : ℝ)..1, G u v α β) =
        ∑ v, ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, G u v α β := fun u =>
      intervalIntegral.integral_finsetSum fun v _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hGc2 u v) 0 1).intervalIntegrable _ _
    simp_rw [hrow, hGdef, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, ite_and]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte, mul_one, PZ.second_integral f hs]
    simp_rw [intervalIntegral.integral_ofReal]
  exact hS2

omit [Fintype n] [DecidableEq n] in
/-- The convex-combination energy has the same uniform error bound as its
three corners; scalar shifts combine into one scalar and cancel in every gap. -/
theorem simplexEnergy_motion (g₂ g₁ g₀ g₂' g₁' g₀' : n → ℝ)
    {M c₂ c₁ c₀ α β : ℝ} (_hM : 0 ≤ M)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : ∀ u, |g₂' u - g₂ u - c₂| ≤ M)
    (h₁ : ∀ u, |g₁' u - g₁ u - c₁| ≤ M)
    (h₀ : ∀ u, |g₀' u - g₀ u - c₀| ≤ M) (u : n) :
    |simplexEnergy g₂' g₁' g₀' α β u - simplexEnergy g₂ g₁ g₀ α β u -
      (c₁ + α * (c₀ - c₁) + α * β * (c₂ - c₀))| ≤ M := by
  have hp₁ : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hp₀ : 0 ≤ α * (1 - β) := mul_nonneg hα.1 (sub_nonneg.mpr hβ.2)
  have hp₂ : 0 ≤ α * β := mul_nonneg hα.1 hβ.1
  have heq : simplexEnergy g₂' g₁' g₀' α β u - simplexEnergy g₂ g₁ g₀ α β u -
      (c₁ + α * (c₀ - c₁) + α * β * (c₂ - c₀)) =
      (1 - α) * (g₁' u - g₁ u - c₁) +
        α * (1 - β) * (g₀' u - g₀ u - c₀) + α * β * (g₂' u - g₂ u - c₂) := by
    unfold simplexEnergy
    ring
  rw [heq]
  calc
    _ ≤ |(1 - α) * (g₁' u - g₁ u - c₁)| +
        |α * (1 - β) * (g₀' u - g₀ u - c₀)| + |α * β * (g₂' u - g₂ u - c₂)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (1 - α) * |g₁' u - g₁ u - c₁| +
        α * (1 - β) * |g₀' u - g₀ u - c₀| + α * β * |g₂' u - g₂ u - c₂| := by
      simp only [abs_mul, abs_of_nonneg hp₁, abs_of_nonneg hα.1,
        abs_of_nonneg (sub_nonneg.mpr hβ.2), abs_of_nonneg hβ.1]
    _ ≤ (1 - α) * M + α * (1 - β) * M + α * β * M := by
      gcongr
      · exact h₁ u
      · exact h₀ u
      · exact h₂ u
    _ = M := by ring


/-- The three-corner modulus is the average of the modulus of a single
energy Schur map. The factor `1/2` is the exact simplex mass. -/
theorem second_schur_energy_sub_le (f : ℝ → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (g₂ g₁ g₀ g₂' g₁' g₀' : n → ℝ) (Y : Matrix n n ℂ)
    {M c₂ c₁ c₀ C : ℝ} (hM : 0 ≤ M)
    (h₂ : ∀ u, |g₂' u - g₂ u - c₂| ≤ M)
    (h₁ : ∀ u, |g₁' u - g₁ u - c₁| ≤ M)
    (h₀ : ∀ u, |g₀' u - g₀ u - c₀| ≤ M)
    (hLip : ∀ (e e' : n → ℝ) (c : ℝ), (∀ u, |e' u - e u - c| ≤ M) →
      ‖TD.schur e' (fun x => ((deriv (deriv f) x : ℝ) : ℂ)) Y -
        TD.schur e (fun x => ((deriv (deriv f) x : ℝ) : ℂ)) Y‖ ≤ C) :
    ‖secondSchur f g₂' g₁' g₀' Y - secondSchur f g₂ g₁ g₀ Y‖ ≤ C / 2 := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have h1s : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hs).2
  have h2s : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1s).2
  let φ : ℝ → ℂ := fun x => ((deriv (deriv f) x : ℝ) : ℂ)
  have hφ : Continuous φ := ofRealCLM.continuous.comp h2s.continuous
  let F : ℝ → ℝ → Matrix n n ℂ := fun α β =>
    α • TD.schur (simplexEnergy g₂ g₁ g₀ α β) φ Y
  let F' : ℝ → ℝ → Matrix n n ℂ := fun α β =>
    α • TD.schur (simplexEnergy g₂' g₁' g₀' α β) φ Y
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    apply continuous_fst.smul
    exact continuous_schur _ (fun u => by unfold simplexEnergy; fun_prop) φ hφ Y
  have hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) := by
    apply continuous_fst.smul
    exact continuous_schur _ (fun u => by unfold simplexEnergy; fun_prop) φ hφ Y
  have hFi (α : ℝ) : IntervalIntegrable (F α) volume 0 1 :=
    (hFc.comp (by fun_prop : Continuous fun β : ℝ => (α, β))).intervalIntegrable _ _
  have hF'i (α : ℝ) : IntervalIntegrable (F' α) volume 0 1 :=
    (hF'c.comp (by fun_prop : Continuous fun β : ℝ => (α, β))).intervalIntegrable _ _
  have hFii : IntervalIntegrable (fun α => ∫ β in (0 : ℝ)..1, F α β) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 1).intervalIntegrable _ _
  have hF'ii : IntervalIntegrable (fun α => ∫ β in (0 : ℝ)..1, F' α β) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF'c 0 1).intervalIntegrable _ _
  have hrep : secondSchur f g₂' g₁' g₀' Y - secondSchur f g₂ g₁ g₀ Y =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F' α β - F α β := by
    rw [second_schur_integral f hs, second_schur_integral f hs]
    change (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F' α β) -
      (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, F α β) = _
    rw [← intervalIntegral.integral_sub hF'ii hFii]
    congr 1
    funext α
    exact (intervalIntegral.integral_sub (hF'i α) (hFi α)).symm
  rw [hrep]
  have hinner : ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      ‖∫ β in (0 : ℝ)..1, F' α β - F α β‖ ≤ α * C := by
    intro α hα
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := α * C)
      (f := fun β => F' α β - F α β) fun β hβ => by
        rw [Set.uIoc_of_le zero_le_one] at hβ
        change ‖α • TD.schur _ φ Y - α • TD.schur _ φ Y‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα.1.le]
        apply mul_le_mul_of_nonneg_left _ hα.1.le
        exact hLip _ _ (c₁ + α * (c₀ - c₁) + α * β * (c₂ - c₀))
          (simplexEnergy_motion g₂ g₁ g₀ g₂' g₁' g₀' hM
            ⟨hα.1.le, hα.2⟩ ⟨hβ.1.le, hβ.2⟩ h₂ h₁ h₀)
    simpa using hb
  have houter := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun α => ∫ β in (0 : ℝ)..1, F' α β - F α β) zero_le_one
    (Filter.Eventually.of_forall fun α hα => hinner α hα)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
  have hint : ∫ α in (0 : ℝ)..1, α * C = C / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 2) α α := by
      intro α _
      exact (((hasDerivAt_id α).pow 2).div_const 2).congr_deriv (by dsimp only [id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    ring
  exact houter.trans_eq hint

end TwoCopyShell




/-! A complete two-copy modulus for the source's confluent second divided
 difference. The moment constant is the actual Fourier kernel's third moment,
 proved finite in KernelCore; it is not a new analytic assumption. -/
noncomputable section
open scoped Classical

namespace TwoCopyShell
open ImbrieModel.Birth.Stage ImbrieModel.RecordStage
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The third Fourier moment controls transport of the second derivative
Schur map, with the common scalar energy shift removed exactly. -/
theorem schur_ddf1_sub_le (χ : Cutoff) (e e' : n → ℝ) (Y : Matrix n n ℂ)
    {M c : ℝ} (hM : 0 ≤ M) (he : ∀ u, |e' u - e u - c| ≤ M) :
    ‖TD.schur e' (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ)) Y -
      TD.schur e (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ)) Y‖ ≤
      2 * PZ.c3 χ * M * ‖Y‖ := by
  have hk1 : Integrable (fun t : ℝ => |t| * ‖-((t : ℂ) ^ 2) * PZ.kχ χ t‖) := by
    convert PZ.kχ_moment_integrable χ 3 using 1
    funext t
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hmoment : (∫ t : ℝ, |t| * ‖-((t : ℂ) ^ 2) * PZ.kχ χ t‖) = PZ.c3 χ := by
    unfold PZ.c3
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      ring
  have h := schur_fourier_sub_le e e'
    (fun x => ((deriv (deriv (χ.fδ 1)) x : ℝ) : ℂ))
    (fun t : ℝ => -((t : ℂ) ^ 2) * PZ.kχ χ t)
    (PZ.kχ2_integrable χ) hk1 (PZ.rep2 χ) Y hM he
  rwa [hmoment] at h

omit [Fintype n] [DecidableEq n] in
/-- Numerator variation is linear. -/
theorem secondSchur_sub (f : ℝ → ℝ) (g₂ g₁ g₀ : n → ℝ) (Y Y' : Matrix n n ℂ) :
    secondSchur f g₂ g₁ g₀ (Y' - Y) =
      secondSchur f g₂ g₁ g₀ Y' - secondSchur f g₂ g₁ g₀ Y := by
  ext u v
  simp only [secondSchur, Matrix.of_apply, Matrix.sub_apply]
  ring

/-- Two-copy second-divided-difference bound at the unit window. Its energy
constant is exactly `c3`: the factor 2 from conjugation cancels the simplex
mass 1/2. Independent scalar shifts are permitted at the three corners. -/
theorem schur2_unit_two (χ : Cutoff)
    (g₂ g₁ g₀ g₂' g₁' g₀' : n → ℝ) (Y Y' : Matrix n n ℂ)
    {M c₂ c₁ c₀ : ℝ} (hM : 0 ≤ M)
    (h₂ : ∀ u, |g₂' u - g₂ u - c₂| ≤ M)
    (h₁ : ∀ u, |g₁' u - g₁ u - c₁| ≤ M)
    (h₀ : ∀ u, |g₀' u - g₀ u - c₀| ≤ M) :
    ‖secondSchur (χ.fδ 1) g₂' g₁' g₀' Y' - secondSchur (χ.fδ 1) g₂ g₁ g₀ Y‖ ≤
      (PZ.c2 χ / 2) * ‖Y' - Y‖ + PZ.c3 χ * M * ‖Y‖ := by
  have hnum : ‖secondSchur (χ.fδ 1) g₂' g₁' g₀' (Y' - Y)‖ ≤
      (PZ.c2 χ / 2) * ‖Y' - Y‖ := by
    simpa only [secondSchur, inv_one, one_pow, mul_one] using
      PZ.schur2_bound χ (by norm_num : (0 : ℝ) < 1) g₂' g₁' g₀' (Y' - Y)
  have hene : ‖secondSchur (χ.fδ 1) g₂' g₁' g₀' Y - secondSchur (χ.fδ 1) g₂ g₁ g₀ Y‖ ≤
      PZ.c3 χ * M * ‖Y‖ := by
    have h := second_schur_energy_sub_le (χ.fδ 1) (ImbrieModel.AE.Kernel.unit_smooth χ)
      g₂ g₁ g₀ g₂' g₁' g₀' Y hM h₂ h₁ h₀
      (fun e e' c he => schur_ddf1_sub_le χ e e' Y hM he)
    convert h using 1
    ring
  have heq : secondSchur (χ.fδ 1) g₂' g₁' g₀' Y' - secondSchur (χ.fδ 1) g₂ g₁ g₀ Y =
      secondSchur (χ.fδ 1) g₂' g₁' g₀' (Y' - Y) +
        (secondSchur (χ.fδ 1) g₂' g₁' g₀' Y - secondSchur (χ.fδ 1) g₂ g₁ g₀ Y) := by
    rw [secondSchur_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hnum hene)

omit [Fintype n] [DecidableEq n] in
/-- Exact scaling of the matrix second divided difference. -/
theorem secondSchur_scale (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ)
    (g₂ g₁ g₀ : n → ℝ) (Y : Matrix n n ℂ) :
    secondSchur (χ.fδ δ) g₂ g₁ g₀ Y =
      ((δ⁻¹) ^ 3 : ℝ) • secondSchur (χ.fδ 1)
        (fun u => g₂ u / δ) (fun u => g₁ u / δ) (fun u => g₀ u / δ) Y := by
  ext u v
  simp only [secondSchur, Matrix.of_apply, Matrix.smul_apply, PZ.second_fδ χ hδ,
    Complex.real_smul, sub_div]
  push_cast
  ring

/-- **The missing two-connector shell matrix modulus** (`m = 2`). This theorem
uses the exact source `RecordStage.second` and source cutoff, and supplies the
energy power `δ⁻⁴` in addition to the existing numerator power `δ⁻³`.
All constants are independent of the matrix dimension. -/
theorem schur2_two (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ)
    (g₂ g₁ g₀ g₂' g₁' g₀' : n → ℝ) (Y Y' : Matrix n n ℂ)
    {M c₂ c₁ c₀ : ℝ} (hM : 0 ≤ M)
    (h₂ : ∀ u, |g₂' u - g₂ u - c₂| ≤ M)
    (h₁ : ∀ u, |g₁' u - g₁ u - c₁| ≤ M)
    (h₀ : ∀ u, |g₀' u - g₀ u - c₀| ≤ M) :
    ‖Matrix.of (fun u v =>
        (second (χ.fδ δ) (g₂' u - g₂' v) (g₁' u - g₁' v) (g₀' u - g₀' v) : ℂ) * Y' u v) -
      Matrix.of (fun u v =>
        (second (χ.fδ δ) (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v)‖ ≤
      (PZ.c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y' - Y‖ + PZ.c3 χ * (δ⁻¹) ^ 4 * M * ‖Y‖ := by
  have hscale (g g' : n → ℝ) (c : ℝ) (hg : ∀ u, |g' u - g u - c| ≤ M) :
      ∀ u, |g' u / δ - g u / δ - c / δ| ≤ M / δ := by
    intro u
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (hg u) hδ.le
  have h := schur2_unit_two χ
    (fun u => g₂ u / δ) (fun u => g₁ u / δ) (fun u => g₀ u / δ)
    (fun u => g₂' u / δ) (fun u => g₁' u / δ) (fun u => g₀' u / δ) Y Y'
    (div_nonneg hM hδ.le) (hscale g₂ g₂' c₂ h₂)
    (hscale g₁ g₁' c₁ h₁) (hscale g₀ g₀' c₀ h₀)
  change ‖secondSchur (χ.fδ δ) g₂' g₁' g₀' Y' - secondSchur (χ.fδ δ) g₂ g₁ g₀ Y‖ ≤ _
  rw [secondSchur_scale χ hδ, secondSchur_scale χ hδ, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 3)]
  calc
    _ ≤ (δ⁻¹) ^ 3 * ((PZ.c2 χ / 2) * ‖Y' - Y‖ + PZ.c3 χ * (M / δ) * ‖Y‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring


/-- Linear energy-column form for the pass invariant. It permits a distinct
bound at each corner and therefore can be distributed over the existing
source-column sums. -/
theorem schur2_two_columns (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ)
    (g₂ g₁ g₀ g₂' g₁' g₀' : n → ℝ) (Y Y' : Matrix n n ℂ)
    {e₂ e₁ e₀ c₂ c₁ c₀ : ℝ} (he₂ : 0 ≤ e₂) (he₁ : 0 ≤ e₁) (he₀ : 0 ≤ e₀)
    (h₂ : ∀ u, |g₂' u - g₂ u - c₂| ≤ e₂)
    (h₁ : ∀ u, |g₁' u - g₁ u - c₁| ≤ e₁)
    (h₀ : ∀ u, |g₀' u - g₀ u - c₀| ≤ e₀) :
    ‖Matrix.of (fun u v =>
        (second (χ.fδ δ) (g₂' u - g₂' v) (g₁' u - g₁' v) (g₀' u - g₀' v) : ℂ) * Y' u v) -
      Matrix.of (fun u v =>
        (second (χ.fδ δ) (g₂ u - g₂ v) (g₁ u - g₁ v) (g₀ u - g₀ v) : ℂ) * Y u v)‖ ≤
      (PZ.c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y' - Y‖ +
        PZ.c3 χ * (δ⁻¹) ^ 4 * (e₂ + e₁ + e₀) * ‖Y‖ := by
  exact schur2_two χ hδ g₂ g₁ g₀ g₂' g₁' g₀' Y Y'
    (by positivity) (fun u => (h₂ u).trans (by linarith))
    (fun u => (h₁ u).trans (by linarith)) (fun u => (h₀ u).trans (by linarith))

end TwoCopyShell


