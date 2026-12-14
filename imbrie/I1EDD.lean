import imbrie.TCCompletedMap
import imbrie.I1EKer

/-!
# I1EDD: the divided-difference superoperator of (2.1), frame-free, and its three slopes

Round of 2026-12-07, worker B2 (stage B2-1). Source at the tip: `imbrie/i1_bounds.md` (IB) §2.2
(2.1) l.245–249:
`f^{[m]}(ad E_0, …, ad E_m)V = δ^{−(m+1)}∫k(u)(iu)^m∫_{Δ_m}e^{iuE_σ/δ}Ve^{−iuE_σ/δ}dσ du`,
`E_σ = Σσ_iE_i`; §2.3 the proof of (S2) l.356–358 (`‖f^{[m]}(…)V‖ ≤ δ^{−(m+1)}c_m‖V‖/m!`); §2.4 the proof
of (S3) items (b), (c) l.388–394. LEAN-abs: complex matrices on a finite type with the operator norm.

**The objects.** A simplex `Splx`: a finite measure space `(P, ν)` with barycentric weights
`λ_0, λ_1, λ_2 ≥ 0`, `Σλ_j = 1` (a.e.); the Hermite–Genocchi simplex `Δ_m` with Lebesgue measure is
`I1EShell.splx m` (`m ≤ 2`, volume `1/m!`). `G S E v V = ∫_P e^{ivE_σ}Ve^{−ivE_σ}dν(σ)` (`TC.conj`),
and the superoperator, written with `u = δv`:
`DD K S q δ E V = ∫ k(δv)(iv)^q · G S E v V dv` (IB's (2.1) after `u = δv`).
Nothing in it is an eigenprojector and no commutation of the `E_j` is assumed (the commutation is what
makes (2.1) the divided difference of the joint functional calculus; the bounds do not use it).

**The bounds** (all for Hermitian `E_j`, `δ > 0`, `q ≤ 2`; `vol = ν(P)`):
* `norm_DD_le` ((S2)): `‖DD V‖ ≤ vol·δ^{−(q+1)}c_q‖V‖`;
* `DD_sub` (linear in `V`);
* **`norm_DD_sub_E_le`** (item (b), Duhamel for the conjugations, through `TC.M1_conj`):
  `‖DD_E V − DD_{E'} V‖ ≤ 2·vol·δ^{−(q+2)}c_{q+1}·max_j‖E_j − E'_j‖·‖V‖`;
* **`norm_DD_sub_δ_le`** (item (c), the window "on the function side", through
  `I1EKer.Kern.integral_norm_sub_le'`): `‖DD_b V − DD_a V‖ ≤ vol·|b − a|·min(a,b)^{−(q+2)}k_{q+1}‖V‖`.
-/

set_option autoImplicit false

noncomputable section

namespace I1EDD

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator

/-- A simplex of barycentric weights over (at most) three references (Hermite–Genocchi). -/
structure Splx where
  P : Type
  [mP : MeasurableSpace P]
  ν : Measure P
  [fin : IsFiniteMeasure ν]
  lam : Fin 3 → P → ℝ
  meas : ∀ j, Measurable (lam j)
  nonneg : ∀ᵐ σ ∂ν, ∀ j, 0 ≤ lam j σ
  sum_one : ∀ᵐ σ ∂ν, ∑ j, lam j σ = 1

attribute [instance] Splx.mP Splx.fin

/-- The volume `ν(P)` (`1/m!` for the standard `m`-simplex). -/
def Splx.vol (S : Splx) : ℝ := S.ν.real Set.univ

theorem Splx.vol_nonneg (S : Splx) : 0 ≤ S.vol := measureReal_nonneg

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `Σ_j w_j E_j` for real weights. -/
def comb (E : Fin 3 → Matrix m m ℂ) (w : Fin 3 → ℝ) : Matrix m m ℂ := ∑ j, w j • E j

/-- `E_σ = Σ_j σ_j E_j`. -/
def Eσ (S : Splx) (E : Fin 3 → Matrix m m ℂ) (σ : S.P) : Matrix m m ℂ :=
  comb E fun j => S.lam j σ

omit [Fintype m] [DecidableEq m] in
theorem comb_herm {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (w : Fin 3 → ℝ) :
    (comb E w).IsHermitian := by
  unfold Matrix.IsHermitian comb
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, (hE j).eq]

theorem continuous_exp' : Continuous (NormedSpace.exp : Matrix m m ℂ → Matrix m m ℂ) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

/-- `w ↦ e^{ivE_w}Ve^{−ivE_w}` is continuous (`E_w = Σw_jE_j`). -/
theorem continuous_conj_comb (E : Fin 3 → Matrix m m ℂ) (v : ℝ) (V : Matrix m m ℂ) :
    Continuous fun w : Fin 3 → ℝ => TC.conj v (comb E w) V := by
  have hcomb : Continuous fun w : Fin 3 → ℝ => comb E w :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hU : Continuous fun w : Fin 3 → ℝ => TC.U v (comb E w) :=
    continuous_exp'.comp ((hcomb.const_smul Complex.I).const_smul v)
  exact (hU.mul continuous_const).mul (continuous_star.comp hU)

/-- `v ↦ e^{ivK}Ve^{−ivK}` is continuous. -/
theorem continuous_conj_t (K V : Matrix m m ℂ) : Continuous fun v : ℝ => TC.conj v K V := by
  have hU : Continuous fun v : ℝ => TC.U v K :=
    continuous_exp'.comp (continuous_id.smul continuous_const)
  exact (hU.mul continuous_const).mul (continuous_star.comp hU)

/-! ## The simplex average of the conjugations -/

/-- `G S E v V = ∫_P e^{ivE_σ}Ve^{−ivE_σ}dν(σ)`. -/
def G (S : Splx) (E : Fin 3 → Matrix m m ℂ) (v : ℝ) (V : Matrix m m ℂ) : Matrix m m ℂ :=
  ∫ σ, TC.conj v (Eσ S E σ) V ∂S.ν

theorem aesm_conj (S : Splx) (E : Fin 3 → Matrix m m ℂ) (v : ℝ) (V : Matrix m m ℂ) :
    AEStronglyMeasurable (fun σ => TC.conj v (Eσ S E σ) V) S.ν := by
  have hm : Measurable fun σ => fun j => S.lam j σ := measurable_pi_iff.mpr S.meas
  exact (continuous_conj_comb E v V).comp_aestronglyMeasurable hm.aestronglyMeasurable

theorem norm_conj_Eσ (S : Splx) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (v : ℝ) (V : Matrix m m ℂ) (σ : S.P) : ‖TC.conj v (Eσ S E σ) V‖ = ‖V‖ :=
  TC.norm_conj (comb_herm hE _) v V

theorem integrable_conj (S : Splx) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (v : ℝ) (V : Matrix m m ℂ) : Integrable (fun σ => TC.conj v (Eσ S E σ) V) S.ν :=
  Integrable.of_bound (aesm_conj S E v V) ‖V‖
    (Eventually.of_forall fun σ => (norm_conj_Eσ S hE v V σ).le)

theorem norm_G_le (S : Splx) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (v : ℝ) (V : Matrix m m ℂ) : ‖G S E v V‖ ≤ S.vol * ‖V‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := S.ν)
    (f := fun σ => TC.conj v (Eσ S E σ) V) (C := ‖V‖)
    (Eventually.of_forall fun σ => (norm_conj_Eσ S hE v V σ).le)
  unfold G Splx.vol
  rwa [mul_comm] at h

theorem G_sub (S : Splx) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (v : ℝ)
    (V V' : Matrix m m ℂ) : G S E v V - G S E v V' = G S E v (V - V') := by
  unfold G
  rw [← integral_sub (integrable_conj S hE v V) (integrable_conj S hE v V')]
  congr 1
  ext1 σ
  simp only [TC.conj, mul_sub, sub_mul]

theorem norm_Eσ_sub_le (S : Splx) (E E' : Fin 3 → Matrix m m ℂ) {Δ : ℝ}
    (hΔ : ∀ j, ‖E j - E' j‖ ≤ Δ) :
    ∀ᵐ σ ∂S.ν, ‖Eσ S E σ - Eσ S E' σ‖ ≤ Δ := by
  filter_upwards [S.nonneg, S.sum_one] with σ h0 h1
  unfold Eσ comb
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ j, (S.lam j σ • E j - S.lam j σ • E' j)‖
      ≤ ∑ j, ‖S.lam j σ • E j - S.lam j σ • E' j‖ := norm_sum_le _ _
    _ ≤ ∑ j, S.lam j σ * Δ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h0 j)]
        exact mul_le_mul_of_nonneg_left (hΔ j) (h0 j)
    _ = Δ := by rw [← Finset.sum_mul, h1, one_mul]

theorem norm_G_sub_E_le (S : Splx) {E E' : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (hE' : ∀ j, (E' j).IsHermitian) (v : ℝ) (V : Matrix m m ℂ) {Δ : ℝ}
    (hΔ : ∀ j, ‖E j - E' j‖ ≤ Δ) :
    ‖G S E v V - G S E' v V‖ ≤ 2 * |v| * Δ * ‖V‖ * S.vol := by
  unfold G
  rw [← integral_sub (integrable_conj S hE v V) (integrable_conj S hE' v V)]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [norm_Eσ_sub_le S E E' hΔ] with σ hσ
  refine (TC.M1_conj (comb_herm hE _) (comb_herm hE' _) v V).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ (mul_nonneg zero_le_two (abs_nonneg v))) (norm_nonneg V)

theorem continuous_G (S : Splx) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (V : Matrix m m ℂ) : Continuous fun v => G S E v V := by
  refine continuous_of_dominated (bound := fun _ => ‖V‖) (fun v => aesm_conj S E v V)
    (fun v => Eventually.of_forall fun σ => (norm_conj_Eσ S hE v V σ).le) (integrable_const _)
    (Eventually.of_forall fun σ => continuous_conj_t _ V)

/-! ## The superoperator -/

/-- **(2.1)**, written with `u = δv`: `∫ k(δv)(iv)^q · G S E v V dv`. -/
def DD (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ : ℝ) (E : Fin 3 → Matrix m m ℂ)
    (V : Matrix m m ℂ) : Matrix m m ℂ :=
  ∫ v : ℝ, (K.k (δ * v) * (Complex.I * v) ^ q) • G S E v V

theorem norm_coef (K : I1EKer.Kern) (q : ℕ) (δ v : ℝ) :
    ‖K.k (δ * v) * (Complex.I * v) ^ q‖ = |v| ^ q * ‖K.k (δ * v)‖ := by
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm]

theorem aesm_DD (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ : ℝ) {E : Fin 3 → Matrix m m ℂ}
    (hE : ∀ j, (E j).IsHermitian) (V : Matrix m m ℂ) :
    AEStronglyMeasurable (fun v : ℝ => (K.k (δ * v) * (Complex.I * v) ^ q) • G S E v V) volume := by
  have h2 : Continuous fun v : ℝ => (Complex.I * (v : ℂ)) ^ q :=
    (continuous_const.mul Complex.continuous_ofReal).pow q
  have h1 : Measurable fun v : ℝ => K.k (δ * v) * (Complex.I * v) ^ q :=
    (K.meas.comp (measurable_const_mul δ)).mul h2.measurable
  exact h1.aestronglyMeasurable.smul (continuous_G S hE V).aestronglyMeasurable

theorem integrable_DD (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 3) {δ : ℝ} (hδ : 0 < δ)
    {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (V : Matrix m m ℂ) :
    Integrable (fun v : ℝ => (K.k (δ * v) * (Complex.I * v) ^ q) • G S E v V) := by
  refine Integrable.mono' ((K.integrable_k q hq hδ).mul_const (S.vol * ‖V‖)) (aesm_DD K S q δ hE V)
    (Eventually.of_forall fun v => ?_)
  rw [norm_smul, norm_coef]
  exact mul_le_mul_of_nonneg_left (norm_G_le S hE v V) (by positivity)

/-- **(S2) for the superoperator**: `‖DD V‖ ≤ vol·δ^{−(q+1)}c_q‖V‖`. -/
theorem norm_DD_le (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 3) {δ : ℝ} (hδ : 0 < δ)
    {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (V : Matrix m m ℂ) :
    ‖DD K S q δ E V‖ ≤ S.vol * ((δ ^ (q + 1))⁻¹ * K.c q) * ‖V‖ := by
  unfold DD
  refine (norm_integral_le_of_norm_le ((K.integrable_k q hq hδ).mul_const (S.vol * ‖V‖))
    (Eventually.of_forall fun v => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, norm_coef]
    exact mul_le_mul_of_nonneg_left (norm_G_le S hE v V) (by positivity)
  · rw [integral_mul_const, K.integral_k q hδ]
    ring

theorem DD_sub (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 3) {δ : ℝ} (hδ : 0 < δ)
    {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (V V' : Matrix m m ℂ) :
    DD K S q δ E V - DD K S q δ E V' = DD K S q δ E (V - V') := by
  unfold DD
  rw [← integral_sub (integrable_DD K S hq hδ hE V) (integrable_DD K S hq hδ hE V')]
  congr 1
  ext1 v
  rw [← smul_sub, G_sub S hE]

theorem norm_DD_sub_le (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 3) {δ : ℝ} (hδ : 0 < δ)
    {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (V V' : Matrix m m ℂ) :
    ‖DD K S q δ E V - DD K S q δ E V'‖ ≤ S.vol * ((δ ^ (q + 1))⁻¹ * K.c q) * ‖V - V'‖ := by
  rw [DD_sub K S hq hδ hE]
  exact norm_DD_le K S hq hδ hE _

/-- **Item (b) of the proof of (S3)**: the references move,
`‖DD_E V − DD_{E'} V‖ ≤ 2·vol·δ^{−(q+2)}c_{q+1}·Δ·‖V‖` if `‖E_j − E'_j‖ ≤ Δ` for every `j`. -/
theorem norm_DD_sub_E_le (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    {E E' : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian) (hE' : ∀ j, (E' j).IsHermitian)
    (V : Matrix m m ℂ) {Δ : ℝ} (hΔ : ∀ j, ‖E j - E' j‖ ≤ Δ) :
    ‖DD K S q δ E V - DD K S q δ E' V‖ ≤
      2 * S.vol * ((δ ^ (q + 2))⁻¹ * K.c (q + 1)) * Δ * ‖V‖ := by
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hΔ 0)
  have hvol := S.vol_nonneg
  unfold DD
  rw [← integral_sub (integrable_DD K S (by omega) hδ hE V)
    (integrable_DD K S (by omega) hδ hE' V)]
  refine (norm_integral_le_of_norm_le
    ((K.integrable_k (q + 1) (by omega) hδ).mul_const (2 * Δ * ‖V‖ * S.vol))
    (Eventually.of_forall fun v => ?_)).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul, norm_coef]
    have h := norm_G_sub_E_le S hE hE' v V hΔ
    calc |v| ^ q * ‖K.k (δ * v)‖ * ‖G S E v V - G S E' v V‖
        ≤ |v| ^ q * ‖K.k (δ * v)‖ * (2 * |v| * Δ * ‖V‖ * S.vol) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = |v| ^ (q + 1) * ‖K.k (δ * v)‖ * (2 * Δ * ‖V‖ * S.vol) := by ring
  · rw [integral_mul_const, K.integral_k (q + 1) hδ, show q + 1 + 1 = q + 2 by omega]
    ring

/-- **Item (c) of the proof of (S3)**: the window moves,
`‖DD_b V − DD_a V‖ ≤ vol·|b − a|·min(a,b)^{−(q+2)}k_{q+1}‖V‖`. -/
theorem norm_DD_sub_δ_le (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 2) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {E : Fin 3 → Matrix m m ℂ} (hE : ∀ j, (E j).IsHermitian)
    (V : Matrix m m ℂ) :
    ‖DD K S q b E V - DD K S q a E V‖ ≤
      S.vol * (|b - a| * ((min a b ^ (q + 2))⁻¹ * K.kd (q + 1))) * ‖V‖ := by
  have hvol := S.vol_nonneg
  unfold DD
  rw [← integral_sub (integrable_DD K S (by omega) hb hE V)
    (integrable_DD K S (by omega) ha hE V)]
  have hmeas : AEStronglyMeasurable (fun v : ℝ => |v| ^ q * ‖K.k (b * v) - K.k (a * v)‖) volume := by
    have h1 : Measurable fun v : ℝ => K.k (b * v) := K.meas.comp (measurable_const_mul b)
    have h2 : Measurable fun v : ℝ => K.k (a * v) := K.meas.comp (measurable_const_mul a)
    exact ((continuous_abs.pow q).measurable.mul (h1.sub h2).norm).aestronglyMeasurable
  have hint : Integrable (fun v : ℝ => |v| ^ q * ‖K.k (b * v) - K.k (a * v)‖) := by
    refine Integrable.mono' ((K.integrable_k q (by omega) hb).add (K.integrable_k q (by omega) ha))
      hmeas (Eventually.of_forall fun v => ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity), ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  refine (norm_integral_le_of_norm_le (hint.mul_const (S.vol * ‖V‖))
    (Eventually.of_forall fun v => ?_)).trans ?_
  · rw [← sub_smul, norm_smul, ← sub_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc ‖K.k (b * v) - K.k (a * v)‖ * |v| ^ q * ‖G S E v V‖
        ≤ ‖K.k (b * v) - K.k (a * v)‖ * |v| ^ q * (S.vol * ‖V‖) :=
          mul_le_mul_of_nonneg_left (norm_G_le S hE v V) (by positivity)
      _ = |v| ^ q * ‖K.k (b * v) - K.k (a * v)‖ * (S.vol * ‖V‖) := by ring
  · rw [integral_mul_const]
    have h := K.integral_norm_sub_le' q hq ha hb
    have hV := norm_nonneg V
    calc (∫ v, |v| ^ q * ‖K.k (b * v) - K.k (a * v)‖) * (S.vol * ‖V‖)
        ≤ (|b - a| * ((min a b ^ (q + 2))⁻¹ * K.kd (q + 1))) * (S.vol * ‖V‖) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = S.vol * (|b - a| * ((min a b ^ (q + 2))⁻¹ * K.kd (q + 1))) * ‖V‖ := by ring

end I1EDD
