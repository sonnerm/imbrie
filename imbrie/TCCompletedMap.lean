import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The completed map: bound (CM) in Lipschitz form, without dimension

Source: `imbrie/one_birth_envelope.md`, points 06–08. Only Mathlib is imported.
`n` finite, matrices with the L2 operator norm, `U t K = exp(i t K)`,
`conj t K W = U t K * W * (U t K)ᴴ`, `Psi μ g K W = ∫ conj (t/g) K W dμ(t)`,
`m₁ = ∫ |t| dμ` (hypothesis: `Integrable (fun t => |t|) μ`, `μ` a probability measure).

Proved (no `sorry`, no axioms beyond Lean's):
* M1: `TC.M1_U` (`‖U t K − U t K'‖ ≤ |t|‖K − K'‖`),
  `TC.M1_conj` (`‖conj t K W − conj t K' W‖ ≤ 2|t|‖K − K'‖‖W‖`).
* M2: `TC.M2_add`, `TC.M2_smul`, `TC.PsiL` (the linear map),
  `TC.M2_contraction`, `TC.M2_lipschitz` (`≤ (2 m₁/g)‖K − K'‖‖W‖`),
  `TC.PsiL_contraction`, `TC.PsiL_lipschitz`.
* M3: `TC.M3_gate_contraction`, `TC.M3_gate` (stated with the factor `χ'`, the second gate:
  `≤ (2|χ − χ'| + χ' L)‖W‖`).
* M5: `TC.norm_kronOne_le` (`‖A ⊗ 1‖ ≤ ‖A‖`).
* W1: `TC.W1_integrable`, `TC.W1_moment` (`μ = δ_{t₀}`).
-/

noncomputable section

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace TC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `U_t(K) = exp(i t K)`. -/
def U (t : ℝ) (K : Matrix n n ℂ) : Matrix n n ℂ := exp (t • (Complex.I • K))

/-- `conj t K W = U_t(K) W U_t(K)ᴴ`. -/
def conj (t : ℝ) (K W : Matrix n n ℂ) : Matrix n n ℂ := U t K * W * (U t K)ᴴ

theorem skew_of_herm {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    star (Complex.I • K) = -(Complex.I • K) := by
  rw [star_smul, Complex.star_def, Complex.conj_I, star_eq_conjTranspose, hK.eq, neg_smul]

theorem exp_smul_unitary (A : Matrix n n ℂ) (skew : star A = -A) (r : ℝ) :
    exp (r • A) ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff, star_exp, star_smul, star_trivial, skew, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (r • A)).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (r • A)).neg_right, neg_add_cancel,
    add_neg_cancel, exp_zero]
  exact ⟨rfl, rfl⟩

theorem U_mem_unitary {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ) :
    U t K ∈ unitary (Matrix n n ℂ) := exp_smul_unitary _ (skew_of_herm hK) t

/-- Duhamel for two anti-Hermitian generators. -/
theorem exp_sub_le (A B : Matrix n n ℂ) (sa : star A = -A) (sb : star B = -B) :
    ‖exp A - exp B‖ ≤ ‖A - B‖ := by
  let f (r : ℝ) := exp (r • A) * exp (r • (-B))
  let v (r : ℝ) := exp (r • A) * (A - B) * exp (r • (-B))
  have deriv (r : ℝ) : HasDerivAt f (v r) r := by
    have h := (hasDerivAt_exp_smul_const A r).mul (hasDerivAt_exp_smul_const' (-B) r)
    have hv : exp (r • A) * A * exp (r • -B) + exp (r • A) * (-B * exp (r • -B)) = v r := by
      dsimp only [v]
      rw [mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc, mul_assoc, sub_eq_add_neg]
    exact hv ▸ h
  have sn : star (-B) = -(-B) := by rw [star_neg, sb]
  have bound (r : ℝ) : ‖v r‖ ≤ ‖A - B‖ := by
    let U : unitary (Matrix n n ℂ) := ⟨_, exp_smul_unitary A sa r⟩
    let V : unitary (Matrix n n ℂ) := ⟨_, exp_smul_unitary (-B) sn r⟩
    change ‖(U : Matrix n n ℂ) * (A - B) * (V : Matrix n n ℂ)‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.univ) (x := (0:ℝ)) (y := 1)
    (fun r _ => (deriv r).hasDerivWithinAt) (fun r _ => bound r) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simp only [f, one_smul, zero_smul, exp_zero, mul_one, sub_zero, norm_one] at h
  let V : unitary (Matrix n n ℂ) := ⟨_, by simpa using exp_smul_unitary B sb 1⟩
  have eq : (exp A * exp (-B) - 1) * (V : Matrix n n ℂ) = exp A - exp B := by
    change (exp A * exp (-B) - 1) * exp B = _
    rw [sub_mul, mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,
      neg_add_cancel, exp_zero, mul_one, one_mul]
  rwa [← eq, CStarRing.norm_mul_coe_unitary]

/-! ## M1 -/

theorem M1_U {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian) (t : ℝ) :
    ‖U t K - U t K'‖ ≤ |t| * ‖K - K'‖ := by
  have sa := skew_of_herm hK
  have sb := skew_of_herm hK'
  refine (exp_sub_le _ _ (by rw [star_smul, star_trivial, sa, smul_neg])
    (by rw [star_smul, star_trivial, sb, smul_neg])).trans (le_of_eq ?_)
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]

theorem M1_conj {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian) (t : ℝ)
    (W : Matrix n n ℂ) :
    ‖conj t K W - conj t K' W‖ ≤ 2 * |t| * ‖K - K'‖ * ‖W‖ := by
  let Z : unitary (Matrix n n ℂ) := ⟨_, U_mem_unitary hK t⟩
  let Y : unitary (Matrix n n ℂ) := ⟨_, U_mem_unitary hK' t⟩
  have d := M1_U hK hK' t
  have eq : conj t K W - conj t K' W =
      ((Z : Matrix n n ℂ) - Y) * W * star (Z : Matrix n n ℂ) +
        (Y : Matrix n n ℂ) * W * star ((Z : Matrix n n ℂ) - Y) := by
    simp only [conj, star_sub, Z, Y, star_eq_conjTranspose, sub_mul, mul_sub, sub_add_sub_cancel]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, mul_assoc,
    CStarRing.norm_coe_unitary_mul]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_star]
  have hW := norm_nonneg W
  have := mul_le_mul_of_nonneg_right d hW
  have := mul_le_mul_of_nonneg_left d hW
  change ‖U t K - U t K'‖ * ‖W‖ + ‖W‖ * ‖U t K - U t K'‖ ≤ _
  linarith

/-! ## M2 -/

/-- `Ψ μ g K W = ∫ conj (t/g) K W dμ(t)`. -/
def Psi (μ : Measure ℝ) (g : ℝ) (K W : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t, conj (t / g) K W ∂μ

theorem norm_conj {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ) (W : Matrix n n ℂ) :
    ‖conj t K W‖ = ‖W‖ := by
  let Z : unitary (Matrix n n ℂ) := ⟨_, U_mem_unitary hK t⟩
  change ‖(Z : Matrix n n ℂ) * W * (Z : Matrix n n ℂ)ᴴ‖ = _
  rw [← star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

theorem continuous_conj (g : ℝ) (K W : Matrix n n ℂ) :
    Continuous fun t : ℝ => conj (t / g) K W := by
  have he : Continuous fun s : ℝ => exp (s • (Complex.I • K)) :=
    continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) s).continuousAt
  have hU : Continuous fun t : ℝ => U (t / g) K := he.comp (continuous_id.div_const g)
  exact (hU.mul continuous_const).mul (by simpa [← star_eq_conjTranspose] using hU.star)

theorem integrable_conj (μ : Measure ℝ) [IsFiniteMeasure μ] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (g : ℝ) (W : Matrix n n ℂ) :
    Integrable (fun t : ℝ => conj (t / g) K W) μ :=
  Integrable.of_bound (continuous_conj g K W).aestronglyMeasurable ‖W‖
    (Filter.Eventually.of_forall fun _ => (norm_conj hK _ W).le)

theorem M2_add (μ : Measure ℝ) [IsFiniteMeasure μ] {K : Matrix n n ℂ} (hK : K.IsHermitian)
    (g : ℝ) (W W' : Matrix n n ℂ) : Psi μ g K (W + W') = Psi μ g K W + Psi μ g K W' := by
  unfold Psi
  rw [← integral_add (integrable_conj μ hK g W) (integrable_conj μ hK g W')]
  congr 1; ext1 t; simp only [conj, mul_add, add_mul]

theorem M2_smul (μ : Measure ℝ) {K : Matrix n n ℂ} (g : ℝ) (c : ℂ) (W : Matrix n n ℂ) :
    Psi μ g K (c • W) = c • Psi μ g K W := by
  unfold Psi
  rw [← integral_smul]
  congr 1; ext1 t; simp only [conj, Matrix.mul_smul, Matrix.smul_mul]

/-- `Ψ μ g K` as a `ℂ`-linear map. -/
def PsiL (μ : Measure ℝ) [IsFiniteMeasure μ] {K : Matrix n n ℂ} (hK : K.IsHermitian) (g : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := Psi μ g K
  map_add' := M2_add μ hK g
  map_smul' := M2_smul μ g

theorem M2_contraction (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (g : ℝ) (W : Matrix n n ℂ) : ‖Psi μ g K W‖ ≤ ‖W‖ := by
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun t => conj (t / g) K W) (C := ‖W‖)
    (Filter.Eventually.of_forall fun t => (norm_conj hK _ W).le)
  simpa [Psi] using this

theorem M2_lipschitz(μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun t => |t|) μ)
    {K K' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian) {g : ℝ} (hg : 0 < g)
    (W : Matrix n n ℂ) :
    ‖Psi μ g K W - Psi μ g K' W‖ ≤ (2 * (∫ t, |t| ∂μ) / g) * ‖K - K'‖ * ‖W‖ := by
  unfold Psi
  rw [← integral_sub (integrable_conj μ hK g W) (integrable_conj μ hK' g W)]
  have hb : Integrable (fun t => (2 * |t| / g) * ‖K - K'‖ * ‖W‖) μ :=
    ((hμ.const_mul 2).div_const g).mul_const _ |>.mul_const _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun t => ?_)).trans
    (le_of_eq ?_)
  · refine (M1_conj hK hK' (t / g) W).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hg]; ring
  · rw [integral_mul_const, integral_mul_const, integral_div, integral_const_mul]

/-! ## M3 -/

/-- Linear maps on matrices. -/
abbrev Map (n : Type*) [Fintype n] [DecidableEq n] := Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ

/-- Contraction in the operator norm. -/
def Contraction (T : Map n) : Prop := ∀ W, ‖T W‖ ≤ ‖W‖

/-- The gated map `χ•Ψ + (1−χ)•τ`. -/
def gate (χ : ℝ) (Ψ τ : Map n) : Map n := (χ : ℂ) • Ψ + ((1 - χ : ℝ) : ℂ) • τ

theorem gate_apply (χ : ℝ) (Ψ τ : Map n) (W : Matrix n n ℂ) :
    gate χ Ψ τ W = (χ : ℂ) • Ψ W + ((1 - χ : ℝ) : ℂ) • τ W := rfl

theorem norm_ofReal_smul (c : ℝ) (X : Matrix n n ℂ) : ‖(c : ℂ) • X‖ = |c| * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem M3_gate_contraction {χ : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) {Ψ τ : Map n}
    (hΨ : Contraction Ψ) (hτ : Contraction τ) : Contraction (gate χ Ψ τ) := by
  intro W
  rw [gate_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_ofReal_smul, norm_ofReal_smul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)]
  have := mul_le_mul_of_nonneg_left (hΨ W) h0
  have := mul_le_mul_of_nonneg_left (hτ W) (sub_nonneg.mpr h1)
  linarith

/-- M3, gate: the bound holds with the factor `χ'` (the second gate). -/
theorem M3_gate {χ χ' : ℝ} (h0' : 0 ≤ χ') {Ψ Ψ' τ : Map n}
    (hΨ : Contraction Ψ) (hτ : Contraction τ) {L : ℝ}
    (hL : ∀ W, ‖Ψ W - Ψ' W‖ ≤ L * ‖W‖) (W : Matrix n n ℂ) :
    ‖gate χ Ψ τ W - gate χ' Ψ' τ W‖ ≤ (2 * |χ - χ'| + χ' * L) * ‖W‖ := by
  have eq : gate χ Ψ τ W - gate χ' Ψ' τ W =
      ((χ - χ' : ℝ) : ℂ) • Ψ W + (χ' : ℂ) • (Ψ W - Ψ' W) + ((χ' - χ : ℝ) : ℂ) • τ W := by
    simp only [gate_apply, Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sub_smul,
      one_smul]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_ofReal_smul, norm_ofReal_smul, norm_ofReal_smul, abs_of_nonneg h0', abs_sub_comm χ' χ]
  have a := mul_le_mul_of_nonneg_left (hΨ W) (abs_nonneg (χ - χ'))
  have b := mul_le_mul_of_nonneg_left (hτ W) (abs_nonneg (χ - χ'))
  have c := mul_le_mul_of_nonneg_left (hL W) h0'
  linarith

theorem PsiL_contraction (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (g : ℝ) : Contraction (PsiL μ hK g) :=
  M2_contraction μ hK g

theorem PsiL_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun t => |t|) μ) {K K' : Matrix n n ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) {g : ℝ} (hg : 0 < g) (W : Matrix n n ℂ) :
    ‖PsiL μ hK g W - PsiL μ hK' g W‖ ≤ (2 * (∫ t, |t| ∂μ) / g) * ‖K - K'‖ * ‖W‖ :=
  M2_lipschitz μ hμ hK hK' hg W

/-! ## M5: an ancilla changes nothing -/

section Ancilla

open scoped Kronecker

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `A ↦ A ⊗ 1` as a unital star-algebra homomorphism. -/
def kronOne (m : Type*) [Fintype m] [DecidableEq m] :
    Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix m m ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  map_star' A := by
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_kronecker, conjTranspose_one]

theorem norm_kronOne_le (A : Matrix n n ℂ) : ‖A ⊗ₖ (1 : Matrix m m ℂ)‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.nnnorm_apply_le (kronOne (n := n) m) A

end Ancilla

/-! ## W1: the Dirac measure -/

theorem W1_integrable (t₀ : ℝ) : Integrable (fun t : ℝ => |t|) (Measure.dirac t₀) :=
  integrable_dirac enorm_lt_top

theorem W1_moment (t₀ : ℝ) : ∫ t, |t| ∂(Measure.dirac t₀) = |t₀| := integral_dirac _ _

end TC
