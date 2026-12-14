import Mathlib.Analysis.InnerProductSpace.Trace
import imbrie.I1DK

/-!
# I1LipAux: tools for `I1Lip` (Lemma Lip of `iso2.md` §5)

Round of 2026-12-07 (worker L6). Everything is about finite-dimensional complex inner product
spaces; nothing here is about the formal run. Contents:

1. `sinD a b = √(1 − |⟪a, b⟫|²)`, the sine of the angle between two lines (`sinD_eq_norm`: it is the
   quantity bounded by `I1DK.sin_theta_two_sided`).
2. **The trace norm** `trN A := sup {‖tr (A X)‖ : ‖X‖ ≤ 1}` (duality with the operator norm; this is
   the trace norm `Σ singular values`, a standard fact not proved here). Proved and used:
   `trN_add_le`, `trN_smul_le`, `trN_real_smul_le`, `trN_sub_comm`, `trN_sum_le`, `trN_zero`,
   `trN_rankOne_le` (`‖|u⟩⟨v|‖₁ ≤ ‖u‖‖v‖`), `continuous_trN`, `trN_proj_le`, and `trN_proj_sub_le`:
   `‖|a⟩⟨a| − |b⟩⟨b|‖₁ ≤ 2 sinD a b` for unit vectors.
3. **The cell space** `Cell d = ℓ²(∀ u, Fin (d u)) ≅ ⊗_u ℂ^{d u}`, product vectors `pvec`
   (`inner_pvec`: `⟪⊗a, ⊗b⟫ = ∏ ⟪a_u, b_u⟫`), slot embeddings `slot`; `trN_update_sub_le` (moving
   one factor of a product of unit vectors costs `2 sin` of its own angle, whatever the other
   factors are) and `sum_proj_update` (the sum over an orthonormal basis of one factor does not
   depend on the basis).
4. Sums over labels: `sum_eq_zero_of_fiber`, `sum_prod_eq_slot`, `telescope` (one unit at a time,
   in the order of birth), `sum_abs_prod_sub_prod_le` (ℓ¹ distance of products of probability
   vectors ≤ sum of the distances of the factors).
5. Limits: `slope_le_of_hasDerivAt`, `trN_le_of_hasDerivAt` (a local slope bound gives the bound on
   the derivative).
6. Step 3 of Lemma Lip (e): `compress_sub_le` (a conditional block `J†KJ` moves by at most
   `‖ΔK‖ + 2(1 − |c|²)‖K′‖` when `J′†J = c1` and `K′` commutes with `J′J′†`), `slot_overlap`,
   `slot_isometry`, `one_sub_norm_overlap_sq_le` (`1 − |c|² ≤ Σ_{u≠k} sin²`), `one_sub_prod_le`.

Sources of the code: the trace norm and `trN_proj_sub_le` are the previous worker's
(`scratch/I1Lip/Aux2.lean`, read and kept; their `trL` variant `Aux1.lean` and their own sin θ
theorem were not kept: `I1DK.sin_theta_two_sided` is used instead).
-/

set_option autoImplicit false

namespace I1LipAux

open scoped InnerProductSpace
open InnerProductSpace (rankOne)
open I1DK (proj)
open Filter Topology

noncomputable section

/-! ## 1. Lines: the sine of the angle between two unit vectors -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_inner_self_sq (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

/-- The sine of the angle between the lines of two unit vectors, `√(1 − |⟪a, b⟫|²)`. -/
def sinD (a b : E) : ℝ := Real.sqrt (1 - ‖⟪a, b⟫_ℂ‖ ^ 2)

theorem sinD_nonneg (a b : E) : 0 ≤ sinD a b := Real.sqrt_nonneg _

/-- `sinD a b` is the norm of the part of `b` orthogonal to `a` (the quantity of `I1DK.sin_theta`). -/
theorem sinD_eq_norm {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    sinD a b = ‖b - ⟪a, b⟫_ℂ • a‖ := by
  have h : ‖b - ⟪a, b⟫_ℂ • a‖ ^ 2 = 1 - ‖⟪a, b⟫_ℂ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm b a, Complex.mul_conj',
      norm_smul, ha, hb, RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  unfold sinD
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem exists_phase (c : ℂ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * c = (‖c‖ : ℂ) := by
  by_cases hc : c = 0
  · exact ⟨1, norm_one, by rw [hc, mul_zero, norm_zero, Complex.ofReal_zero]⟩
  · have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    refine ⟨(starRingEnd ℂ) c / (‖c‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hc)]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hn, mul_one]

end Basic

/-! ## 2. The trace norm, by duality with the operator norm

`trN A := sup {‖tr (A X)‖ : ‖X‖ ≤ 1}` (operator norm on `X`). This is the trace norm (the sum of the
singular values; the duality `S₁ = (B(H), ‖·‖)^*` is standard and not proved here). Used: the
triangle inequality, homogeneity, `‖|u⟩⟨v|‖₁ ≤ ‖u‖‖v‖`, continuity. -/

section Finite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem proj_smul_of_norm_one {ω : ℂ} (hω : ‖ω‖ = 1) (b : E) : proj (ω • b) = proj b := by
  ext x
  simp only [I1DK.proj, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  congr 1
  have h : (starRingEnd ℂ) ω * ω = 1 := by
    rw [Complex.conj_mul', hω, Complex.ofReal_one, one_pow]
  calc (starRingEnd ℂ) ω * ⟪b, x⟫_ℂ * ω = ⟪b, x⟫_ℂ * ((starRingEnd ℂ) ω * ω) := by ring
    _ = ⟪b, x⟫_ℂ := by rw [h, mul_one]

omit [FiniteDimensional ℂ E] in
theorem proj_sub_eq (a b : E) :
    proj a - proj b = (1 / 2 : ℂ) • (rankOne ℂ (a + b) (a - b) + rankOne ℂ (a - b) (a + b)) := by
  ext x
  simp only [I1DK.proj, sub_apply, smul_apply, add_apply, InnerProductSpace.rankOne_apply,
    inner_add_left, inner_sub_left]
  module

/-- The trace as a linear functional on operators. -/
def tr : (E →L[ℂ] E) →ₗ[ℂ] ℂ := (LinearMap.trace ℂ E) ∘ₗ (ContinuousLinearMap.coeLM ℂ)

omit [FiniteDimensional ℂ E] in
theorem tr_apply (T : E →L[ℂ] E) : tr T = LinearMap.trace ℂ E (T : E →ₗ[ℂ] E) := rfl

theorem tr_rankOne (u v : E) : tr (rankOne ℂ u v) = ⟪v, u⟫_ℂ := by
  rw [tr_apply, InnerProductSpace.trace_rankOne]

theorem tr_rankOne_mul (u v : E) (X : E →L[ℂ] E) : tr (rankOne ℂ u v * X) = ⟪v, X u⟫_ℂ := by
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp, tr_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

/-- `|tr T| ≤ dim · ‖T‖`. -/
theorem norm_tr_le (T : E →L[ℂ] E) : ‖tr T‖ ≤ Module.finrank ℂ E * ‖T‖ := by
  rw [tr_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E)]
  have hb : ∀ i, ‖⟪stdOrthonormalBasis ℂ E i,
      (T : E →ₗ[ℂ] E) (stdOrthonormalBasis ℂ E i)⟫_ℂ‖ ≤ ‖T‖ := by
    intro i
    have h1 : ‖stdOrthonormalBasis ℂ E i‖ = 1 := (stdOrthonormalBasis ℂ E).orthonormal.1 i
    have h2 : ‖T (stdOrthonormalBasis ℂ E i)‖ ≤ ‖T‖ := by
      have h3 := T.le_opNorm (stdOrthonormalBasis ℂ E i)
      rwa [h1, mul_one] at h3
    calc _ ≤ ‖stdOrthonormalBasis ℂ E i‖ * ‖(T : E →ₗ[ℂ] E) (stdOrthonormalBasis ℂ E i)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖T‖ := by
          rw [h1, one_mul]
          exact h2
  calc _ ≤ ∑ i, ‖⟪stdOrthonormalBasis ℂ E i,
        (T : E →ₗ[ℂ] E) (stdOrthonormalBasis ℂ E i)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), ‖T‖ := Finset.sum_le_sum fun i _ => hb i
    _ = Module.finrank ℂ E * ‖T‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_tr_mul_le_finrank (A : E →L[ℂ] E) {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) :
    ‖tr (A * X)‖ ≤ Module.finrank ℂ E * ‖A‖ :=
  calc ‖tr (A * X)‖ ≤ Module.finrank ℂ E * ‖A * X‖ := norm_tr_le _
    _ ≤ Module.finrank ℂ E * (‖A‖ * 1) :=
        mul_le_mul_of_nonneg_left
          ((norm_mul_le A X).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _)))
          (Nat.cast_nonneg _)
    _ = Module.finrank ℂ E * ‖A‖ := by rw [mul_one]

/-- **The trace norm** `‖A‖₁ = sup { |tr (A X)| : ‖X‖ ≤ 1 }`. -/
def trN (A : E →L[ℂ] E) : ℝ := sSup ((fun X : E →L[ℂ] E => ‖tr (A * X)‖) '' {X | ‖X‖ ≤ 1})

theorem le_trN (A : E →L[ℂ] E) {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) : ‖tr (A * X)‖ ≤ trN A := by
  refine le_csSup ⟨Module.finrank ℂ E * ‖A‖, ?_⟩ ⟨X, hX, rfl⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact norm_tr_mul_le_finrank A hY

omit [FiniteDimensional ℂ E] in
theorem trN_le {A : E →L[ℂ] E} {c : ℝ} (h : ∀ X : E →L[ℂ] E, ‖X‖ ≤ 1 → ‖tr (A * X)‖ ≤ c) :
    trN A ≤ c := by
  refine csSup_le ⟨_, ⟨0, show ‖(0 : E →L[ℂ] E)‖ ≤ 1 by rw [norm_zero]; exact zero_le_one, rfl⟩⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  exact h X hX

theorem trN_nonneg (A : E →L[ℂ] E) : 0 ≤ trN A :=
  (norm_nonneg _).trans (le_trN A (X := 0) (by rw [norm_zero]; exact zero_le_one))

theorem trN_add_le (A B : E →L[ℂ] E) : trN (A + B) ≤ trN A + trN B :=
  trN_le fun X hX => by
    rw [add_mul, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_trN A hX) (le_trN B hX))

theorem trN_smul_le (c : ℂ) (A : E →L[ℂ] E) : trN (c • A) ≤ ‖c‖ * trN A :=
  trN_le fun X hX => by
    rw [smul_mul_assoc, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_trN A hX) (norm_nonneg _)

theorem trN_real_smul_le (r : ℝ) (A : E →L[ℂ] E) : trN (r • A) ≤ |r| * trN A := by
  have h : r • A = (r : ℂ) • A := by
    ext x
    simp [Complex.coe_smul]
  rw [h]
  simpa [Complex.norm_real] using trN_smul_le (r : ℂ) A

theorem trN_neg_le (A : E →L[ℂ] E) : trN (-A) ≤ trN A := by
  have h := trN_smul_le (-1) A
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at h

theorem trN_sub_comm (A B : E →L[ℂ] E) : trN (A - B) = trN (B - A) :=
  le_antisymm (by rw [← neg_sub B A]; exact trN_neg_le (B - A))
    (by rw [← neg_sub A B]; exact trN_neg_le (A - B))

theorem trN_zero : trN (0 : E →L[ℂ] E) = 0 :=
  le_antisymm (trN_le fun X _ => by rw [zero_mul, map_zero, norm_zero]) (trN_nonneg 0)

theorem trN_sum_le {κ : Type*} (s : Finset κ) (f : κ → E →L[ℂ] E) :
    trN (∑ i ∈ s, f i) ≤ ∑ i ∈ s, trN (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, trN_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (trN_add_le _ _).trans (add_le_add le_rfl ih)

/-- `‖ |u⟩⟨v| ‖₁ ≤ ‖u‖ ‖v‖`. -/
theorem trN_rankOne_le (u v : E) : trN (rankOne ℂ u v) ≤ ‖u‖ * ‖v‖ :=
  trN_le fun X hX => by
    rw [tr_rankOne_mul]
    calc ‖⟪v, X u⟫_ℂ‖ ≤ ‖v‖ * ‖X u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (1 * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            ((X.le_opNorm u).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
            (norm_nonneg _)
      _ = ‖u‖ * ‖v‖ := by ring

theorem trN_le_finrank_mul (A : E →L[ℂ] E) : trN A ≤ Module.finrank ℂ E * ‖A‖ :=
  trN_le fun _ hX => norm_tr_mul_le_finrank A hX

/-- The trace norm is continuous (for the operator norm). -/
theorem continuous_trN : Continuous (trN : (E →L[ℂ] E) → ℝ) := by
  have h : ∀ A B : E →L[ℂ] E, trN A - trN B ≤ Module.finrank ℂ E * ‖A - B‖ := fun A B => by
    have h1 : trN A ≤ trN (A - B) + trN B := by
      have h2 := trN_add_le (A - B) B
      rwa [sub_add_cancel] at h2
    linarith [trN_le_finrank_mul (A - B)]
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Module.finrank ℂ E, Nat.cast_nonneg _⟩)
    fun A B => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  refine ⟨h A B, ?_⟩
  rw [norm_sub_rev]
  exact h B A

theorem trN_proj_le {a : E} (ha : ‖a‖ = 1) : trN (proj a) ≤ 1 := by
  have h := trN_rankOne_le a a
  rwa [ha, mul_one] at h

/-- **Two lines.** `‖ |a⟩⟨a| − |b⟩⟨b| ‖₁ ≤ 2 sin ∠(a, b)` for unit vectors (an equality in fact). -/
theorem trN_proj_sub_le {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    trN (proj a - proj b) ≤ 2 * sinD a b := by
  obtain ⟨ω, hω, hωc⟩ := exists_phase ⟪a, b⟫_ℂ
  have hb1 : ‖ω • b‖ = 1 := by rw [norm_smul, hω, hb, mul_one]
  have hin : ⟪a, ω • b⟫_ℂ = (‖⟪a, b⟫_ℂ‖ : ℂ) := by rw [inner_smul_right, hωc]
  have hre : RCLike.re ⟪a, ω • b⟫_ℂ = ‖⟪a, b⟫_ℂ‖ := by
    rw [hin, RCLike.re_to_complex, Complex.ofReal_re]
  have hm : ‖a + ω • b‖ ^ 2 = 2 + 2 * ‖⟪a, b⟫_ℂ‖ := by
    rw [norm_add_sq (𝕜 := ℂ), hre, ha, hb1]
    ring
  have hn : ‖a - ω • b‖ ^ 2 = 2 - 2 * ‖⟪a, b⟫_ℂ‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), hre, ha, hb1]
    ring
  have hprod : ‖a + ω • b‖ * ‖a - ω • b‖ = 2 * sinD a b := by
    have h1 : (‖a + ω • b‖ * ‖a - ω • b‖) ^ 2 = 2 ^ 2 * (1 - ‖⟪a, b⟫_ℂ‖ ^ 2) := by
      rw [mul_pow, hm, hn]
      ring
    calc ‖a + ω • b‖ * ‖a - ω • b‖ = Real.sqrt ((‖a + ω • b‖ * ‖a - ω • b‖) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (1 - ‖⟪a, b⟫_ℂ‖ ^ 2) := by
          rw [h1, Real.sqrt_mul (by norm_num)]
      _ = 2 * sinD a b := by
          rw [Real.sqrt_sq (by norm_num)]
          rfl
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [← proj_smul_of_norm_one hω b, proj_sub_eq]
  refine (trN_smul_le _ _).trans ?_
  rw [h12]
  calc 1 / 2 * trN (rankOne ℂ (a + ω • b) (a - ω • b) + rankOne ℂ (a - ω • b) (a + ω • b))
      ≤ 1 / 2 * (‖a + ω • b‖ * ‖a - ω • b‖ + ‖a - ω • b‖ * ‖a + ω • b‖) :=
        mul_le_mul_of_nonneg_left
          ((trN_add_le _ _).trans (add_le_add (trN_rankOne_le _ _) (trN_rankOne_le _ _)))
          (by norm_num)
    _ = ‖a + ω • b‖ * ‖a - ω • b‖ := by ring
    _ = 2 * sinD a b := hprod

end Finite

/-! ## 3. The cell space: product vectors and slot embeddings

A cell with units `u : Fin n` (in the order of birth) of dimensions `d u`; the cell space
`⊗_u ℂ^{d u}` is realised as `ℓ²` of the labels `∀ u, Fin (d u)`, and the product vector of a
family `a` is `(⊗_u a_u)(i) = ∏_u a_u(i_u)`. -/

section Product

variable {n : ℕ} (d : Fin n → ℕ)

/-- The factor of the unit `u`. -/
abbrev Fac (u : Fin n) : Type := EuclideanSpace ℂ (Fin (d u))
/-- The labels of the cell. -/
abbrev Lab : Type := ∀ u : Fin n, Fin (d u)
/-- The cell space `⊗_u ℂ^{d u}`. -/
abbrev Cell : Type := EuclideanSpace ℂ (Lab d)

/-- The product vector `⊗_u a_u`. -/
def pvec (a : ∀ u, Fac d u) : Cell d := WithLp.toLp 2 (fun i => ∏ u, a u (i u))

theorem pvec_apply (a : ∀ u, Fac d u) (i : Lab d) : pvec d a i = ∏ u, a u (i u) := rfl

/-- `⟪⊗a, ⊗b⟫ = ∏ ⟪a_u, b_u⟫`. -/
theorem inner_pvec (a b : ∀ u, Fac d u) : ⟪pvec d a, pvec d b⟫_ℂ = ∏ u, ⟪a u, b u⟫_ℂ := by
  simp only [PiLp.inner_apply, pvec_apply, RCLike.inner_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun u (j : Fin (d u)) => b u j * (starRingEnd ℂ) (a u j))).symm

variable {d}

theorem norm_pvec_eq_one {a : ∀ u, Fac d u} (ha : ∀ u, ‖a u‖ = 1) : ‖pvec d a‖ = 1 := by
  have h : ‖pvec d a‖ ^ 2 = 1 := by
    rw [← norm_inner_self_sq, inner_pvec,
      Finset.prod_eq_one fun u _ => inner_self_eq_one_of_norm_eq_one (ha u), norm_one]
  have h0 := Real.sqrt_sq (norm_nonneg (pvec d a))
  rw [h, Real.sqrt_one] at h0
  exact h0.symm

theorem pvec_update_apply (a : ∀ u, Fac d u) (k : Fin n) (x : Fac d k) (i : Lab d) :
    pvec d (Function.update a k x) i = x (i k) * ∏ u ∈ Finset.univ.erase k, a u (i u) := by
  rw [pvec_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · rw [Function.update_self]
  · refine Finset.prod_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]

theorem inner_pvec_update (a b : ∀ u, Fac d u) (k : Fin n) (x y : Fac d k) :
    ⟪pvec d (Function.update a k x), pvec d (Function.update b k y)⟫_ℂ =
      ⟪x, y⟫_ℂ * ∏ u ∈ Finset.univ.erase k, ⟪a u, b u⟫_ℂ := by
  rw [inner_pvec, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · rw [Function.update_self, Function.update_self]
  · refine Finset.prod_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu),
      Function.update_of_ne (Finset.ne_of_mem_erase hu)]

variable (d) in
/-- The slot embedding `x ↦ (⊗_{u ≠ k} a_u) ⊗ x` of the factor of `k` into the cell. -/
def slot (a : ∀ u, Fac d u) (k : Fin n) : Fac d k →L[ℂ] Cell d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pvec d (Function.update a k x)
      map_add' := fun x y => by
        ext i
        simp only [pvec_update_apply, PiLp.add_apply, add_mul]
      map_smul' := fun c x => by
        ext i
        simp only [pvec_update_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] }

theorem slot_apply (a : ∀ u, Fac d u) (k : Fin n) (x : Fac d k) :
    slot d a k x = pvec d (Function.update a k x) := rfl

theorem update_norm_one {a : ∀ u, Fac d u} {k : Fin n} (ha : ∀ u, u ≠ k → ‖a u‖ = 1)
    {x : Fac d k} (hx : ‖x‖ = 1) (u : Fin n) : ‖Function.update a k x u‖ = 1 := by
  by_cases hu : u = k
  · subst hu
    rwa [Function.update_self]
  · rw [Function.update_of_ne hu]
    exact ha u hu

/-- Moving one factor of a product of unit vectors moves the line by the same angle. -/
theorem sinD_update {a : ∀ u, Fac d u} {k : Fin n} (ha : ∀ u, u ≠ k → ‖a u‖ = 1)
    (x y : Fac d k) :
    sinD (pvec d (Function.update a k x)) (pvec d (Function.update a k y)) = sinD x y := by
  unfold sinD
  rw [inner_pvec_update, Finset.prod_eq_one fun u hu =>
    inner_self_eq_one_of_norm_eq_one (ha u (Finset.ne_of_mem_erase hu)), mul_one]

/-- **One factor of a product state moves.** `‖P_{⊗…x…} − P_{⊗…y…}‖₁ ≤ 2 sin∠(x, y)`: the other
factors (rank-one projectors of trace norm one) do not enter. -/
theorem trN_update_sub_le {a : ∀ u, Fac d u} {k : Fin n} (ha : ∀ u, u ≠ k → ‖a u‖ = 1)
    {x y : Fac d k} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    trN (proj (pvec d (Function.update a k x)) - proj (pvec d (Function.update a k y))) ≤
      2 * sinD x y := by
  rw [← sinD_update ha x y]
  exact trN_proj_sub_le (norm_pvec_eq_one (update_norm_one ha hx))
    (norm_pvec_eq_one (update_norm_one ha hy))

/-- **Completeness.** `Σ_c P_{(⊗_{u≠k} a_u) ⊗ e_c}` does not depend on the orthonormal basis `e` of
the factor of `k`: it is `J J†` for the slot embedding `J`. -/
theorem sum_proj_update (a : ∀ u, Fac d u) (k : Fin n)
    (e : OrthonormalBasis (Fin (d k)) ℂ (Fac d k)) :
    ∑ c, proj (pvec d (Function.update a k (e c))) =
      slot d a k ∘L ContinuousLinearMap.adjoint (slot d a k) := by
  have h : ∀ x : Fac d k, proj (pvec d (Function.update a k x)) =
      slot d a k ∘L (rankOne ℂ x x ∘L ContinuousLinearMap.adjoint (slot d a k)) := by
    intro x
    rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
      InnerProductSpace.comp_rankOne]
    rfl
  simp_rw [h]
  rw [← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
    e.sum_rankOne_eq_id]
  rfl

end Product

/-! ## 4. Sums over labels, telescoping -/

section Sums

variable {n : ℕ}

/-- If every fibre sum over the label of one unit vanishes, the sum over all labels vanishes. -/
theorem sum_eq_zero_of_fiber {β : Fin n → Type*} [∀ u, Fintype (β u)] {M : Type*}
    [AddCommMonoid M] (k : Fin n) (F : (∀ u, β u) → M)
    (h : ∀ y, ∑ c, F (Function.update y k c) = 0) : ∑ y, F y = 0 := by
  rcases isEmpty_or_nonempty (β k) with hk | ⟨⟨c₀⟩⟩
  · have : IsEmpty (∀ u, β u) := ⟨fun y => hk.false (y k)⟩
    simp
  · rw [← (Equiv.piSplitAt k β).symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun z _ => ?_
    have e : ∀ c, (Equiv.piSplitAt k β).symm (c, z) =
        Function.update ((Equiv.piSplitAt k β).symm (c₀, z)) k c := by
      intro c
      funext j
      by_cases hj : j = k
      · subst hj
        simp [Equiv.piSplitAt]
      · rw [Function.update_of_ne hj]
        simp [Equiv.piSplitAt, hj]
    have hs : ∑ c, F ((Equiv.piSplitAt k β).symm (c, z)) =
        ∑ c, F (Function.update ((Equiv.piSplitAt k β).symm (c₀, z)) k c) :=
      Finset.sum_congr rfl fun c _ => by rw [e c]
    rw [hs]
    exact h _

/-- `Σ_y ∏_u f_u(y_u) = Σ_a f_k(a)` when every other factor is a probability vector. -/
theorem sum_prod_eq_slot {β : Fin n → Type*} [∀ u, Fintype (β u)] (f : ∀ u, β u → ℝ) (k : Fin n)
    (hf : ∀ u, u ≠ k → ∑ a, f u a = 1) : ∑ y : (∀ u, β u), ∏ u, f u (y u) = ∑ a, f k a := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_single k (fun u _ hu => hf u hu) (fun h => absurd (Finset.mem_univ k) h)

theorem sum_prod_eq_one {β : Fin n → Type*} [∀ u, Fintype (β u)] (f : ∀ u, β u → ℝ)
    (hf : ∀ u, ∑ a, f u a = 1) : ∑ y : (∀ u, β u), ∏ u, f u (y u) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun u _ => hf u

/-- The hybrid of two families: the units `< m` from `a'`, the others from `a`. -/
def hyb {X : Fin n → Type*} (a a' : ∀ u, X u) (m : ℕ) : ∀ u, X u :=
  fun u => if (u : ℕ) < m then a' u else a u

/-- **Telescoping over the units**, one unit at a time, in the order of birth. -/
theorem telescope {X : Fin n → Type*} {M : Type*} [AddCommGroup M] (F : (∀ u, X u) → M)
    (a a' : ∀ u, X u) :
    F a - F a' = ∑ k : Fin n, (F (Function.update (hyb a a' k) k (a k)) -
      F (Function.update (hyb a a' k) k (a' k))) := by
  have h1 : ∀ k : Fin n, Function.update (hyb a a' k) k (a k) = hyb a a' k := by
    intro k
    funext u
    by_cases hu : u = k
    · subst hu
      simp [hyb]
    · rw [Function.update_of_ne hu]
  have h2 : ∀ k : Fin n, Function.update (hyb a a' k) k (a' k) = hyb a a' ((k : ℕ) + 1) := by
    intro k
    funext u
    by_cases hu : u = k
    · subst hu
      simp [hyb]
    · rw [Function.update_of_ne hu]
      have hne : (u : ℕ) ≠ k := fun h => hu (Fin.ext h)
      by_cases h3 : (u : ℕ) < k
      · simp [hyb, h3, show (u : ℕ) < k + 1 by omega]
      · simp [hyb, h3, show ¬ (u : ℕ) < k + 1 by omega]
  simp only [h1, h2]
  rw [Fin.sum_univ_eq_sum_range (fun m => F (hyb a a' m) - F (hyb a a' (m + 1))) n,
    Finset.sum_range_sub']
  have h0 : hyb a a' 0 = a := by
    funext u
    simp [hyb]
  have hn : hyb a a' n = a' := by
    funext u
    simp [hyb, u.isLt]
  rw [h0, hn]

theorem prod_update_eval {β : Fin n → Type*} (h : ∀ u, β u → ℝ) (k : Fin n) (x : β k → ℝ)
    (y : ∀ u, β u) :
    ∏ u, (Function.update h k x) u (y u) = x (y k) * ∏ u ∈ Finset.univ.erase k, h u (y u) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · rw [Function.update_self]
  · refine Finset.prod_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]

/-- **Product of probability vectors.** `Σ_y |∏_u w_u(y_u) − ∏_u w′_u(y_u)| ≤ Σ_u Σ_a |w_u(a) − w′_u(a)|`. -/
theorem sum_abs_prod_sub_prod_le {β : Fin n → Type*} [∀ u, Fintype (β u)]
    (w w' : ∀ u, β u → ℝ) (hw : ∀ u a, 0 ≤ w u a) (hw' : ∀ u a, 0 ≤ w' u a)
    (hs : ∀ u, ∑ a, w u a = 1) (hs' : ∀ u, ∑ a, w' u a = 1) :
    ∑ y : (∀ u, β u), |∏ u, w u (y u) - ∏ u, w' u (y u)| ≤ ∑ u, ∑ a, |w u a - w' u a| := by
  have hnn : ∀ (k : ℕ) u a, 0 ≤ hyb w w' k u a := by
    intro k u a
    unfold hyb
    split_ifs
    exacts [hw' u a, hw u a]
  have hsum : ∀ (k : ℕ) u, ∑ a, hyb w w' k u a = 1 := by
    intro k u
    unfold hyb
    split_ifs
    exacts [hs' u, hs u]
  let G : Fin n → ∀ u, β u → ℝ := fun k =>
    Function.update (hyb w w' k) k (fun a => |w k a - w' k a|)
  have key : ∀ y : (∀ u, β u),
      |∏ u, w u (y u) - ∏ u, w' u (y u)| ≤ ∑ k, ∏ u, G k u (y u) := by
    intro y
    have ht := telescope (fun v : (∀ u, β u → ℝ) => ∏ u, v u (y u)) w w'
    rw [ht]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    simp only [G, prod_update_eval, ← sub_mul, abs_mul]
    rw [abs_of_nonneg (Finset.prod_nonneg fun u _ => hnn k u (y u))]
  calc ∑ y : (∀ u, β u), |∏ u, w u (y u) - ∏ u, w' u (y u)|
      ≤ ∑ y : (∀ u, β u), ∑ k, ∏ u, G k u (y u) := Finset.sum_le_sum fun y _ => key y
    _ = ∑ k, ∑ y : (∀ u, β u), ∏ u, G k u (y u) := Finset.sum_comm
    _ = ∑ k, ∑ a, |w k a - w' k a| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_prod_eq_slot (G k) k fun u hu => by simp only [G, Function.update_of_ne hu, hsum]]
        simp only [G, Function.update_self]

end Sums

/-! ## 5. From finite differences to derivatives -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A local slope bound at `t₀` from a derivative (any normed space; for `ℝ`, `‖·‖ = |·|`). -/
theorem slope_le_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ‖f t - f t₀‖ ≤ (‖f'‖ + ε) * |t - t₀| := by
  intro ε hε
  have h := (hasDerivAt_iff_isLittleO.mp hf).def hε
  filter_upwards [h] with t ht
  calc ‖f t - f t₀‖ = ‖(f t - f t₀ - (t - t₀) • f') + (t - t₀) • f'‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖f t - f t₀ - (t - t₀) • f'‖ + ‖(t - t₀) • f'‖ := norm_add_le _ _
    _ ≤ ε * ‖t - t₀‖ + |t - t₀| * ‖f'‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add ht le_rfl
    _ = (‖f'‖ + ε) * |t - t₀| := by
        rw [Real.norm_eq_abs]
        ring

/-- **The a.e. bound from the local slope bound.** If at `t₀` the slope of `f` in trace norm is at
most `b`, then `‖f′(t₀)‖₁ ≤ b` wherever `f` is differentiable. -/
theorem trN_le_of_hasDerivAt {f : ℝ → (E →L[ℂ] E)} {f' : E →L[ℂ] E} {t₀ b : ℝ}
    (hf : HasDerivAt f f' t₀)
    (h : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, trN (f t - f t₀) ≤ (b + ε) * |t - t₀|) : trN f' ≤ b := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hf
  have ht : Tendsto (fun t => trN (slope f t₀ t)) (𝓝[≠] t₀) (𝓝 (trN f')) :=
    (continuous_trN.tendsto f').comp hs
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hle : trN f' ≤ b + ε / 2 := by
    refine le_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds (h (ε / 2) (half_pos hε)), self_mem_nhdsWithin]
      with t ht1 ht2
    have hne : |t - t₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ht2)
    rw [slope_def_module]
    calc trN ((t - t₀)⁻¹ • (f t - f t₀)) ≤ |(t - t₀)⁻¹| * trN (f t - f t₀) :=
          trN_real_smul_le _ _
      _ ≤ |(t - t₀)⁻¹| * ((b + ε / 2) * |t - t₀|) :=
          mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
      _ = (|t - t₀|⁻¹ * |t - t₀|) * (b + ε / 2) := by rw [abs_inv]; ring
      _ = b + ε / 2 := by rw [inv_mul_cancel₀ hne, one_mul]
  linarith

end Limits

/-! ## 6. Step 3 of Lemma Lip (e): a conditional block moves no faster than the full table

`J, J′ : V → H` isometric embeddings with scalar overlap `J′† J = c 1` (the slot embeddings of the
cell space at two families of unit vectors: `slot_overlap`), `K′` commuting with `J′ J′†` (W11 (c):
the block form). Then `‖J′†K′J′ − J†KJ‖ ≤ ‖K′ − K‖ + 2(1 − |c|²)‖K′‖`, and
`1 − |c|² ≤ Σ_{u ≠ k} sin²∠(α′_u, α_u)` (`one_sub_norm_overlap_sq_le`): the finite-difference form of
`E (∂K^{ph}) E = ∂K^{(η)} ⊗ E_η` (`E ∂E E = 0`, `[K^{ph}, E] = 0`) of `iso2.md` §5, Step 3. -/

section Compress

open ContinuousLinearMap

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem norm_comp3_le {W X Y Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (P : Y →L[ℂ] Z) (L : X →L[ℂ] Y) (Q : W →L[ℂ] X) : ‖P ∘L L ∘L Q‖ ≤ ‖P‖ * ‖L‖ * ‖Q‖ :=
  (opNorm_comp_le _ _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))

theorem norm_le_one_of_isometry {J : V →L[ℂ] H} (hJ : adjoint J ∘L J = 1) : ‖J‖ ≤ 1 := by
  have h := norm_adjoint_comp_self J
  rw [hJ] at h
  have hsq : ‖J‖ ^ 2 ≤ 1 ^ 2 := by rw [sq, one_pow, ← h]; exact norm_id_le
  exact le_of_sq_le_sq hsq zero_le_one

/-- **Step 3 (the motion of the other factors drops out of a conditional block).** `J, J′` are
isometric embeddings `V → H` whose overlap is a scalar, `J′† J = c 1` (true for the slot embeddings
of a product space), `K′` commutes with the projector `J′ J′†`. Then the compressions
`X = J† K J`, `X′ = J′† K′ J′` satisfy `‖X′ − X‖ ≤ ‖K′ − K‖ + 2 (1 − |c|²) ‖K′‖`: the motion of the
embedding enters at second order (`1 − |c|²` is a sum of squared sines). -/
theorem compress_sub_le {J J' : V →L[ℂ] H} {K K' : H →L[ℂ] H} {c : ℂ}
    (hJ : adjoint J ∘L J = 1) (hJ' : adjoint J' ∘L J' = 1)
    (hc : adjoint J' ∘L J = c • 1) (hc1 : ‖c‖ ≤ 1)
    (hK' : K' ∘L (J' ∘L adjoint J') = (J' ∘L adjoint J') ∘L K') :
    ‖adjoint J' ∘L K' ∘L J' - adjoint J ∘L K ∘L J‖ ≤
      ‖K' - K‖ + 2 * (1 - ‖c‖ ^ 2) * ‖K'‖ := by
  set R : V →L[ℂ] H := J - c • J' with hR
  have hcx : ∀ x, adjoint J' (J x) = c • x := fun x => DFunLike.congr_fun hc x
  have hJ'x : ∀ x, adjoint J' (J' x) = x := fun x => DFunLike.congr_fun hJ' x
  have hJx : ∀ x, adjoint J (J x) = x := fun x => DFunLike.congr_fun hJ x
  have hK'x : ∀ h, K' (J' (adjoint J' h)) = J' (adjoint J' (K' h)) := fun h =>
    DFunLike.congr_fun hK' h
  have hAR : ∀ x, adjoint J' (R x) = 0 := fun x => by
    rw [hR, sub_apply, smul_apply, map_sub, map_smul, hcx, hJ'x, sub_self]
  have hAKR : ∀ x, adjoint J' (K' (R x)) = 0 := fun x => by
    rw [← hJ'x (adjoint J' (K' (R x))), ← hK'x, hAR, map_zero, map_zero, map_zero]
  have hRKJ : ∀ x, adjoint R (K' (J' x)) = 0 := fun x => by
    have e : K' (J' x) = J' (adjoint J' (K' (J' x))) := by rw [← hK'x, hJ'x]
    refine ext_inner_left ℂ fun y => ?_
    rw [adjoint_inner_right, e, ← adjoint_inner_left, hAR, inner_zero_left, inner_zero_right]
  -- the conditional block of `K′` along `J`
  have hkey : adjoint J ∘L K' ∘L J =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint J' ∘L K' ∘L J') + adjoint R ∘L K' ∘L R := by
    have hJR : J = R + c • J' := (sub_add_cancel J (c • J')).symm
    have hadj : adjoint J = adjoint R + (starRingEnd ℂ c) • adjoint J' := by
      rw [hJR, map_add, LinearIsometryEquiv.map_smulₛₗ]
    ext x
    have hJxR : J x = R x + c • J' x := (sub_add_cancel (J x) (c • J' x)).symm
    simp only [comp_apply, add_apply, smul_apply, hadj, hJxR, map_add, map_smul, hAKR, hRKJ,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [Complex.mul_conj']
    push_cast
    abel
  have hc2 : 0 ≤ 1 - ‖c‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hc1)
  have hR2 : ‖R‖ ^ 2 ≤ 1 - ‖c‖ ^ 2 := by
    have hRx : ∀ x, ‖R x‖ ^ 2 = (1 - ‖c‖ ^ 2) * ‖x‖ ^ 2 := fun x => by
      have e1 : ⟪J x, J x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [← adjoint_inner_left, hJx]
      have e2 : ⟪J' x, J' x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [← adjoint_inner_left, hJ'x]
      have e3 : ⟪J' x, J x⟫_ℂ = c * ⟪x, x⟫_ℂ := by
        rw [← adjoint_inner_right, hcx, inner_smul_right]
      have e4 : ⟪J x, J' x⟫_ℂ = (starRingEnd ℂ) c * ⟪x, x⟫_ℂ := by
        rw [← inner_conj_symm, e3, map_mul, inner_conj_symm]
      have hs : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have e5 : ⟪R x, R x⟫_ℂ = (((1 - ‖c‖ ^ 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [R, sub_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, e1, e2, e3, e4]
        rw [sub_self, mul_zero, sub_zero, ← mul_assoc, Complex.conj_mul', hs]
        push_cast
        ring
      rw [← I1LipAux.norm_inner_self_sq, e5, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hc2 (sq_nonneg _))]
    have hR : ‖R‖ ≤ Real.sqrt (1 - ‖c‖ ^ 2) := by
      refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      rw [← Real.sqrt_sq (norm_nonneg (R x)), hRx, Real.sqrt_mul hc2,
        Real.sqrt_sq (norm_nonneg x)]
    calc ‖R‖ ^ 2 ≤ Real.sqrt (1 - ‖c‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      _ = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hc2
  have hdec : adjoint J' ∘L K' ∘L J' - adjoint J ∘L K ∘L J =
      ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint J' ∘L K' ∘L J') - adjoint R ∘L K' ∘L R +
        adjoint J ∘L (K' - K) ∘L J := by
    have e : adjoint J ∘L K ∘L J = adjoint J ∘L K' ∘L J - adjoint J ∘L (K' - K) ∘L J := by
      simp only [comp_sub, sub_comp]
      abel
    rw [e, hkey]
    push_cast
    rw [sub_smul, one_smul]
    abel
  have hJ1 := norm_le_one_of_isometry hJ
  have hJ'1 := norm_le_one_of_isometry hJ'
  have hA1 : ‖adjoint J‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hJ1
  have hA'1 : ‖adjoint J'‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hJ'1
  have n1 : ‖((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint J' ∘L K' ∘L J')‖ ≤ (1 - ‖c‖ ^ 2) * ‖K'‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc2]
    refine mul_le_mul_of_nonneg_left ((norm_comp3_le _ _ _).trans ?_) hc2
    calc ‖adjoint J'‖ * ‖K'‖ * ‖J'‖ ≤ 1 * ‖K'‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA'1 (norm_nonneg _)) hJ'1 (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖K'‖ := by rw [one_mul, mul_one]
  have n2 : ‖adjoint R ∘L K' ∘L R‖ ≤ (1 - ‖c‖ ^ 2) * ‖K'‖ := by
    refine (norm_comp3_le _ _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc ‖R‖ * ‖K'‖ * ‖R‖ = ‖R‖ ^ 2 * ‖K'‖ := by ring
      _ ≤ (1 - ‖c‖ ^ 2) * ‖K'‖ := mul_le_mul_of_nonneg_right hR2 (norm_nonneg _)
  have n3 : ‖adjoint J ∘L (K' - K) ∘L J‖ ≤ ‖K' - K‖ := by
    refine (norm_comp3_le _ _ _).trans ?_
    calc ‖adjoint J‖ * ‖K' - K‖ * ‖J‖ ≤ 1 * ‖K' - K‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)) hJ1 (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖K' - K‖ := by rw [one_mul, mul_one]
  rw [hdec]
  calc ‖((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint J' ∘L K' ∘L J') - adjoint R ∘L K' ∘L R +
        adjoint J ∘L (K' - K) ∘L J‖
      ≤ ‖((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • (adjoint J' ∘L K' ∘L J')‖ + ‖adjoint R ∘L K' ∘L R‖ +
          ‖adjoint J ∘L (K' - K) ∘L J‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖K' - K‖ + 2 * (1 - ‖c‖ ^ 2) * ‖K'‖ := by linarith

theorem one_sub_prod_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h0' : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg h0'
    have hP1 : ∏ i ∈ s, x i ≤ 1 := Finset.prod_le_one₀ h0' h1'
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hmul : 0 ≤ (1 - x a) * (1 - ∏ i ∈ s, x i) :=
      mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hP1)
    have hsplit : 1 - x a * ∏ i ∈ s, x i =
        (1 - x a) + (1 - ∏ i ∈ s, x i) - (1 - x a) * (1 - ∏ i ∈ s, x i) := by ring
    linarith [ih h0' h1']

section SlotOverlap

variable {n : ℕ} {d : Fin n → ℕ}

/-- Two slot embeddings overlap by a scalar: `J′† J = (∏_{u ≠ k} ⟪α′_u, α_u⟫) 1`. -/
theorem slot_overlap (α α' : ∀ u, Fac d u) (k : Fin n) :
    adjoint (slot d α' k) ∘L slot d α k =
      (∏ u ∈ Finset.univ.erase k, ⟪α' u, α u⟫_ℂ) • (1 : Fac d k →L[ℂ] Fac d k) := by
  ext1 x
  refine ext_inner_left ℂ fun z => ?_
  change ⟪z, adjoint (slot d α' k) (slot d α k x)⟫_ℂ =
    ⟪z, (∏ u ∈ Finset.univ.erase k, ⟪α' u, α u⟫_ℂ) • x⟫_ℂ
  rw [adjoint_inner_right, slot_apply, slot_apply, inner_pvec_update, inner_smul_right, mul_comm]

theorem slot_isometry {α : ∀ u, Fac d u} {k : Fin n} (hα : ∀ u, u ≠ k → ‖α u‖ = 1) :
    adjoint (slot d α k) ∘L slot d α k = 1 := by
  rw [slot_overlap, Finset.prod_eq_one fun u hu =>
    inner_self_eq_one_of_norm_eq_one (hα u (Finset.ne_of_mem_erase hu)), one_smul]

theorem norm_overlap_le {α α' : ∀ u, Fac d u} {k : Fin n} (hα : ∀ u, ‖α u‖ = 1)
    (hα' : ∀ u, ‖α' u‖ = 1) : ‖∏ u ∈ Finset.univ.erase k, ⟪α' u, α u⟫_ℂ‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
  calc ‖⟪α' u, α u⟫_ℂ‖ ≤ ‖α' u‖ * ‖α u‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hα', hα, mul_one]

theorem one_sub_norm_overlap_sq_le {α α' : ∀ u, Fac d u} {k : Fin n} (hα : ∀ u, ‖α u‖ = 1)
    (hα' : ∀ u, ‖α' u‖ = 1) :
    1 - ‖∏ u ∈ Finset.univ.erase k, ⟪α' u, α u⟫_ℂ‖ ^ 2 ≤
      ∑ u ∈ Finset.univ.erase k, sinD (α' u) (α u) ^ 2 := by
  have hle : ∀ u, ‖⟪α' u, α u⟫_ℂ‖ ≤ 1 := fun u => by
    calc ‖⟪α' u, α u⟫_ℂ‖ ≤ ‖α' u‖ * ‖α u‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hα', hα, mul_one]
  have hsq : ∀ u, ‖⟪α' u, α u⟫_ℂ‖ ^ 2 ≤ 1 := fun u => pow_le_one₀ (norm_nonneg _) (hle u)
  rw [norm_prod, ← Finset.prod_pow]
  refine (one_sub_prod_le _ _ (fun _ _ => sq_nonneg _) fun u _ => hsq u).trans
    (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
  rw [sinD, Real.sq_sqrt (sub_nonneg.mpr (hsq u))]

end SlotOverlap

end Compress

end

end I1LipAux
