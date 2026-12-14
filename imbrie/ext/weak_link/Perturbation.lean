import Mathlib

/-!
# Perturbation of a diagonalizing unitary

If `U₀` diagonalizes a Hermitian matrix `H₀` whose eigenvalues are separated by `δ`, and `V`
is a Hermitian perturbation with `‖V‖ ≤ ν ≤ δ/8`, then `H₀ + V` is diagonalized by a unitary
within `4 n ν / δ` of `U₀` (`WeakLink.exists_unitary_near`).

The proof works with the unitary `X = U₀ W`, where `W` is the eigenvector unitary of
`H₀ + V`: every column of `X` is concentrated on a single row, different columns on
different rows, so `X` is close to a phase-permutation matrix `Q`, and `U = Q W†`.
-/

namespace WeakLink

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm is bounded by `card n` times a uniform bound on the column norms. -/
theorem norm_le_card_mul_of_col (M : Matrix n n ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hcol : ∀ a, ∑ j, ‖M j a‖ ^ 2 ≤ c ^ 2) : ‖M‖ ≤ (Fintype.card n : ℝ) * c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hxx : ‖x‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hi : ∀ i, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i‖ ^ 2 ≤
      (∑ a, ‖M i a‖ ^ 2) * ‖x‖ ^ 2 := by
    intro i
    have hval : (toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i = ∑ a, M i a * x a := by
      rw [ofLp_toEuclideanCLM]
      rfl
    rw [hval, hxx]
    calc ‖∑ a, M i a * x a‖ ^ 2 ≤ (∑ a, ‖M i a‖ * ‖x a‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
      _ ≤ (∑ a, ‖M i a‖ ^ 2) * ∑ a, ‖x a‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hN : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have h1 : ‖toEuclideanCLM (n := n) (𝕜 := ℂ) M x‖ ^ 2 ≤
      ((Fintype.card n : ℝ) * c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i‖ ^ 2
        ≤ ∑ i, (∑ a, ‖M i a‖ ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = (∑ a, ∑ i, ‖M i a‖ ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul, Finset.sum_comm]
      _ ≤ (∑ _a : n, c ^ 2) * ‖x‖ ^ 2 := by
          gcongr with a
          exact hcol a
      _ = (Fintype.card n : ℝ) * (c ^ 2 * ‖x‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ (Fintype.card n : ℝ) ^ 2 * (c ^ 2 * ‖x‖ ^ 2) := by gcongr
      _ = ((Fintype.card n : ℝ) * c * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1

private theorem column_mass (X : Matrix n n ℂ) (hX : star X * X = 1) :
    ∀ a, ∑ j, ‖X j a‖ ^ 2 = 1 := by
  intro a
  have h := congrFun (congrFun hX a) a
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ j, ‖X j a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.conj_mul']
    rfl
  exact_mod_cast h2

omit [DecidableEq n] in
private theorem exists_near_level (X : Matrix n n ℂ) (lam e : n → ℝ)
    (hcol : ∀ a, ∑ j, ‖X j a‖ ^ 2 = 1) {ν : ℝ}
    (hR : ∀ a, ∑ j, (lam a - e j)^2 * ‖X j a‖^2 ≤ ν^2) (hν0 : 0 ≤ ν) (a : n) :
    ∃ k, |lam a - e k| ≤ ν := by
  classical
  obtain ⟨k, -, hkmin⟩ := Finset.exists_min_image Finset.univ (fun j => |lam a - e j|)
    ⟨a, Finset.mem_univ a⟩
  have hkν : |lam a - e k| ≤ ν := by
    have hsq : |lam a - e k| ^ 2 ≤ ν ^ 2 := by
      calc |lam a - e k| ^ 2 = ∑ j, |lam a - e k| ^ 2 * ‖X j a‖ ^ 2 := by
            rw [← Finset.mul_sum, hcol, mul_one]
        _ ≤ ∑ j, (lam a - e j) ^ 2 * ‖X j a‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hmin := hkmin j (Finset.mem_univ j)
            rw [← sq_abs (lam a - e j)]
            gcongr
        _ ≤ ν ^ 2 := hR a
    exact (sq_le_sq₀ (abs_nonneg _) hν0).1 hsq
  exact ⟨k,hkν⟩

private theorem eigenbasis_residual {H₀ V : Matrix n n ℂ}
    (U₀ W : Matrix.unitaryGroup n ℂ) (e lam : n → ℝ)
    (hdiag : (U₀ : Matrix n n ℂ) * H₀ * star (U₀ : Matrix n n ℂ) =
      diagonal (fun k => (e k : ℂ)))
    (hHW : (H₀ + V) * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)))
    {ν : ℝ} (hν : ‖V‖ ≤ ν) :
    ∀ a, ∑ j, (lam a - e j)^2 * ‖((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) j a‖^2 ≤ ν^2 := by
  have hU₀H : (U₀ : Matrix n n ℂ) * H₀ =
      diagonal (fun k => ((e k : ℝ) : ℂ)) * (U₀ : Matrix n n ℂ) := by
    calc (U₀ : Matrix n n ℂ) * H₀
        = (U₀ : Matrix n n ℂ) * H₀ * (star (U₀ : Matrix n n ℂ) * (U₀ : Matrix n n ℂ)) := by
          rw [Unitary.coe_star_mul_self, mul_one]
      _ = (U₀ : Matrix n n ℂ) * H₀ * star (U₀ : Matrix n n ℂ) * (U₀ : Matrix n n ℂ) := by
          simp only [mul_assoc]
      _ = _ := by rw [hdiag]
  have hRX : diagonal (fun k => ((e k : ℝ) : ℂ)) * ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) +
      (U₀ : Matrix n n ℂ) * V * (W : Matrix n n ℂ) =
      (U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ) * diagonal (fun a => ((lam a : ℝ) : ℂ)) := by
    rw [mul_assoc (U₀ : Matrix n n ℂ) (W : Matrix n n ℂ), ← hHW, ← mul_assoc _ (U₀ : Matrix n n ℂ),
      ← hU₀H]
    simp only [mul_add, add_mul, mul_assoc]
  have hent : ∀ j a, ((U₀ : Matrix n n ℂ) * V * (W : Matrix n n ℂ)) j a =
      ((lam a - e j : ℝ) : ℂ) * ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) j a := by
    intro j a
    have h := congrFun (congrFun hRX j) a
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    push_cast
    linear_combination h
  have hRν : ‖(U₀ : Matrix n n ℂ) * V * (W : Matrix n n ℂ)‖ ≤ ν := by
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hν
  have hRcol : ∀ a, ∑ j, ‖((U₀ : Matrix n n ℂ) * V * (W : Matrix n n ℂ)) j a‖ ^ 2 ≤ ν ^ 2 := by
    intro a
    have h := Matrix.l2_opNorm_mulVec ((U₀ : Matrix n n ℂ) * V * (W : Matrix n n ℂ))
      (EuclideanSpace.single a (1 : ℂ))
    have hsingle : ‖EuclideanSpace.single a (1 : ℂ)‖ = 1 := by simp
    rw [hsingle, mul_one, EuclideanSpace.norm_eq] at h
    have h' := (Real.sqrt_le_iff.1 (h.trans hRν)).2
    simpa using h'
  have hR : ∀ a, ∑ j, (lam a - e j) ^ 2 *
      ‖((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) j a‖ ^ 2 ≤ ν ^ 2 := by
    intro a
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hRcol a)
    rw [hent, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hR

/-- Every eigenvalue of the physical Hermitian matrix is within the perturbation
norm of a reference level in any supplied unitary diagonalization. -/
theorem exists_reference_level_of_norm_sub_le {A H₀ : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup n ℂ) (e : n → ℝ)
    (hdiag : (U : Matrix n n ℂ)*H₀*star (U : Matrix n n ℂ) =
      diagonal (fun i => (e i : ℂ))) {v : ℝ} (hv : ‖A-H₀‖ ≤ v) (i : n) :
    ∃ j, |hA.eigenvalues i - e j| ≤ v := by
  let W := hA.eigenvectorUnitary
  have hHW : (H₀+(A-H₀))*(W : Matrix n n ℂ) =
      (W : Matrix n n ℂ)*diagonal (fun j => (hA.eigenvalues j : ℂ)) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [W, mul_assoc, Function.comp_def] using congrArg (fun M => M * (W : Matrix n n ℂ)) h
  let X := (U : Matrix n n ℂ)*(W : Matrix n n ℂ)
  have hX : star X*X = 1 := Unitary.star_mul_self_of_mem (U*W).prop
  exact exists_near_level X _ _ (column_mass X hX) (eigenbasis_residual U W _ _ hdiag hHW hv)
    ((norm_nonneg _).trans hv) i

/-- A gap of the physical Hamiltonian persists after removing a perturbation.
Each physical eigenvalue matches a level of the smaller Hamiltonian by the
residual estimate. The disjoint matching intervals force a bijection. -/
theorem gap_of_norm_sub_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ ε : ℝ} (hgap : ∀ i j : n, i ≠ j → δ ≤ |hA.eigenvalues i - hA.eigenvalues j|)
    (he : ‖A - B‖ ≤ ε) (hsmall : 2*ε < δ) :
    ∀ i j : n, i ≠ j → δ-2*ε ≤ |hB.eigenvalues i - hB.eigenvalues j| := by
  let U := star hB.eigenvectorUnitary
  let W := hA.eigenvectorUnitary
  have hd := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  have hdiag : (U : Matrix n n ℂ)*B*star (U : Matrix n n ℂ) = diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    simpa [U, Function.comp_def] using hd
  have hHW : (B + (A-B))*(W : Matrix n n ℂ) = (W : Matrix n n ℂ)*diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [W, mul_assoc, Function.comp_def] using congrArg (fun M => M * (W : Matrix n n ℂ)) h
  have hR := eigenbasis_residual U W _ _ hdiag hHW he
  let X := (U : Matrix n n ℂ) * (W : Matrix n n ℂ)
  have hX : star X * X = 1 := Unitary.star_mul_self_of_mem (U*W).prop
  choose k hk using exists_near_level X _ _ (column_mass X hX) hR ((norm_nonneg _).trans he)
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    have hi := hk i
    rw [hij] at hi
    linarith [hgap i j hne, hk j, abs_sub_comm (hB.eigenvalues (k j)) (hA.eigenvalues j),
      abs_sub_le (hA.eigenvalues i) (hB.eigenvalues (k j)) (hA.eigenvalues j)]
  intro u v huv
  have hsur := Finite.surjective_of_injective hinj
  obtain ⟨i,rfl⟩ := hsur u
  obtain ⟨j,rfl⟩ := hsur v
  have hij : i ≠ j := fun h => huv (congrArg k h)
  linarith [hgap i j hij, hk i, hk j, abs_sub_comm (hB.eigenvalues (k j)) (hA.eigenvalues j),
    abs_sub_le (hA.eigenvalues i) (hB.eigenvalues (k i)) (hA.eigenvalues j),
    abs_sub_le (hB.eigenvalues (k i)) (hB.eigenvalues (k j)) (hA.eigenvalues j)]

/-- A unitary matrix whose columns are approximate eigenvectors of a gapped diagonal matrix
is close, column by column, to a phase-permutation matrix. -/
theorem exists_phase_perm_near (X : Matrix n n ℂ) (hX : star X * X = 1) (hX' : X * star X = 1)
    (lam e : n → ℝ) (δ ν : ℝ) (hδ : 0 < δ) (hν0 : 0 ≤ ν)
    (hgap : ∀ j k, j ≠ k → δ ≤ |e j - e k|) (hνδ : 8 * ν ≤ δ)
    (hR : ∀ a, ∑ j, (lam a - e j) ^ 2 * ‖X j a‖ ^ 2 ≤ ν ^ 2) :
    ∃ Q : Matrix n n ℂ, star Q * Q = 1 ∧
      (∀ k k', k ≠ k' →
        (Q * diagonal (fun a => ((lam a : ℝ) : ℂ)) * star Q) k k' = 0) ∧
      ∀ a, ∑ j, ‖(Q - X) j a‖ ^ 2 ≤ (4 * ν / δ) ^ 2 := by
  classical
  have hcol := column_mass X hX
  have hrow : ∀ k, ∑ a, ‖X k a‖ ^ 2 = 1 := by
    intro k
    have h := congrFun (congrFun hX' k) k
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h2 : ((∑ a, ‖X k a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.mul_conj']
      rfl
    exact_mod_cast h2
  have hk : ∀ a, ∃ k, ∑ j ∈ Finset.univ.erase k, ‖X j a‖ ^ 2 * (7 * δ / 8) ^ 2 ≤ ν ^ 2 := by
    intro a
    obtain ⟨k,hkν⟩ := exists_near_level X lam e hcol hR hν0 a
    refine ⟨k, ?_⟩
    calc ∑ j ∈ Finset.univ.erase k, ‖X j a‖ ^ 2 * (7 * δ / 8) ^ 2
        ≤ ∑ j ∈ Finset.univ.erase k, (lam a - e j) ^ 2 * ‖X j a‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          have h1 := hgap j k hjk
          have h2 : |e j - e k| ≤ |lam a - e k| + |lam a - e j| := by
            have h3 : e j - e k = (lam a - e k) - (lam a - e j) := by ring
            rw [h3]
            exact abs_sub _ _
          have h3 : 7 * δ / 8 ≤ |lam a - e j| := by linarith
          have h4 : (0 : ℝ) ≤ 7 * δ / 8 := by positivity
          rw [mul_comm, ← sq_abs (lam a - e j)]
          gcongr
      _ ≤ ∑ j, (lam a - e j) ^ 2 * ‖X j a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ ν ^ 2 := hR a
  choose σ hσ using hk
  have hs : ∀ a, (∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2) * (7 * δ / 8) ^ 2 ≤ ν ^ 2 := by
    intro a
    rw [Finset.sum_mul]
    exact hσ a
  have hs0 : ∀ a, 0 ≤ ∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2 :=
    fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hν2 : ν ^ 2 * 64 ≤ δ ^ 2 := by nlinarith
  have hs49 : ∀ a, (∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2) ≤ 1 / 49 := by
    intro a
    have h := hs a
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hdg : ∀ a, ‖X (σ a) a‖ ^ 2 = 1 - ∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2 := by
    intro a
    have h : ‖X (σ a) a‖ ^ 2 + ∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2 =
        ∑ j, ‖X j a‖ ^ 2 :=
      Finset.add_sum_erase Finset.univ (fun j => ‖X j a‖ ^ 2) (Finset.mem_univ (σ a))
    rw [hcol a] at h
    linarith
  have hinj : Function.Injective σ := by
    intro a a' h
    by_contra hne
    have h1 := hrow (σ a)
    have h2 : ‖X (σ a) a‖ ^ 2 + ‖X (σ a) a'‖ ^ 2 ≤ ∑ b, ‖X (σ a) b‖ ^ 2 := by
      have hp : ∑ b ∈ {a, a'}, ‖X (σ a) b‖ ^ 2 = ‖X (σ a) a‖ ^ 2 + ‖X (σ a) a'‖ ^ 2 :=
        Finset.sum_pair hne
      rw [← hp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    have h3 := hdg a
    have h4 := hdg a'
    have h5 := hs49 a'
    rw [← h] at h4 h5
    linarith [hs49 a]
  have ht0 : ∀ a, 0 < ‖X (σ a) a‖ := by
    intro a
    have h3 := hdg a
    have h4 := hs49 a
    have h5 : 0 < ‖X (σ a) a‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h5; simp at h5)
  set θ : n → ℂ := fun a => X (σ a) a / ((‖X (σ a) a‖ : ℝ) : ℂ) with hθdef
  have hθn : ∀ a, ‖θ a‖ = 1 := by
    intro a
    simp only [hθdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (ht0 a).ne'
  have hθs : ∀ a, (starRingEnd ℂ) (θ a) * θ a = 1 := by
    intro a
    have h := Complex.conj_mul' (θ a)
    rw [hθn a] at h
    simpa using h
  refine ⟨Matrix.of fun k a => if σ a = k then θ a else 0, ?_, ?_, ?_⟩
  · ext a a'
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases h : a = a'
      · subst h
        simp [hθs]
      · have hne : σ a' ≠ σ a := fun h' => h (hinj h').symm
        simp [hne, Matrix.one_apply_ne h]
    · intro k _ hk
      simp [hk.symm]
    · simp
  · intro k k' hkk
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [Matrix.of_apply]
    by_cases h : σ a = k
    · have hne : σ a ≠ k' := fun h' => hkk (h.symm.trans h')
      simp [hne]
    · simp [h]
  · intro a
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ a))]
    have h1 : ‖((Matrix.of fun k a => if σ a = k then θ a else 0) - X) (σ a) a‖ ^ 2 =
        (1 - ‖X (σ a) a‖) ^ 2 := by
      have hne : ((‖X (σ a) a‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (ht0 a).ne'
      have h2 : ((Matrix.of fun k a => if σ a = k then θ a else 0) - X) (σ a) a =
          θ a * ((1 - ‖X (σ a) a‖ : ℝ) : ℂ) := by
        simp only [Matrix.sub_apply, Matrix.of_apply, hθdef, ↓reduceIte]
        push_cast
        field_simp
      rw [h2, norm_mul, hθn, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ j ∈ Finset.univ.erase (σ a),
        ‖((Matrix.of fun k a => if σ a = k then θ a else 0) - X) j a‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : σ a ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    rw [h1, h2]
    have h3 := hdg a
    have h4 := hs49 a
    have h5 := hs0 a
    have h6 := hs a
    have h7 := (ht0 a).le
    generalize (∑ j ∈ Finset.univ.erase (σ a), ‖X j a‖ ^ 2) = s at h3 h4 h5 h6 ⊢
    generalize ‖X (σ a) a‖ = t at h3 h7 ⊢
    have h8 : t ≤ 1 := by nlinarith
    have h9 : 1 - t ≤ s := by nlinarith
    have h10 : (1 - t) ^ 2 ≤ s := by nlinarith
    have h11 : 2 * s * δ ^ 2 ≤ 16 * ν ^ 2 := by nlinarith [sq_nonneg ν]
    have h12 : (4 * ν / δ) ^ 2 = 16 * ν ^ 2 / δ ^ 2 := by ring
    rw [h12, le_div_iff₀ hδ2]
    nlinarith

/-- Perturbation of a diagonalizing unitary. If `U₀` diagonalizes the Hermitian matrix
`H₀` with diagonal entries separated by `δ`, and `V` is a Hermitian perturbation of norm
at most `ν ≤ δ/8`, then some unitary within `4 n ν / δ` of `U₀` diagonalizes `H₀ + V`. -/
theorem exists_unitary_near {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ V : Matrix n n ℂ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (U₀ : Matrix.unitaryGroup n ℂ) (e : n → ℝ)
    (hdiag : (U₀ : Matrix n n ℂ) * H₀ * star (U₀ : Matrix n n ℂ) =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)))
    (δ ν : ℝ) (hδ : 0 < δ) (hgap : ∀ j k, j ≠ k → δ ≤ |e j - e k|)
    (hν : ‖V‖ ≤ ν) (hνδ : 8 * ν ≤ δ) :
    ∃ U : Matrix.unitaryGroup n ℂ,
      (∃ D : n → ℂ, (U : Matrix n n ℂ) * (H₀ + V) * star (U : Matrix n n ℂ) =
        Matrix.diagonal D) ∧
      ‖(U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)‖ ≤ 4 * (Fintype.card n : ℝ) * ν / δ := by
  classical
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hH : (H₀ + V).IsHermitian := hH₀.add hV
  -- spectral theorem for `H₀ + V`
  obtain ⟨W, lam, hHW⟩ : ∃ (W : Matrix.unitaryGroup n ℂ) (lam : n → ℝ),
      (H₀ + V) * (W : Matrix n n ℂ) =
        (W : Matrix n n ℂ) * diagonal (fun a => ((lam a : ℝ) : ℂ)) := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h2 := congrArg (fun M => M * (hH.eigenvectorUnitary : Matrix n n ℂ)) h
    simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one] at h2
    exact h2
  have hR := eigenbasis_residual U₀ W e lam hdiag hHW hν
  have hXu : star ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) *
      ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) = 1 :=
    Unitary.star_mul_self_of_mem (U₀ * W).prop
  have hXu' : (U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ) *
      star ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) = 1 :=
    Unitary.mul_star_self_of_mem (U₀ * W).prop
  have hWW : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem W.prop
  have hWW' : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem W.prop
  obtain ⟨Q, hQ, hQdiag, hQcol⟩ := exists_phase_perm_near
    ((U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) hXu hXu' lam e δ ν hδ hν0 hgap hνδ hR
  have hUmem : Q * star (W : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_mul, star_star]
    calc (W : Matrix n n ℂ) * star Q * (Q * star (W : Matrix n n ℂ))
        = (W : Matrix n n ℂ) * (star Q * Q) * star (W : Matrix n n ℂ) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hQ, mul_one, hWW]
  refine ⟨⟨Q * star (W : Matrix n n ℂ), hUmem⟩, ⟨fun k =>
    (Q * diagonal (fun a => ((lam a : ℝ) : ℂ)) * star Q) k k, ?_⟩, ?_⟩
  · have hconj : Q * star (W : Matrix n n ℂ) * (H₀ + V) * star (Q * star (W : Matrix n n ℂ)) =
        Q * diagonal (fun a => ((lam a : ℝ) : ℂ)) * star Q := by
      rw [star_mul, star_star]
      calc Q * star (W : Matrix n n ℂ) * (H₀ + V) * ((W : Matrix n n ℂ) * star Q)
          = Q * (star (W : Matrix n n ℂ) * ((H₀ + V) * (W : Matrix n n ℂ))) * star Q := by
            simp only [mul_assoc]
        _ = Q * (star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) *
              diagonal (fun a => ((lam a : ℝ) : ℂ))) * star Q := by
            rw [hHW, mul_assoc (star (W : Matrix n n ℂ))]
        _ = _ := by rw [hWW', one_mul]
    change Q * star (W : Matrix n n ℂ) * (H₀ + V) * star (Q * star (W : Matrix n n ℂ)) = _
    rw [hconj]
    ext k k'
    by_cases h : k = k'
    · subst h
      rw [Matrix.diagonal_apply_eq]
    · rw [hQdiag k k' h, Matrix.diagonal_apply_ne _ h]
  · have hdiff : Q * star (W : Matrix n n ℂ) - (U₀ : Matrix n n ℂ) =
        (Q - (U₀ : Matrix n n ℂ) * (W : Matrix n n ℂ)) *
          ((star W : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
      rw [Unitary.coe_star, sub_mul, mul_assoc (U₀ : Matrix n n ℂ), hWW, mul_one]
    change ‖Q * star (W : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)‖ ≤ _
    rw [hdiff, CStarRing.norm_mul_coe_unitary]
    refine (norm_le_card_mul_of_col _ (4 * ν / δ) (by positivity) hQcol).trans_eq ?_
    ring

end WeakLink