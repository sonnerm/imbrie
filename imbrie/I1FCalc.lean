import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# I1FCalc: the functional calculus `φ(ad K)` through any spectral resolution

Tool file of the `I1F*` family (the structural half of (I1) for the formal run; log
`imbrie/I1F_log.md`). No statement of the paper is proved here.

`i1_structure.md` uses three superoperators that are functions of `ad K` for a Hermitian `K`: the
inverse `f_δ(ad D^{ph})` (4.4, 4.6), the switch `χ(ad E_0/δ)` (4.6) and
`Ψ_B = ψ(ad K_B^{ph}/g_B)` (4.4, 4.7: "in the eigenbasis of the full `K_B^{ph}`,
`W_{ab} ↦ ψ((λ_a − λ_b)/g_B) W_{ab}`"). For a complete family of orthogonal idempotents `Q_i` and
reals `λ_i` with `K = Σ λ_i Q_i` we write `calcR Q λ φ X = Σ_{i,j} φ(λ_i − λ_j) Q_i X Q_j`.

* `calcR_eq`: two resolutions of the same `K` give the same map (frame independence: this is why
  `Ψ_B` reads no eigenvector, `formal_run.md` 5.2 l.492);
* `calcR_eq_sproj`, `IsRes.sproj_eq_aeval`: the same map through the spectral projectors, which are
  polynomials in `K`;
* `IsRes.calcR_mul_left/right`: it commutes with multiplication by anything that commutes with `K`;
  `IsRes.calcR_of_commute`: it is `φ(0)·X` on the commutant of `K`;
* `star_calcR_even`, `star_calcR_odd`: with `φ` real and even it preserves Hermiticity, real and odd
  it sends Hermitian to skew-Hermitian (the two facts behind W12, `i1_structure.md` 4.6);
* `adFun K φ`: the map for a Hermitian matrix through Mathlib's eigenvector frame (`0` if `K` is
  not Hermitian); `adFun_eq`: it equals `calcR` of every resolution of `K` into Hermitian
  idempotents.
-/

set_option autoImplicit false

noncomputable section

namespace I1FCalc

open Polynomial

section Ring
variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι]

/-- A complete family of orthogonal idempotents. -/
structure IsRes (Q : ι → R) : Prop where
  idem : ∀ i, Q i * Q i = Q i
  orth : ∀ i j, i ≠ j → Q i * Q j = 0
  sum : ∑ i, Q i = 1

/-- `Σ λ_i Q_i`. -/
def resOp (Q : ι → R) (lam : ι → ℝ) : R := ∑ i, (lam i : ℂ) • Q i

/-- `φ(ad K) X = Σ_{i,j} φ(λ_i − λ_j) Q_i X Q_j` for `K = Σ λ_i Q_i`. -/
def calcR (Q : ι → R) (lam : ι → ℝ) (φ : ℝ → ℂ) (X : R) : R :=
  ∑ i, ∑ j, φ (lam i - lam j) • (Q i * X * Q j)

/-- The spectral projector of the value `μ`: the sum of the `Q_i` with `λ_i = μ`. -/
def sproj (Q : ι → R) (lam : ι → ℝ) (μ : ℝ) : R :=
  ∑ i ∈ Finset.univ.filter (fun i => lam i = μ), Q i

variable {Q : ι → R}

theorem commute_aeval {C K : R} (h : Commute C K) (p : ℂ[X]) : Commute C (aeval K p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact Algebra.commute_algebraMap_right a C
  | add p q hp hq =>
    rw [map_add]
    exact hp.add_right hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul_right h

theorem IsRes.mul_diag (hQ : IsRes Q) (f : ι → ℂ) (i : ι) :
    Q i * ∑ j, f j • Q j = f i • Q i := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, hQ.idem]
  · intro j _ hj
    rw [mul_smul_comm, hQ.orth i j (Ne.symm hj), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem IsRes.diag_mul_diag (hQ : IsRes Q) (f g : ι → ℂ) :
    (∑ i, f i • Q i) * (∑ i, g i • Q i) = ∑ i, (f i * g i) • Q i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, hQ.mul_diag, smul_smul]

/-- Polynomial calculus of `Σ λ_i Q_i`. -/
theorem IsRes.aeval_resOp (hQ : IsRes Q) (lam : ι → ℝ) (p : ℂ[X]) :
    aeval (resOp Q lam) p = ∑ i, p.eval (lam i : ℂ) • Q i := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, ← hQ.sum, Finset.smul_sum]
    simp only [eval_C]
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Finset.sum_add_distrib]
    simp only [eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, aeval_X, resOp, hQ.diag_mul_diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_assoc]

theorem sproj_eq_diag (lam : ι → ℝ) (μ : ℝ) :
    sproj Q lam μ = ∑ i, (if lam i = μ then (1 : ℂ) else 0) • Q i := by
  classical
  rw [sproj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The spectral projectors are Lagrange polynomials in `K`. -/
theorem IsRes.sproj_eq_aeval (hQ : IsRes Q) (lam : ι → ℝ) {V : Finset ℝ} (hV : ∀ i, lam i ∈ V)
    {μ : ℝ} (hμ : μ ∈ V) :
    sproj Q lam μ = aeval (resOp Q lam) (Lagrange.basis V Complex.ofReal μ) := by
  rw [hQ.aeval_resOp, sproj_eq_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : lam i = μ
  · rw [h, Lagrange.eval_basis_self (fun x _ y _ hxy => Complex.ofReal_injective hxy) hμ]
    simp
  · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (hV i)]
    simp [h]

theorem IsRes.commute_sproj (hQ : IsRes Q) (lam : ι → ℝ) {C : R} (hC : Commute C (resOp Q lam))
    (μ : ℝ) : Commute C (sproj Q lam μ) := by
  classical
  have hV : ∀ i, lam i ∈ insert μ (Finset.univ.image lam) :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [hQ.sproj_eq_aeval lam hV (Finset.mem_insert_self μ _)]
  exact commute_aeval hC _

theorem IsRes.sproj_mul (hQ : IsRes Q) (lam : ι → ℝ) (μ ν : ℝ) :
    sproj Q lam μ * sproj Q lam ν = if μ = ν then sproj Q lam μ else 0 := by
  rw [sproj_eq_diag, sproj_eq_diag, hQ.diag_mul_diag]
  by_cases h : μ = ν
  · subst h
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : lam i = μ
    · simp [h1, h]
    · simp [h1]

omit [Algebra ℂ R] in
theorem sum_sproj (hQ : IsRes Q) (lam : ι → ℝ) {V : Finset ℝ} (hV : ∀ i, lam i ∈ V) :
    ∑ μ ∈ V, sproj Q lam μ = 1 := by
  classical
  rw [← hQ.sum]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => hV i) Q

omit [Algebra ℂ R] in
private lemma sum_mul_mul_sum {κ κ' : Type*} (s : Finset κ) (t : Finset κ') (a : κ → R)
    (b : κ' → R) (X : R) :
    (∑ i ∈ s, a i) * X * (∑ j ∈ t, b j) = ∑ i ∈ s, ∑ j ∈ t, a i * X * b j := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- The calculus through the spectral projectors. -/
theorem calcR_eq_sproj (lam : ι → ℝ) (φ : ℝ → ℂ) (X : R) {V : Finset ℝ} (hV : ∀ i, lam i ∈ V) :
    calcR Q lam φ X = ∑ μ ∈ V, ∑ ν ∈ V, φ (μ - ν) • (sproj Q lam μ * X * sproj Q lam ν) := by
  classical
  symm
  calc ∑ μ ∈ V, ∑ ν ∈ V, φ (μ - ν) • (sproj Q lam μ * X * sproj Q lam ν)
      = ∑ μ ∈ V, ∑ ν ∈ V, ∑ i ∈ Finset.univ.filter (fun i => lam i = μ),
          ∑ j ∈ Finset.univ.filter (fun j => lam j = ν), φ (lam i - lam j) • (Q i * X * Q j) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        unfold sproj
        rw [sum_mul_mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    _ = ∑ μ ∈ V, ∑ i ∈ Finset.univ.filter (fun i => lam i = μ), ∑ ν ∈ V,
          ∑ j ∈ Finset.univ.filter (fun j => lam j = ν), φ (lam i - lam j) • (Q i * X * Q j) :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ μ ∈ V, ∑ i ∈ Finset.univ.filter (fun i => lam i = μ),
          ∑ j, φ (lam i - lam j) • (Q i * X * Q j) :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_fiberwise_of_maps_to (fun j _ => hV j) _
    _ = calcR Q lam φ X := Finset.sum_fiberwise_of_maps_to (fun i _ => hV i) _

/-- **Frame independence.** Two resolutions of the same operator give the same map. -/
theorem calcR_eq {ι' : Type*} [Fintype ι'] {Q' : ι' → R} (hQ : IsRes Q) (hQ' : IsRes Q')
    (lam : ι → ℝ) (lam' : ι' → ℝ) (h : resOp Q lam = resOp Q' lam') (φ : ℝ → ℂ) (X : R) :
    calcR Q lam φ X = calcR Q' lam' φ X := by
  classical
  have hV : ∀ i, lam i ∈ Finset.univ.image lam ∪ Finset.univ.image lam' :=
    fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hV' : ∀ i, lam' i ∈ Finset.univ.image lam ∪ Finset.univ.image lam' :=
    fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [calcR_eq_sproj lam φ X hV, calcR_eq_sproj lam' φ X hV']
  refine Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun ν hν => ?_
  rw [hQ.sproj_eq_aeval lam hV hμ, hQ'.sproj_eq_aeval lam' hV' hμ,
    hQ.sproj_eq_aeval lam hV hν, hQ'.sproj_eq_aeval lam' hV' hν, h]

theorem IsRes.calcR_mul_left (hQ : IsRes Q) (lam : ι → ℝ) (φ : ℝ → ℂ) {C : R}
    (hC : Commute C (resOp Q lam)) (X : R) : calcR Q lam φ (C * X) = C * calcR Q lam φ X := by
  classical
  have hV : ∀ i, lam i ∈ Finset.univ.image lam := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [calcR_eq_sproj lam φ _ hV, calcR_eq_sproj lam φ _ hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_smul_comm]
  congr 1
  rw [← mul_assoc (sproj Q lam μ) C X, ← (hQ.commute_sproj lam hC μ).eq]
  simp only [mul_assoc]

theorem IsRes.calcR_mul_right (hQ : IsRes Q) (lam : ι → ℝ) (φ : ℝ → ℂ) {C : R}
    (hC : Commute C (resOp Q lam)) (X : R) : calcR Q lam φ (X * C) = calcR Q lam φ X * C := by
  classical
  have hV : ∀ i, lam i ∈ Finset.univ.image lam := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [calcR_eq_sproj lam φ _ hV, calcR_eq_sproj lam φ _ hV, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_mul_assoc]
  congr 1
  rw [← mul_assoc (sproj Q lam μ) X C, mul_assoc (sproj Q lam μ * X) C,
    (hQ.commute_sproj lam hC ν).eq, ← mul_assoc]

/-- On the commutant of `K` the map is multiplication by `φ(0)`. -/
theorem IsRes.calcR_of_commute (hQ : IsRes Q) (lam : ι → ℝ) (φ : ℝ → ℂ) {X : R}
    (hX : Commute X (resOp Q lam)) : calcR Q lam φ X = φ 0 • X := by
  classical
  have hV : ∀ i, lam i ∈ Finset.univ.image lam := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h1 : ∀ μ ν, sproj Q lam μ * X * sproj Q lam ν =
      if μ = ν then sproj Q lam μ * X else 0 := by
    intro μ ν
    rw [mul_assoc, (hQ.commute_sproj lam hX ν).eq, ← mul_assoc, hQ.sproj_mul]
    split_ifs <;> simp
  rw [calcR_eq_sproj lam φ X hV]
  simp only [h1, smul_ite, smul_zero, Finset.sum_ite_eq, sub_self]
  rw [Finset.sum_ite_mem, Finset.inter_self, ← Finset.smul_sum, ← Finset.sum_mul,
    sum_sproj hQ lam hV, one_mul]

/-- Scaling the eigenvalues is scaling the argument of `φ`. -/
theorem calcR_scale (lam : ι → ℝ) (u : ℝ) (φ : ℝ → ℂ) (X : R) :
    calcR Q (fun i => u * lam i) φ X = calcR Q lam (fun x => φ (u * x)) X := by
  unfold calcR
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub]

theorem calcR_add (lam : ι → ℝ) (φ : ℝ → ℂ) (X Y : R) :
    calcR Q lam φ (X + Y) = calcR Q lam φ X + calcR Q lam φ Y := by
  unfold calcR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, add_mul, smul_add]

theorem calcR_smul (lam : ι → ℝ) (φ : ℝ → ℂ) (c : ℂ) (X : R) :
    calcR Q lam φ (c • X) = c • calcR Q lam φ X := by
  unfold calcR
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_comm]

theorem calcR_neg_fun (lam : ι → ℝ) (φ : ℝ → ℂ) (X : R) :
    calcR Q lam (fun x => -φ x) X = -calcR Q lam φ X := by
  unfold calcR
  simp only [neg_smul, Finset.sum_neg_distrib]

section Star
variable [StarRing R] [StarModule ℂ R]

theorem star_calcR (hQs : ∀ i, star (Q i) = Q i) (lam : ι → ℝ) (φ : ℝ → ℂ) (X : R) :
    star (calcR Q lam φ X) = calcR Q lam (fun x => star (φ (-x))) (star X) := by
  unfold calcR
  simp only [star_sum, star_smul, star_mul, hQs, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [neg_sub]

/-- A real even `φ` preserves adjoints. -/
theorem star_calcR_even (hQs : ∀ i, star (Q i) = Q i) (lam : ι → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f (-x) = f x) (X : R) :
    star (calcR Q lam (fun x => (f x : ℂ)) X) = calcR Q lam (fun x => (f x : ℂ)) (star X) := by
  rw [star_calcR hQs]
  congr 1
  funext x
  rw [hf, Complex.star_def, Complex.conj_ofReal]

/-- A real odd `φ` sends adjoints to minus adjoints. -/
theorem star_calcR_odd (hQs : ∀ i, star (Q i) = Q i) (lam : ι → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f (-x) = -f x) (X : R) :
    star (calcR Q lam (fun x => (f x : ℂ)) X) = -calcR Q lam (fun x => (f x : ℂ)) (star X) := by
  rw [star_calcR hQs, ← calcR_neg_fun]
  congr 1
  funext x
  rw [hf, Complex.star_def, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]

end Star

end Ring

/-! ### Matrices: the rank-one projectors of a unitary frame, and `adFun` -/

section Mat
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projector `|w_a⟩⟨w_a|` on the column `a` of `W`. -/
def colQ (W : Matrix n n ℂ) (a : n) : Matrix n n ℂ :=
  vecMulVec (fun j => W j a) (fun j => star (W j a))

omit [DecidableEq n] in
theorem colQ_mul (W : Matrix n n ℂ) (a b : n) :
    colQ W a * colQ W b = (Wᴴ * W) a b • vecMulVec (fun j => W j a) (fun j => star (W j b)) := by
  ext i j
  simp only [colQ, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem unitary_mul' {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact ⟨mem_unitaryGroup_iff'.mp hW, mem_unitaryGroup_iff.mp hW⟩

theorem colQ_isRes {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) : IsRes (colQ W) where
  idem a := by
    rw [colQ_mul, (unitary_mul' hW).1, one_apply_eq, one_smul]
    rfl
  orth a b h := by rw [colQ_mul, (unitary_mul' hW).1, one_apply_ne h, zero_smul]
  sum := by
    rw [← (unitary_mul' hW).2]
    ext i j
    simp only [Matrix.sum_apply, colQ, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply]

omit [Fintype n] [DecidableEq n] in
theorem colQ_star (W : Matrix n n ℂ) (a : n) : star (colQ W a) = colQ W a := by
  ext i j
  simp only [colQ, star_apply, vecMulVec_apply, star_mul', star_star, mul_comm]

theorem mul_diagonal_mul_star (W : Matrix n n ℂ) (d : n → ℂ) :
    W * diagonal d * star W = ∑ a, d a • colQ W a := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, star_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    colQ, vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The resolution of a Hermitian matrix by Mathlib's eigenvector frame. -/
def canQ {K : Matrix n n ℂ} (hK : K.IsHermitian) : n → Matrix n n ℂ :=
  colQ (hK.eigenvectorUnitary : Matrix n n ℂ)

theorem canQ_isRes {K : Matrix n n ℂ} (hK : K.IsHermitian) : IsRes (canQ hK) :=
  colQ_isRes hK.eigenvectorUnitary.2

theorem resOp_canQ {K : Matrix n n ℂ} (hK : K.IsHermitian) : resOp (canQ hK) hK.eigenvalues = K := by
  have h := hK.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  rw [resOp, canQ, ← mul_diagonal_mul_star]
  exact h.symm

/-- `φ(ad K) X` for a Hermitian matrix `K` (Mathlib's eigenvector frame); `0` if `K` is not
Hermitian (this never happens along a run: W12). -/
def adFun (K : Matrix n n ℂ) (φ : ℝ → ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  if hK : K.IsHermitian then calcR (canQ hK) hK.eigenvalues φ X else 0

theorem resOp_isHermitian {ι : Type*} [Fintype ι] {Q : ι → Matrix n n ℂ}
    (hQs : ∀ i, star (Q i) = Q i) (lam : ι → ℝ) : (resOp Q lam).IsHermitian := by
  show star (resOp Q lam) = resOp Q lam
  unfold resOp
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, hQs, Complex.star_def, Complex.conj_ofReal]

/-- **`adFun` through any resolution.** -/
theorem adFun_eq {ι : Type*} [Fintype ι] {Q : ι → Matrix n n ℂ} (hQ : IsRes Q)
    (hQs : ∀ i, star (Q i) = Q i) (lam : ι → ℝ) {K : Matrix n n ℂ} (hK : K = resOp Q lam)
    (φ : ℝ → ℂ) (X : Matrix n n ℂ) : adFun K φ X = calcR Q lam φ X := by
  have hKh : K.IsHermitian := hK ▸ resOp_isHermitian hQs lam
  simp only [adFun, hKh, ↓reduceDIte]
  exact calcR_eq (canQ_isRes hKh) hQ _ _ ((resOp_canQ hKh).trans hK) φ X

end Mat

end I1FCalc
