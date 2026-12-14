import imbrie.ext.bounded_mbl.OrderedHermitianWeyl
import imbrie.Model

/-! # The LLA bridge: a block gap is bounded below by the box gap

Source: `imbrie-log-moment/pointwise_exponential_lioms.tex`, lines 5485–5548
and 5764–5816; summarized in `imbrie/fables_opinion.md` §89.1 item 1.

If a Hermitian `H` is within operator norm `r` of a Hermitian `H_ideal`
that has two orthogonal eigenvectors with eigenvalues `a₁, a₂`, then the
minimum spacing of `H`, counted with multiplicity as in `HeavyTail.HasGap`,
is at most `|a₁ - a₂| + 2r`. For
`H_ideal = λ_B(·, c) ⊗ 1 + 1 ⊗ H_rest(c)` on each control sector `c`, any
eigenvector of `H_rest(c)` gives such a pair for every two block labels
`b ≠ b'`, so every block gap satisfies
`δ - 2r ≤ |λ_B(b,c) - λ_B(b',c)|` once `HasGap H δ`.

All norms are the L2 operator norm (`Matrix.Norms.L2Operator`).
-/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace ImbrieModel.LLABridge

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem dot_mulVec_of_star_mul_self {V : Matrix ι ι ℂ} (hV : star V * V = 1)
    (u v : ι → ℂ) : star (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hV, vecMul_one]

/-- A nonzero coefficient of an eigenvector in the eigenbasis of `hA`
pins the corresponding ordered eigenvalue. -/
private theorem eigenvalue_eq_of_coeff {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ι → ℂ}
    {a : ℝ} (h : A *ᵥ u = (a : ℂ) • u) (i : ι)
    (hi : (star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ u) i ≠ 0) :
    hA.eigenvalues i = a := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hd := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  have comm : star U * A = diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    rw [← hd, Matrix.mul_assoc _ U, hU, Matrix.mul_one]
  have key := congrFun (congrArg (fun M => M *ᵥ u) comm) i
  simp only [← mulVec_mulVec, h, mulVec_smul, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply] at key
  have := mul_right_cancel₀ hi key
  exact Complex.ofReal_injective (by simpa using this.symm)

/-- **Two eigenpairs give two ordered eigenvalues.** Two nonzero orthogonal
eigenvectors of a Hermitian matrix with eigenvalues `a₁, a₂` occupy two
distinct indices of the ordered eigenvalue list (with multiplicity). -/
theorem exists_ne_eigenvalues_of_eigenpairs {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {u₁ u₂ : ι → ℂ} {a₁ a₂ : ℝ} (h₁ : A *ᵥ u₁ = (a₁ : ℂ) • u₁) (h₂ : A *ᵥ u₂ = (a₂ : ℂ) • u₂)
    (n₁ : u₁ ≠ 0) (n₂ : u₂ ≠ 0) (orth : star u₁ ⬝ᵥ u₂ = 0) :
    ∃ i j, i ≠ j ∧ hA.eigenvalues i = a₁ ∧ hA.eigenvalues j = a₂ := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hV : star (star U) * star U = 1 := by
    rw [star_star]; exact hU
  set w₁ := star U *ᵥ u₁
  set w₂ := star U *ᵥ u₂
  have nz {u : ι → ℂ} (hu : u ≠ 0) : star U *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    have := congrArg (fun v => U *ᵥ v) h0
    simpa only [mulVec_mulVec, hU, one_mulVec, mulVec_zero] using this
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (nz n₁)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (nz n₂)
  have ei := eigenvalue_eq_of_coeff hA h₁ i hi
  have ej := eigenvalue_eq_of_coeff hA h₂ j hj
  by_cases ij : i = j
  · subst j
    have orth' : star w₁ ⬝ᵥ w₂ = 0 := by
      rw [dot_mulVec_of_star_mul_self hV]; exact orth
    -- some other index carries a nonzero coefficient of `u₁`
    have : ∃ k, k ≠ i ∧ w₁ k ≠ 0 := by
      by_contra none
      simp only [not_exists, not_and, not_not] at none
      have single : star w₁ ⬝ᵥ w₂ = star (w₁ i) * w₂ i := by
        unfold dotProduct
        refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)
        simp [none k hk]
      rw [single] at orth'
      exact mul_ne_zero (star_ne_zero.mpr hi) hj orth'
    obtain ⟨k, hk, hwk⟩ := this
    exact ⟨k, i, hk, eigenvalue_eq_of_coeff hA h₁ k hwk, ej⟩
  · exact ⟨i, j, ij, ei, ej⟩

/-- Weyl's inequality for ordered eigenvalues, applied to one spacing: two
distinct ordered levels `a₁, a₂` of `A` bound every spacing lower bound of
`H` by `|a₁ - a₂| + 2‖H - A‖`. -/
theorem spacing_le_of_levels {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian)
    {r : ℝ} (close : ‖H - A‖ ≤ r) {a₁ a₂ : ℝ}
    (levels : ∃ i j, i ≠ j ∧ hA.eigenvalues i = a₁ ∧ hA.eigenvalues j = a₂) {δ : ℝ}
    (sep : ∀ i j, i ≠ j → δ ≤ |hH.eigenvalues i - hH.eigenvalues j|) :
    δ ≤ |a₁ - a₂| + 2 * r := by
  obtain ⟨i, j, ij, ei, ej⟩ := levels
  have weyl (k : ι) : |hH.eigenvalues k - hA.eigenvalues k| ≤ r := by
    have := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hH hA 0 k
    simp only [sub_zero, Complex.ofReal_zero, zero_smul] at this
    exact this.trans close
  have wi := abs_le.mp (weyl i)
  have wj := abs_le.mp (weyl j)
  have s := sep i j ij
  rw [ei] at wi
  rw [ej] at wj
  have : |hH.eigenvalues i - hH.eigenvalues j| ≤ |a₁ - a₂| + 2 * r := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (a₁ - a₂)]
    · linarith [le_abs_self (a₁ - a₂)]
  linarith

/-- **Weyl transfer of an eigenpair spacing.** If `H` is within operator norm
`r` of a Hermitian `A` with two nonzero orthogonal eigenvectors of
eigenvalues `a₁, a₂`, then any lower bound `δ` on all spacings of `H`
(with multiplicity) satisfies `δ ≤ |a₁ - a₂| + 2r`. -/
theorem spacing_le_of_eigenpairs {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian)
    {r : ℝ} (close : ‖H - A‖ ≤ r)
    {u₁ u₂ : ι → ℂ} {a₁ a₂ : ℝ} (h₁ : A *ᵥ u₁ = (a₁ : ℂ) • u₁) (h₂ : A *ᵥ u₂ = (a₂ : ℂ) • u₂)
    (n₁ : u₁ ≠ 0) (n₂ : u₂ ≠ 0) (orth : star u₁ ⬝ᵥ u₂ = 0) {δ : ℝ}
    (sep : ∀ i j, i ≠ j → δ ≤ |hH.eigenvalues i - hH.eigenvalues j|) :
    δ ≤ |a₁ - a₂| + 2 * r :=
  spacing_le_of_levels hA hH close (exists_ne_eigenvalues_of_eigenpairs hA h₁ h₂ n₁ n₂ orth) sep

end Abstract

section Tensor

variable {β ρ σ : Type*} [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]

/-- The ideal Hamiltonian on block ⊗ rest. The block label `b` enters only
through the diagonal term `λ_B(b, ctl x)`, where `ctl x` is the control sector
of the rest configuration `x`; `R` is the rest operator, acting trivially on
the block. On the sector `c` this is `λ_B(·, c) ⊗ 1 + 1 ⊗ H_rest(c)` with
`H_rest(c)` the restriction of `R` to that sector. -/
def idealHam (lam : β → σ → ℝ) (ctl : ρ → σ) (R : Matrix ρ ρ ℂ) :
    Matrix (β × ρ) (β × ρ) ℂ :=
  diagonal (fun p => (lam p.1 (ctl p.2) : ℂ)) + (1 : Matrix β β ℂ) ⊗ₖ R

omit [Fintype β] [Fintype ρ] in
theorem idealHam_isHermitian (lam : β → σ → ℝ) (ctl : ρ → σ) {R : Matrix ρ ρ ℂ}
    (hR : R.IsHermitian) : (idealHam lam ctl R).IsHermitian := by
  apply IsHermitian.add
  · unfold IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
    funext p
    simp
  · unfold IsHermitian
    rw [conjTranspose_kronecker, conjTranspose_one, hR.eq]

/-- The product vector `e_b ⊗ v`. -/
def blockVec (b : β) (v : ρ → ℂ) : β × ρ → ℂ := fun p => if p.1 = b then v p.2 else 0

omit [Fintype β] [Fintype ρ] [DecidableEq ρ] in
theorem blockVec_ne_zero (b : β) {v : ρ → ℂ} (hv : v ≠ 0) : blockVec b v ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  intro h0
  apply hx
  have := congrFun h0 (b, x)
  simpa [blockVec] using this

omit [DecidableEq ρ] in
theorem blockVec_orth {b b' : β} (hb : b ≠ b') (v : ρ → ℂ) :
    star (blockVec b v) ⬝ᵥ blockVec b' v = 0 := by
  unfold dotProduct
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : p.1 = b
  · have h' : p.1 ≠ b' := h ▸ hb
    simp [blockVec, h']
  · simp [blockVec, h]

/-- An eigenvector of the rest operator inside one control sector gives an
eigenvector `e_b ⊗ v` of the ideal Hamiltonian for every block label `b`. -/
theorem idealHam_mulVec_blockVec (lam : β → σ → ℝ) (ctl : ρ → σ) {R : Matrix ρ ρ ℂ}
    {v : ρ → ℂ} {μ : ℝ} {c : σ} (hRv : R *ᵥ v = (μ : ℂ) • v)
    (supp : ∀ x, ctl x ≠ c → v x = 0) (b : β) :
    idealHam lam ctl R *ᵥ blockVec b v = ((lam b c + μ : ℝ) : ℂ) • blockVec b v := by
  funext p
  obtain ⟨b', x⟩ := p
  have kr : ((1 : Matrix β β ℂ) ⊗ₖ R *ᵥ blockVec b v) (b', x) =
      if b' = b then (R *ᵥ v) x else 0 := by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
      blockVec]
    by_cases hb : b' = b
    · subst hb
      simp
    · simp [hb]
  simp only [idealHam, add_mulVec, Pi.add_apply, mulVec_diagonal, kr, Pi.smul_apply,
    smul_eq_mul]
  by_cases hb : b' = b
  · subst hb
    simp only [blockVec, ↓reduceIte, hRv, Pi.smul_apply, smul_eq_mul]
    by_cases hx : ctl x = c
    · rw [hx]; push_cast; ring
    · simp [supp x hx]
  · simp [blockVec, hb]

/-- A rest operator that does not mix control sectors has an eigenvector
inside every nonempty sector. -/
theorem exists_sector_eigenvector {ctl : ρ → σ} {R : Matrix ρ ρ ℂ} (hR : R.IsHermitian)
    (hsec : ∀ x y, ctl x ≠ ctl y → R x y = 0) (x₀ : ρ) :
    ∃ (v : ρ → ℂ) (μ : ℝ), v ≠ 0 ∧ (∀ x, ctl x ≠ ctl x₀ → v x = 0) ∧
      R *ᵥ v = (μ : ℂ) • v := by
  classical
  let S := {x // ctl x = ctl x₀}
  let Rc : Matrix S S ℂ := R.submatrix Subtype.val Subtype.val
  have hRc : Rc.IsHermitian := hR.submatrix _
  let k : S := ⟨x₀, rfl⟩
  let w : S → ℂ := ⇑(hRc.eigenvectorBasis k)
  have hw : Rc *ᵥ w = (hRc.eigenvalues k : ℂ) • w := by
    rw [hRc.mulVec_eigenvectorBasis k, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have wne : w ≠ 0 := by
    intro h0
    have := hRc.star_eigenvectorUnitary_mulVec k
    change _ *ᵥ w = _ at this
    rw [h0, mulVec_zero] at this
    have := congrFun this k
    simp at this
  let v : ρ → ℂ := fun x => if h : ctl x = ctl x₀ then w ⟨x, h⟩ else 0
  refine ⟨v, hRc.eigenvalues k, ?_, fun x hx => by simp [v, hx], ?_⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp wne
    intro h0
    apply hs
    have := congrFun h0 s.1
    simpa [v, s.2] using this
  · have sum (x : ρ) : (R *ᵥ v) x = ∑ y : S, R x y * w y := by
      simp only [mulVec, dotProduct, v, mul_dite, mul_zero]
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      exact Finset.sum_bij (fun y _ => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
    funext x
    rw [sum x, Pi.smul_apply, smul_eq_mul]
    by_cases hx : ctl x = ctl x₀
    · have := congrFun hw ⟨x, hx⟩
      simp only [Rc, mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at this
      simp [v, hx, this]
    · have zero : ∀ y : S, R x y.1 * w y = 0 := fun y => by
        rw [hsec x y.1 (fun h => hx (h.trans y.2)), zero_mul]
      simp [Finset.sum_eq_zero fun y _ => zero y, v, hx]

end Tensor

section Bridge

variable {ι β ρ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype ρ] [DecidableEq ρ]

/-- The ideal Hamiltonian relabelled by `e : ι ≃ β × ρ` and seen in the frame
of the unitary `U`: the matrix `U H_ideal U†` on the physical index type. -/
def framedIdeal (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) (lam : β → σ → ℝ) (ctl : ρ → σ)
    (R : Matrix ρ ρ ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * (idealHam lam ctl R).submatrix e e * star (U : Matrix ι ι ℂ)

omit [Fintype β] [Fintype ρ] in
theorem framedIdeal_isHermitian (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) (lam : β → σ → ℝ)
    (ctl : ρ → σ) {R : Matrix ρ ρ ℂ} (hR : R.IsHermitian) :
    (framedIdeal e U lam ctl R).IsHermitian := by
  unfold framedIdeal
  rw [star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _ ((idealHam_isHermitian lam ctl hR).submatrix _)

omit [DecidableEq β] [DecidableEq ρ] in
private theorem transport_mulVec (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ)
    {M : Matrix (β × ρ) (β × ρ) ℂ} {w : β × ρ → ℂ} {a : ℂ} (h : M *ᵥ w = a • w) :
    ((U : Matrix ι ι ℂ) * M.submatrix e e * star (U : Matrix ι ι ℂ)) *ᵥ
      ((U : Matrix ι ι ℂ) *ᵥ (w ∘ e)) = a • ((U : Matrix ι ι ℂ) *ᵥ (w ∘ e)) := by
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.coe_star_mul_self,
    Matrix.mul_one, ← mulVec_mulVec, submatrix_mulVec_equiv, ← mulVec_smul]
  congr 1
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, h]
  rfl

omit [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ] in
private theorem transport_ne (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) {w : β × ρ → ℂ}
    (hw : w ≠ 0) : (U : Matrix ι ι ℂ) *ᵥ (w ∘ e) ≠ 0 := by
  intro h0
  apply hw
  have h1 := congrArg (fun v => star (U : Matrix ι ι ℂ) *ᵥ v) h0
  simp only [mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec, mulVec_zero] at h1
  funext p
  simpa using congrFun h1 (e.symm p)

omit [DecidableEq β] [DecidableEq ρ] in
private theorem transport_orth (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) (w₁ w₂ : β × ρ → ℂ) :
    star ((U : Matrix ι ι ℂ) *ᵥ (w₁ ∘ e)) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ (w₂ ∘ e)) =
      star w₁ ⬝ᵥ w₂ := by
  rw [dot_mulVec_of_star_mul_self (Unitary.coe_star_mul_self U)]
  unfold dotProduct
  exact Equiv.sum_comp e (fun p => star w₁ p * w₂ p)

/-- **Block levels of the ideal Hamiltonian.** For every rest configuration
`x` (fixing the control sector `ctl x`) and every two block labels `b ≠ b'`,
the framed ideal Hamiltonian has two distinct ordered eigenvalues (with
multiplicity) `λ_B(b, ctl x) + μ` and `λ_B(b', ctl x) + μ`, for one common
eigenvalue `μ` of the rest operator in that sector. -/
theorem exists_block_levels (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) (lam : β → σ → ℝ)
    (ctl : ρ → σ) {R : Matrix ρ ρ ℂ} (hR : R.IsHermitian)
    (hsec : ∀ x y, ctl x ≠ ctl y → R x y = 0) (hA : (framedIdeal e U lam ctl R).IsHermitian)
    {b b' : β} (hb : b ≠ b') (x : ρ) :
    ∃ μ : ℝ, ∃ i j, i ≠ j ∧ hA.eigenvalues i = lam b (ctl x) + μ ∧
      hA.eigenvalues j = lam b' (ctl x) + μ := by
  obtain ⟨v, μ, vne, supp, hv⟩ := exists_sector_eigenvector (ctl := ctl) hR hsec x
  refine ⟨μ, exists_ne_eigenvalues_of_eigenpairs hA
    (transport_mulVec e U (idealHam_mulVec_blockVec lam ctl hv supp b))
    (transport_mulVec e U (idealHam_mulVec_blockVec lam ctl hv supp b'))
    (transport_ne e U (blockVec_ne_zero b vne)) (transport_ne e U (blockVec_ne_zero b' vne))
    ?_⟩
  rw [transport_orth]
  exact blockVec_orth hb v

/-- **The LLA bridge, matrix form.** If `H` is within operator norm `r` of
`U (λ_B ⊗ 1 + 1 ⊗ H_rest) U†` and all spacings of `H` (with multiplicity) are
at least `δ`, then every block gap in every control sector is at least
`δ - 2r`. -/
theorem block_gap_of_spacing (e : ι ≃ β × ρ) (U : unitaryGroup ι ℂ) (lam : β → σ → ℝ)
    (ctl : ρ → σ) {R : Matrix ρ ρ ℂ} (hR : R.IsHermitian)
    (hsec : ∀ x y, ctl x ≠ ctl y → R x y = 0) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {r δ : ℝ} (close : ‖H - framedIdeal e U lam ctl R‖ ≤ r)
    (sep : ∀ i j, i ≠ j → δ ≤ |hH.eigenvalues i - hH.eigenvalues j|)
    {b b' : β} (hb : b ≠ b') (x : ρ) :
    δ - 2 * r ≤ |lam b (ctl x) - lam b' (ctl x)| := by
  have hA := framedIdeal_isHermitian e U lam ctl hR
  obtain ⟨μ, levels⟩ := exists_block_levels e U lam ctl hR hsec hA hb x
  have := spacing_le_of_levels hA hH close levels sep
  rw [show lam b (ctl x) + μ - (lam b' (ctl x) + μ) = lam b (ctl x) - lam b' (ctl x) by ring]
    at this
  linarith

end Bridge

section Box

variable {β ρ σ : Type*} [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]

/-- **The LLA bridge for `HeavyTail.HasGap`.** If `H = U H_ideal U† + E` with
`‖E‖ ≤ r` and `HasGap H δ`, then for every control sector that occurs and
every two block labels, `δ - 2r ≤ |λ_B(b,c) - λ_B(b',c)|`. -/
theorem block_gap_of_hasGap {n : ℕ} (e : MBL.Config n ≃ β × ρ)
    (U : unitaryGroup (MBL.Config n) ℂ) (lam : β → σ → ℝ) (ctl : ρ → σ) {R : Matrix ρ ρ ℂ}
    (hR : R.IsHermitian) (hsec : ∀ x y, ctl x ≠ ctl y → R x y = 0) {H E : MBL.Op n}
    (form : H = framedIdeal e U lam ctl R + E) {r δ : ℝ} (hE : ‖E‖ ≤ r)
    (gap : HeavyTail.HasGap H δ) {b b' : β} (hb : b ≠ b') (x : ρ) :
    δ - 2 * r ≤ |lam b (ctl x) - lam b' (ctl x)| := by
  obtain ⟨hH, sep⟩ := gap
  refine block_gap_of_spacing e U lam ctl hR hsec hH ?_ sep hb x
  rwa [form, add_sub_cancel_left]

/-- The same for Imbrie's physical box Hamiltonian. The frame `U`, the block
labels and the remainder `E` are hypotheses; nothing here constructs them. -/
theorem boxHam_block_gap {n : ℕ} (γ : ℝ) (ω : Disorder) (o : ℤ)
    (e : MBL.Config n ≃ β × ρ) (U : unitaryGroup (MBL.Config n) ℂ) (lam : β → σ → ℝ)
    (ctl : ρ → σ) {R : Matrix ρ ρ ℂ} (hR : R.IsHermitian)
    (hsec : ∀ x y, ctl x ≠ ctl y → R x y = 0) {E : MBL.Op n}
    (form : boxHam γ ω o n = framedIdeal e U lam ctl R + E) {r δ : ℝ} (hE : ‖E‖ ≤ r)
    (gap : HeavyTail.HasGap (boxHam γ ω o n) δ) {b b' : β} (hb : b ≠ b') (x : ρ) :
    δ - 2 * r ≤ |lam b (ctl x) - lam b' (ctl x)| :=
  block_gap_of_hasGap e U lam ctl hR hsec form hE gap hb x

end Box

section Example

/-- Relabelling of a single two-level block with a trivial rest. -/
def exampleEquiv : Fin 2 ≃ Fin 2 × Unit := (Equiv.prodPUnit (Fin 2)).symm

/-- Block energies `λ_B(b) = b`, one control sector. -/
def exampleLam : Fin 2 → Unit → ℝ := fun b _ => ((b : ℕ) : ℝ)

/-- **Non-vacuity and sharpness.** For a two-level block with trivial rest
(`R = 0`, `U = 1`) and `H = H_ideal` (`r = 0`), every hypothesis of
`block_gap_of_spacing` holds with `δ = 1 > 0`, and its conclusion
`1 - 2·0 ≤ |λ_B(0) - λ_B(1)| = 1` is attained. -/
theorem example_hypotheses_hold :
    ∃ hH : (framedIdeal exampleEquiv 1 exampleLam id (0 : Matrix Unit Unit ℂ)).IsHermitian,
      (∀ i j, i ≠ j → (1 : ℝ) ≤ |hH.eigenvalues i - hH.eigenvalues j|) ∧
      ‖framedIdeal exampleEquiv 1 exampleLam id (0 : Matrix Unit Unit ℂ) -
        framedIdeal exampleEquiv 1 exampleLam id (0 : Matrix Unit Unit ℂ)‖ ≤ 0 ∧
      |exampleLam 0 () - exampleLam 1 ()| = 1 - 2 * 0 := by
  have hR : (0 : Matrix Unit Unit ℂ).IsHermitian := isHermitian_zero
  let hH := framedIdeal_isHermitian exampleEquiv 1 exampleLam id hR
  refine ⟨hH, ?_, by simp, by simp [exampleLam]⟩
  obtain ⟨μ, i, j, ij, ei, ej⟩ := exists_block_levels exampleEquiv 1 exampleLam id hR
    (fun _ _ h => absurd rfl h) hH (b := 0) (b' := 1) (by decide) ()
  simp only [exampleLam] at ei ej
  intro i' j' h'
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all

end Example

end ImbrieModel.LLABridge
