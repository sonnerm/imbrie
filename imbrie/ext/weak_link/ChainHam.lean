import imbrie.ext.weak_link.Chain
import imbrie.ext.anderson.Majorana
import imbrie.ext.common.SiteOps

/-!
Elementary properties of the chain Hamiltonian `chainHam` and of the bond terms `bondTerm`:
Hermiticity, locality in the parameters, linearity, norm bounds, and the diagonal case.
-/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace WeakLink

/-! ### Auxiliary lemmas -/

private theorem isHermitian_real_smul {L : ℕ} (r : ℝ) {A : Op L} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

private theorem isHermitian_siteOp_pauli {L : ℕ} (i : Fin L) (α : Fin 3) :
    (siteOp i (pauli α)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Matrix.star_eq_conjTranspose, Anderson.star_siteOp, Anderson.star_pauli]

private theorem isHermitian_pair {L : ℕ} {i j : Fin L} (hij : i ≠ j) (α : Fin 3) :
    (siteOp i (pauli α) * siteOp j (pauli α)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, (isHermitian_siteOp_pauli i α).eq,
    (isHermitian_siteOp_pauli j α).eq]
  exact (Anderson.siteOp_commute hij _ _).symm

private theorem isHermitian_finset_sum {L : ℕ} {ι : Type*} (S : Finset ι) (A : ι → Op L)
    (hA : ∀ i ∈ S, (A i).IsHermitian) : (∑ i ∈ S, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

private theorem isHermitian_real_sum {L : ℕ} (g : Fin 3 → ℝ) (X : Fin 3 → Op L)
    (hX : ∀ α, (X α).IsHermitian) : (∑ α : Fin 3, (g α : ℂ) • X α).IsHermitian :=
  isHermitian_finset_sum _ _ fun α _ => isHermitian_real_smul _ (hX α)

private theorem norm_real_sum_le {L : ℕ} (g : Fin 3 → ℝ) (X : Fin 3 → Op L)
    (hg : ∀ α, |g α| ≤ 1) (hX : ∀ α, ‖X α‖ ≤ 1) :
    ‖∑ α : Fin 3, (g α : ℂ) • X α‖ ≤ 3 := by
  calc ‖∑ α : Fin 3, (g α : ℂ) • X α‖
      ≤ ∑ α : Fin 3, ‖(g α : ℂ) • X α‖ := norm_sum_le _ _
    _ ≤ ∑ _α : Fin 3, (1 : ℝ) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |g α| * ‖X α‖ ≤ 1 * 1 := mul_le_mul (hg α) (hX α) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = 3 := by simp

private theorem norm_pair_le {L : ℕ} (i j : Fin L) (α : Fin 3) :
    ‖siteOp i (pauli α) * siteOp j (pauli α)‖ ≤ 1 := by
  calc ‖siteOp i (pauli α) * siteOp j (pauli α)‖
      ≤ ‖siteOp i (pauli α)‖ * ‖siteOp j (pauli α)‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (Anderson.norm_siteOp_pauli_le i α)
        (Anderson.norm_siteOp_pauli_le j α) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! ### Hermiticity -/

theorem chainHam_isHermitian (m : ℕ) (f : ℕ → Fin 3 → ℝ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) :
    (chainHam m f c e).IsHermitian := by
  unfold chainHam
  refine isHermitian_finset_sum _ _ fun i _ => Matrix.IsHermitian.add ?_ ?_
  · exact isHermitian_real_sum _ _ fun α => isHermitian_siteOp_pauli i α
  · by_cases h : i.val + 1 < m
    · simp only [h, ↓reduceDIte]
      refine isHermitian_real_smul _ (isHermitian_real_sum _ _ fun α => isHermitian_pair ?_ α)
      intro hij
      have := congrArg Fin.val hij
      simp at this
    · simp only [h, ↓reduceDIte]
      exact Matrix.isHermitian_zero

theorem bondTerm_isHermitian (L : ℕ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) (j : ℕ) :
    (bondTerm L c e j).IsHermitian := by
  unfold bondTerm
  by_cases h : j + 1 < L
  · simp only [h, ↓reduceDIte]
    refine isHermitian_real_smul _ (isHermitian_real_sum _ _ fun α => isHermitian_pair ?_ α)
    intro hij
    have := congrArg Fin.val hij
    simp at this
  · simp only [h, ↓reduceDIte]
    exact Matrix.isHermitian_zero

/-! ### Dependence on the parameters -/

/-- The chain Hamiltonian only sees the parameters of its own sites and bonds. -/
theorem chainHam_congr (m : ℕ) {f f' : ℕ → Fin 3 → ℝ} {c c' : ℕ → ℝ} {e e' : ℕ → Fin 3 → ℝ}
    (hf : ∀ k, k < m → f k = f' k) (hc : ∀ k, k + 1 < m → c k = c' k)
    (he : ∀ k, k + 1 < m → e k = e' k) :
    chainHam m f c e = chainHam m f' c' e' := by
  unfold chainHam
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf i.val i.isLt]
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte, hc _ h, he _ h]
  · simp only [h, ↓reduceDIte]

/-- Linearity in the fields and exchanges, at fixed bond strengths. -/
theorem chainHam_add (m : ℕ) (f f' : ℕ → Fin 3 → ℝ) (c : ℕ → ℝ) (e e' : ℕ → Fin 3 → ℝ) :
    chainHam m (fun k α => f k α + f' k α) c (fun k α => e k α + e' k α) =
      chainHam m f c e + chainHam m f' c e' := by
  unfold chainHam
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, smul_add]
    abel
  · simp only [h, ↓reduceDIte, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, add_zero]

theorem chainHam_smul (m : ℕ) (s : ℝ) (f : ℕ → Fin 3 → ℝ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) :
    chainHam m (fun k α => s * f k α) c (fun k α => s * e k α) = (s : ℂ) • chainHam m f c e := by
  unfold chainHam
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.ofReal_mul, mul_smul]
  · by_cases h : i.val + 1 < m
    · simp only [h, ↓reduceDIte]
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.ofReal_mul, mul_smul, smul_comm (c i.val : ℂ) (s : ℂ)]
    · simp only [h, ↓reduceDIte, smul_zero]

/-! ### Norm bounds -/

theorem norm_bondTerm_le (L : ℕ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) (j : ℕ)
    (he : ∀ α, |e j α| ≤ 1) : ‖bondTerm L c e j‖ ≤ 3 * |c j| := by
  unfold bondTerm
  by_cases h : j + 1 < L
  · simp only [h, ↓reduceDIte]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_real_sum_le _ _ he fun α => norm_pair_le _ _ α) (abs_nonneg _)
  · simp only [h, ↓reduceDIte, norm_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)

theorem norm_chainHam_le (m : ℕ) (f : ℕ → Fin 3 → ℝ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ)
    (hf : ∀ k α, |f k α| ≤ 1) (hc : ∀ k, |c k| ≤ 1) (he : ∀ k α, |e k α| ≤ 1) :
    ‖chainHam m f c e‖ ≤ 6 * m := by
  unfold chainHam
  refine (norm_sum_le _ _).trans ?_
  have hsite : ∀ i : Fin m,
      ‖(∑ α : Fin 3, (f i.val α : ℂ) • siteOp i (pauli α)) +
        (if h : i.val + 1 < m then
          (c i.val : ℂ) •
            ∑ α : Fin 3, (e i.val α : ℂ) •
              (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
        else 0)‖ ≤ 6 := by
    intro i
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ α : Fin 3, (f i.val α : ℂ) • siteOp i (pauli α)‖ ≤ 3 :=
      norm_real_sum_le _ _ (hf i.val) fun α => Anderson.norm_siteOp_pauli_le i α
    have h2 : ‖(if h : i.val + 1 < m then
          (c i.val : ℂ) •
            ∑ α : Fin 3, (e i.val α : ℂ) •
              (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
        else (0 : Op m))‖ ≤ 3 := by
      by_cases h : i.val + 1 < m
      · simp only [h, ↓reduceDIte]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |c i.val| * ‖∑ α : Fin 3, (e i.val α : ℂ) •
                (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))‖
            ≤ 1 * 3 := mul_le_mul (hc _)
              (norm_real_sum_le _ _ (he i.val) fun α => norm_pair_le _ _ α)
              (norm_nonneg _) zero_le_one
          _ = 3 := one_mul 3
      · simp only [h, ↓reduceDIte, norm_zero]
        norm_num
    linarith
  calc ∑ i : Fin m, ‖(∑ α : Fin 3, (f i.val α : ℂ) • siteOp i (pauli α)) +
        (if h : i.val + 1 < m then
          (c i.val : ℂ) •
            ∑ α : Fin 3, (e i.val α : ℂ) •
              (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
        else 0)‖
      ≤ ∑ _i : Fin m, (6 : ℝ) := Finset.sum_le_sum fun i _ => hsite i
    _ = 6 * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-! ### The diagonal case -/

/-- With fields along `z` only and no exchange the chain is diagonal. -/
theorem chainHam_diagonal (m : ℕ) (a : ℕ → ℝ) (c : ℕ → ℝ) :
    chainHam m (fun k α => if α = 2 then a k else 0) c (fun _ _ => 0) =
      Matrix.diagonal (fun s : Config m =>
        ((∑ k : Fin m, a k.val * (if s k = 1 then -1 else 1) : ℝ) : ℂ)) := by
  unfold chainHam
  have hsite : ∀ i : Fin m,
      ((∑ α : Fin 3, (((if α = 2 then a i.val else 0 : ℝ)) : ℂ) • siteOp i (pauli α)) +
        (if h : i.val + 1 < m then
          (c i.val : ℂ) •
            ∑ α : Fin 3, ((0 : ℝ) : ℂ) •
              (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
        else 0)) =
      Matrix.diagonal (fun s : Config m => ((a i.val * (if s i = 1 then -1 else 1) : ℝ) : ℂ)) := by
    intro i
    have hb : (if h : i.val + 1 < m then
          (c i.val : ℂ) •
            ∑ α : Fin 3, ((0 : ℝ) : ℂ) •
              (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
        else (0 : Op m)) = 0 := by
      split_ifs <;> simp
    have h0 : ((0 : Fin 3) = 2) = False := by decide
    have h1 : ((1 : Fin 3) = 2) = False := by decide
    rw [hb, add_zero, Fin.sum_univ_three, Anderson.siteOp_pauli_two]
    simp only [h0, h1, ↓reduceIte, Complex.ofReal_zero, zero_smul, zero_add]
    ext s t
    by_cases hst : s = t
    · subst hst
      by_cases hs : s i = 1 <;> simp [Anderson.zsign, hs]
    · simp [Matrix.diagonal_apply_ne _ hst]
  rw [Finset.sum_congr rfl fun i _ => hsite i]
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hst]

end WeakLink