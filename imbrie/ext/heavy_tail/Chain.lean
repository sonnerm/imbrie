import imbrie.ext.heavy_tail.Model
import imbrie.ext.weak_link.Tensor
import imbrie.ext.anderson.Majorana
import imbrie.ext.common.SiteOps

/-!
# The chain in the frame where every field points along `z`

`chain n F A B = ∑_k F_k σ^z_k + ∑_k ζ_k ζ_{k+1}` with `ζ_k = A_k σ^z_k + B_k σ^x_k`.
A site with `B_k = 0` is classical: the chain commutes with `σ^z_k`.
-/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

open WeakLink (blockOp)

/-- The field term of site `k` (zero if `k ≥ n`). -/
def siteT (n : ℕ) (F : ℕ → ℝ) (k : ℕ) : Op n :=
  if h : k < n then (F k : ℂ) • siteOp ⟨k, h⟩ (pauli 2) else 0

/-- The term of the bond `(k, k+1)` (zero if `k + 1 ≥ n`). -/
def bondT (n : ℕ) (A B : ℕ → ℝ) (k : ℕ) : Op n :=
  if h : k + 1 < n then
    siteOp ⟨k, by omega⟩ (zeta (A k) (B k)) * siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1)))
  else 0

/-- Open chain of `n` sites with `z` fields `F` and bond operators `ζ_k ζ_{k+1}`. -/
def chain (n : ℕ) (F A B : ℕ → ℝ) : Op n :=
  ∑ k ∈ Finset.range n, (siteT n F k + bondT n A B k)

theorem siteOp_zeta {n : ℕ} (i : Fin n) (a b : ℝ) :
    siteOp i (zeta a b) = (a : ℂ) • siteOp i (pauli 2) + (b : ℂ) • siteOp i (pauli 0) := by
  rw [zeta, Anderson.siteOp_add, Anderson.siteOp_smul, Anderson.siteOp_smul]

theorem norm_siteOp_zeta_le {n : ℕ} (i : Fin n) (a b : ℝ) :
    ‖siteOp i (zeta a b)‖ ≤ |a| + |b| := by
  rw [siteOp_zeta]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le i 2)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le i 0)

theorem isHermitian_siteOp_zeta {n : ℕ} (i : Fin n) (a b : ℝ) :
    (siteOp i (zeta a b)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [siteOp_zeta, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, Anderson.star_siteOp,
    Anderson.star_siteOp, Anderson.star_pauli, Anderson.star_pauli, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]

theorem siteT_isHermitian (n : ℕ) (F : ℕ → ℝ) (k : ℕ) : (siteT n F k).IsHermitian := by
  unfold siteT
  split_ifs with h
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, Anderson.star_siteOp,
      Anderson.star_pauli, Complex.star_def, Complex.conj_ofReal]
  · exact Matrix.isHermitian_zero

theorem bondT_isHermitian (n : ℕ) (A B : ℕ → ℝ) (k : ℕ) : (bondT n A B k).IsHermitian := by
  unfold bondT
  split_ifs with h
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, (isHermitian_siteOp_zeta _ _ _).eq,
      (isHermitian_siteOp_zeta _ _ _).eq]
    refine Anderson.siteOp_commute ?_ _ _
    intro e
    have := congrArg Fin.val e
    simp at this
  · exact Matrix.isHermitian_zero

theorem chain_isHermitian (n : ℕ) (F A B : ℕ → ℝ) : (chain n F A B).IsHermitian := by
  unfold chain Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_add, (siteT_isHermitian n F k).eq, (bondT_isHermitian n A B k).eq]

/-- The chain only sees the parameters of its own sites. -/
theorem chain_congr (n : ℕ) {F F' A A' B B' : ℕ → ℝ} (hF : ∀ k, k < n → F k = F' k)
    (hA : ∀ k, k < n → A k = A' k) (hB : ∀ k, k < n → B k = B' k) :
    chain n F A B = chain n F' A' B' := by
  unfold chain
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  congr 1
  · simp only [siteT, hk', ↓reduceDIte, hF k hk']
  · unfold bondT
    split_ifs with h
    · rw [hA k hk', hB k hk', hA (k + 1) h, hB (k + 1) h]
    · rfl

/-- Changing the fields changes the chain by a sum of `σ^z`. -/
theorem chain_field (n : ℕ) (F F' A B : ℕ → ℝ) :
    chain n F A B = chain n F' A B + ∑ k ∈ Finset.range n, siteT n (fun j => F j - F' j) k := by
  unfold chain
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  simp only [siteT, hk', ↓reduceDIte, Complex.ofReal_sub, sub_smul]
  abel

theorem norm_siteT_le (n : ℕ) (F : ℕ → ℝ) (k : ℕ) : ‖siteT n F k‖ ≤ |F k| := by
  unfold siteT
  split_ifs with h
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le _ 2)
  · rw [norm_zero]; exact abs_nonneg _

theorem norm_bondT_le (n : ℕ) (A B : ℕ → ℝ) (hA : ∀ k, |A k| ≤ 1) (hB : ∀ k, |B k| ≤ 1)
    (k : ℕ) : ‖bondT n A B k‖ ≤ 4 := by
  unfold bondT
  split_ifs with h
  · refine (norm_mul_le _ _).trans ?_
    have h1 := norm_siteOp_zeta_le (⟨k, by omega⟩ : Fin n) (A k) (B k)
    have h2 := norm_siteOp_zeta_le (⟨k + 1, h⟩ : Fin n) (A (k + 1)) (B (k + 1))
    have := hA k; have := hB k; have := hA (k + 1); have := hB (k + 1)
    nlinarith [norm_nonneg (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B k))),
      norm_nonneg (siteOp (⟨k + 1, h⟩ : Fin n) (zeta (A (k + 1)) (B (k + 1))))]
  · rw [norm_zero]; norm_num

/-- Norm bound for bounded fields. -/
theorem norm_chain_le (n : ℕ) (F A B : ℕ → ℝ) (M : ℝ) (hF : ∀ k, k < n → |F k| ≤ M)
    (hA : ∀ k, |A k| ≤ 1) (hB : ∀ k, |B k| ≤ 1) : ‖chain n F A B‖ ≤ n * (M + 4) := by
  unfold chain
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ Finset.range n, ‖siteT n F k + bondT n A B k‖ ≤ M + 4 := fun k hk =>
    (norm_add_le _ _).trans (add_le_add ((norm_siteT_le n F k).trans
      (hF k (Finset.mem_range.mp hk))) (norm_bondT_le n A B hA hB k))
  exact (Finset.sum_le_sum this).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- Switching off the transverse parts `B` at some sites changes the chain by at most four
times the total amount switched off. -/
theorem norm_chain_sub_le (n : ℕ) (F A B B' : ℕ → ℝ) (ε : ℝ) (hA : ∀ k, |A k| ≤ 1)
    (hB : ∀ k, |B k| ≤ 1) (hB' : ∀ k, |B' k| ≤ 1) (hε : ∀ k, |B k - B' k| ≤ ε) :
    ‖chain n F A B - chain n F A B'‖ ≤ n * (4 * ε) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  unfold chain
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      ‖siteT n F k + bondT n A B k - (siteT n F k + bondT n A B' k)‖ ≤ 4 * ε := by
    intro k _
    rw [add_sub_add_left_eq_sub]
    unfold bondT
    split_ifs with h
    · have hd (j : Fin n) : ‖siteOp j (zeta (A j.val) (B j.val)) -
          siteOp j (zeta (A j.val) (B' j.val))‖ ≤ ε := by
        rw [siteOp_zeta, siteOp_zeta, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le j 0)).trans
          (hε _)
      have e : siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B k)) *
            siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))) -
          siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k)) *
            siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B' (k + 1))) =
          (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B k)) -
              siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k))) *
            siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))) +
          siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k)) *
            (siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))) -
              siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B' (k + 1)))) := by
        noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := hd ⟨k, by omega⟩
      have h2 := hd ⟨k + 1, h⟩
      have h3 := norm_siteOp_zeta_le (⟨k + 1, h⟩ : Fin n) (A (k + 1)) (B (k + 1))
      have h4 := norm_siteOp_zeta_le (⟨k, by omega⟩ : Fin n) (A k) (B' k)
      have := hA k; have := hB' k; have := hA (k + 1); have := hB (k + 1)
      have m1 := norm_mul_le (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B k)) -
          siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k)))
        (siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))))
      have m2 := norm_mul_le (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k)))
        (siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))) -
          siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B' (k + 1))))
      nlinarith [norm_nonneg (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B k)) -
          siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k))),
        norm_nonneg (siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B (k + 1))) -
          siteOp ⟨k + 1, h⟩ (zeta (A (k + 1)) (B' (k + 1)))),
        norm_nonneg (siteOp (⟨k + 1, h⟩ : Fin n) (zeta (A (k + 1)) (B (k + 1)))),
        norm_nonneg (siteOp (⟨k, by omega⟩ : Fin n) (zeta (A k) (B' k)))]
    · rw [sub_self, norm_zero]; positivity
  exact (Finset.sum_le_sum hterm).trans_eq (by simp)

/-- A site without transverse part is classical. -/
theorem chain_commute_z (n : ℕ) (F A B : ℕ → ℝ) (c : Fin n) (hc : B c.val = 0) :
    Commute (chain n F A B) (siteOp c (pauli 2)) := by
  have hz (j : Fin n) (a b : ℝ) (hb : j = c → b = 0) :
      Commute (siteOp j (zeta a b)) (siteOp c (pauli 2)) := by
    by_cases hj : j = c
    · subst hj
      rw [siteOp_zeta, hb rfl]
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact (Commute.refl _).smul_left _
    · exact Anderson.siteOp_commute hj _ _
  unfold chain
  refine Commute.sum_left _ _ _ fun k _ => Commute.add_left ?_ ?_
  · unfold siteT
    split_ifs with h
    · refine Commute.smul_left ?_ _
      by_cases hj : (⟨k, h⟩ : Fin n) = c
      · rw [hj]; exact Commute.refl _
      · exact Anderson.siteOp_commute hj _ _
    · exact Commute.zero_left _
  · unfold bondT
    split_ifs with h
    · refine Commute.mul_left (hz _ _ _ ?_) (hz _ _ _ ?_)
      · intro e; rw [← hc, ← e]
      · intro e; rw [← hc, ← e]
    · exact Commute.zero_left _

/-- A sum of `σ^z` is diagonal. -/
theorem sum_siteT_eq_diagonal (n : ℕ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, siteT n w k =
      Matrix.diagonal (fun s : Config n => ∑ k : Fin n, (w k.val : ℂ) * Anderson.zsign (s k)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => siteT n w k) n]
  have h (k : Fin n) : siteT n w k.val =
      Matrix.diagonal (fun s : Config n => (w k.val : ℂ) * Anderson.zsign (s k)) := by
    simp only [siteT, k.isLt, ↓reduceDIte, Fin.eta, Anderson.siteOp_pauli_two]
    ext s t
    by_cases hst : s = t
    · subst hst; simp
    · simp [Matrix.diagonal_apply_ne _ hst]
  simp only [h]
  ext s t
  by_cases hst : s = t
  · subst hst; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hst]

end HeavyTail
