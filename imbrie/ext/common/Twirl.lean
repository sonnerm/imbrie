import imbrie.ext.common.SiteOps

/-!
# Locality from small commutators with exterior Pauli operators

The normalized partial trace `MBL.localize S` over the complement of `S` is a composition of
single-site traces, and each single-site trace is a composition of two Pauli averages
(`B ↦ (B + P B P) / 2` for `P = X_j, Z_j`). Consequently

`‖A - localize S A‖ ≤ ∑ j ∈ Sᶜ, (‖[A, X_j]‖ + ‖[A, Z_j]‖) / 2`,

which is `Anderson.opNorm_sub_localize_le`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson

open MBL MFI

/-! ### Pauli averages -/

/-- Average of `B` and its conjugate by `P`. -/
def avg {L : ℕ} (P B : Op L) : Op L := (1 / 2 : ℂ) • (B + P * B * P)

theorem norm_avg_le {L : ℕ} (P B : Op L) (hP : ‖P‖ ≤ 1) : ‖avg P B‖ ≤ ‖B‖ := by
  have h1 : ‖P * B * P‖ ≤ ‖B‖ :=
    calc ‖P * B * P‖ ≤ ‖P * B‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ (‖P‖ * ‖B‖) * ‖P‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * ‖B‖) * 1 := by gcongr
      _ = ‖B‖ := by ring
  have h2 := norm_add_le B (P * B * P)
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  unfold avg
  rw [norm_smul, h3]
  linarith

theorem avg_sub {L : ℕ} (P A B : Op L) : avg P (A - B) = avg P A - avg P B := by
  unfold avg
  rw [mul_sub, sub_mul]
  module

theorem norm_sub_avg_le {L : ℕ} (P A : Op L) (hP : ‖P‖ ≤ 1) (hPP : P * P = 1) :
    ‖A - avg P A‖ ≤ 1 / 2 * ‖A * P - P * A‖ := by
  have h : A - avg P A = (1 / 2 : ℂ) • ((A * P - P * A) * P) := by
    unfold avg
    rw [sub_mul, mul_assoc A P P, hPP, mul_one]
    module
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h, norm_smul, h3]
  have h1 : ‖(A * P - P * A) * P‖ ≤ ‖A * P - P * A‖ :=
    calc ‖(A * P - P * A) * P‖ ≤ ‖A * P - P * A‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ ‖A * P - P * A‖ * 1 := by gcongr
      _ = ‖A * P - P * A‖ := mul_one _
  linarith

/-! ### The single-site trace -/

/-- Trace out site `j`, reinserting its identity. -/
def traceSite {L : ℕ} (j : Fin L) (A : Op L) : Op L :=
  Matrix.of fun s t => if s j = t j then
    (2 : ℂ)⁻¹ * ∑ b : Fin 2, A (Function.update s j b) (Function.update t j b)
  else 0

theorem conj_apply {L : ℕ} (j : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Op L)
    (s t : Config L) :
    (siteOp j P * B * siteOp j P) s t =
      ∑ c : Fin 2, (∑ b : Fin 2, P (s j) b * B (Function.update s j b) (Function.update t j c)) *
        P c (t j) := by
  rw [mul_siteOp_apply]
  simp only [siteOp_mul_apply]

theorem traceSite_eq {L : ℕ} (j : Fin L) (A : Op L) :
    traceSite j A = avg (siteOp j (pauli 2)) (avg (siteOp j (pauli 0)) A) := by
  ext s t
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have us := Function.update_eq_self j s
  have ut := Function.update_eq_self j t
  simp only [avg, traceSite, Matrix.smul_apply, Matrix.add_apply, conj_apply, Matrix.of_apply,
    Fin.sum_univ_two, smul_eq_mul, Function.update_self, Function.update_idem]
  rcases h2 (s j) with hs | hs <;> rcases h2 (t j) with ht | ht <;>
    rw [hs] at us <;> rw [ht] at ut <;> simp [pauli, hs, ht, us, ut] <;> ring

theorem norm_traceSite_le {L : ℕ} (j : Fin L) (A : Op L) : ‖traceSite j A‖ ≤ ‖A‖ := by
  rw [traceSite_eq]
  exact (norm_avg_le _ _ (norm_siteOp_pauli_two_le j)).trans
    (norm_avg_le _ _ (norm_siteOp_pauli_zero_le j))

theorem norm_sub_traceSite_le {L : ℕ} (j : Fin L) (A : Op L) :
    ‖A - traceSite j A‖ ≤
      1 / 2 * ‖A * siteOp j (pauli 0) - siteOp j (pauli 0) * A‖ +
      1 / 2 * ‖A * siteOp j (pauli 2) - siteOp j (pauli 2) * A‖ := by
  have hX : siteOp j (pauli 0) * siteOp j (pauli 0) = (1 : Op L) := by
    rw [siteOp_mul_siteOp, pauli_zero_sq, siteOp_one]
  have hZ : siteOp j (pauli 2) * siteOp j (pauli 2) = (1 : Op L) := by
    rw [siteOp_mul_siteOp, pauli_two_sq, siteOp_one]
  have hsplit : A - traceSite j A =
      (A - avg (siteOp j (pauli 2)) A) +
        avg (siteOp j (pauli 2)) (A - avg (siteOp j (pauli 0)) A) := by
    rw [traceSite_eq, avg_sub]
    abel
  rw [hsplit]
  have h1 := norm_sub_avg_le (siteOp j (pauli 2)) A (norm_siteOp_pauli_two_le j) hZ
  have h2 := norm_avg_le (siteOp j (pauli 2)) (A - avg (siteOp j (pauli 0)) A)
    (norm_siteOp_pauli_two_le j)
  have h3 := norm_sub_avg_le (siteOp j (pauli 0)) A (norm_siteOp_pauli_zero_le j) hX
  have h4 := norm_add_le (A - avg (siteOp j (pauli 2)) A)
    (avg (siteOp j (pauli 2)) (A - avg (siteOp j (pauli 0)) A))
  linarith

/-! ### Factoring `localize` through single-site traces -/

private def swapBit {L : ℕ} (j : Fin L) : Config L × Fin 2 ≃ Config L × Fin 2 where
  toFun z := (Function.update z.1 j z.2, z.1 j)
  invFun z := (Function.update z.1 j z.2, z.1 j)
  left_inv := by rintro ⟨w, b⟩; simp
  right_inv := by rintro ⟨w, b⟩; simp

private theorem sum_updated {L : ℕ} (j : Fin L) (f : Config L → ℂ) :
    (∑ w : Config L, ∑ b : Fin 2, f (Function.update w j b)) = 2 * ∑ w, f w := by
  have he := Equiv.sum_comp (swapBit j) (fun z => f z.1)
  change (∑ z : Config L × Fin 2, f (Function.update z.1 j z.2)) =
    ∑ z : Config L × Fin 2, f z.1 at he
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Finset.mul_sum]

private theorem update_splice {L : ℕ} (S : Finset (Fin L)) (j : Fin L) (s w : Config L)
    (b : Fin 2) : Function.update (splice S s w) j b =
      splice (S.erase j) s (Function.update w j b) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [splice]
  · simp [hk, splice]

theorem localize_erase {L : ℕ} (S : Finset (Fin L)) (j : Fin L) (hj : j ∈ S) (A : Op L) :
    localize (S.erase j) A = localize S (traceSite j A) := by
  ext s t
  have hoff : (∀ k, k ∉ S.erase j → s k = t k) ↔
      (∀ k, k ∉ S → s k = t k) ∧ s j = t j := by
    constructor
    · intro h
      exact ⟨fun k hk => h k (fun hk' => hk (Finset.mem_of_mem_erase hk')),
        h j (Finset.notMem_erase j S)⟩
    · rintro ⟨h, he⟩ k hk
      by_cases hkj : k = j
      · subst hkj; exact he
      · exact h k (fun hkS => hk (Finset.mem_erase.2 ⟨hkj, hkS⟩))
  have hsj : ∀ u w : Config L, splice S u w j = u j := fun u w => by simp [splice, hj]
  simp only [localize, Matrix.of_apply, hoff, traceSite, hsj, update_splice]
  by_cases h : ∀ k, k ∉ S → s k = t k
  · by_cases he : s j = t j
    · simp only [eq_true h, he, and_self, ↓reduceIte, ← Finset.mul_sum]
      rw [sum_updated j (fun w => A (splice (S.erase j) s w) (splice (S.erase j) t w))]
      rw [← mul_assoc (2 : ℂ)⁻¹, inv_mul_cancel₀ (two_ne_zero), one_mul]
    · simp only [eq_true h, he, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  · simp only [eq_false h, false_and, ↓reduceIte]

theorem localize_sub {L : ℕ} (S : Finset (Fin L)) (A B : Op L) :
    localize S (A - B) = localize S A - localize S B := by
  ext s t
  simp only [localize, Matrix.of_apply, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
  split_ifs
  · rfl
  · rw [sub_zero]

/-! ### Contractivity and the commutator bound -/

theorem norm_localize_compl_le {L : ℕ} (T : Finset (Fin L)) :
    ∀ A : Op L, ‖localize Tᶜ A‖ ≤ ‖A‖ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro A
    rw [Finset.compl_empty, localize_univ]
  | insert j T hj ih =>
    intro A
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    rw [Finset.compl_insert, localize_erase _ j hjc]
    exact (ih _).trans (norm_traceSite_le j A)

theorem norm_sub_localize_compl_le {L : ℕ} (T : Finset (Fin L)) :
    ∀ A : Op L, ‖A - localize Tᶜ A‖ ≤ ∑ j ∈ T, ‖A - traceSite j A‖ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro A
    rw [Finset.compl_empty, localize_univ, sub_self, norm_zero, Finset.sum_empty]
  | insert j T hj ih =>
    intro A
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    have hsplit : A - localize Tᶜ (traceSite j A) =
        (A - localize Tᶜ A) + localize Tᶜ (A - traceSite j A) := by
      rw [localize_sub]
      abel
    rw [Finset.compl_insert, localize_erase _ j hjc, hsplit, Finset.sum_insert hj]
    have h1 := norm_add_le (A - localize Tᶜ A) (localize Tᶜ (A - traceSite j A))
    have h2 := norm_localize_compl_le T (A - traceSite j A)
    have h3 := ih A
    linarith

/-- If `A` almost commutes with `X_j` and `Z_j` for every site `j` outside `S`, then `A` is
close to its normalized partial trace `localize S A`. -/
theorem opNorm_sub_localize_le {L : ℕ} (S : Finset (Fin L)) (A : Op L) (f : Fin L → ℝ)
    (h : ∀ j, j ∉ S →
      opNorm (A * siteOp j (pauli 0) - siteOp j (pauli 0) * A) ≤ f j ∧
      opNorm (A * siteOp j (pauli 2) - siteOp j (pauli 2) * A) ≤ f j) :
    opNorm (A - localize S A) ≤ ∑ j ∈ Sᶜ, f j := by
  rw [opNorm_eq]
  have hS := norm_sub_localize_compl_le Sᶜ A
  rw [compl_compl] at hS
  refine hS.trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hX, hZ⟩ := h j (Finset.mem_compl.1 hj)
  rw [opNorm_eq] at hX hZ
  have := norm_sub_traceSite_le j A
  linarith

end Anderson