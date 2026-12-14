import imbrie.ext.properties.light_cone.Evolve
import imbrie.ext.relations.ImbrieFromLIOM

/-!
# The partial trace as a conditional expectation, and a two-region commutator bound

* `MBL.localize_mul_of_supportedOn`, `MBL.localize_mul_of_supportedOn'`: `localize S` is a
  bimodule map over the operators supported in `S`.
* `MBL.norm_sub_localize_mono`: enlarging the region costs at most a factor 2.
* `MBL.norm_commutator_evolve_diag_le`: for a diagonal Hermitian `D = ∑ g_k`, the
  commutator of `A(t)` with `B` is controlled by the truncation errors of `A` and `B` to
  disjoint regions and by `|t|` times the commutators of the truncated `A` with the parts
  of the `g_k` outside the region of `A`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL

variable {L : ℕ}

/-! ### Linearity of the partial trace -/

theorem localize_add (S : Finset (Fin L)) (A B : Op L) :
    localize S (A + B) = localize S A + localize S B := by
  ext s t
  simp only [localize, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  split_ifs
  · rfl
  · rw [add_zero]

theorem localize_zero (S : Finset (Fin L)) : localize S (0 : Op L) = 0 := by
  ext s t
  simp [localize]

theorem localize_smul (S : Finset (Fin L)) (c : ℂ) (A : Op L) :
    localize S (c • A) = c • localize S A := by
  ext s t
  simp only [localize, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs
  · ring
  · rw [mul_zero]

theorem localize_sum {ι : Type*} (S : Finset (Fin L)) (F : Finset ι) (f : ι → Op L) :
    localize S (∑ k ∈ F, f k) = ∑ k ∈ F, localize S (f k) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [localize_zero]
  | insert k F hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, localize_add, ih]

theorem localize_conjTranspose (S : Finset (Fin L)) (A : Op L) :
    (localize S A)ᴴ = localize S Aᴴ := by
  ext s t
  by_cases h : ∀ j, j ∉ S → s j = t j
  · have h' : ∀ j, j ∉ S → t j = s j := fun j hj => (h j hj).symm
    simp only [localize, Matrix.conjTranspose_apply, Matrix.of_apply, eq_true h, eq_true h',
      ↓reduceIte]
    simp
  · have h' : ¬ ∀ j, j ∉ S → t j = s j := fun h' => h fun j hj => (h' j hj).symm
    simp only [localize, Matrix.conjTranspose_apply, Matrix.of_apply, eq_false h, eq_false h',
      ↓reduceIte, star_zero]

theorem IsHermitian.localize {A : Op L} (hA : A.IsHermitian) (S : Finset (Fin L)) :
    (localize S A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [localize_conjTranspose, hA.eq]

theorem isDiag_localize {A : Op L} (hA : A.IsDiag) (S : Finset (Fin L)) :
    (localize S A).IsDiag := by
  intro s t hst
  by_cases h : ∀ j, j ∉ S → s j = t j
  · simp only [localize, Matrix.of_apply, eq_true h, ↓reduceIte]
    rw [Finset.sum_eq_zero, mul_zero]
    intro w _
    apply hA
    intro heq
    apply hst
    funext j
    by_cases hj : j ∈ S
    · have := congrFun heq j
      simpa [splice, hj] using this
    · exact h j hj
  · simp [localize, h]

theorem commute_of_isDiag {A B : Op L} (hA : A.IsDiag) (hB : B.IsDiag) : Commute A B := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag]
  exact Matrix.commute_diagonal _ _

/-! ### Fixed points and monotonicity -/

theorem localize_fixed_of_subset {S T : Finset (Fin L)} (hTS : T ⊆ S) {A : Op L}
    (hA : localize T A = A) : localize S A = A := by
  refine WeakLink.localize_eq_of_commute _ S fun y hy Q => ?_
  rw [← hA]
  exact (MFI.supportedOn_localize T A y (fun h => hy (hTS h)) Q).symm

/-- Enlarging the region costs at most a factor 2. -/
theorem norm_sub_localize_mono {S T : Finset (Fin L)} (hTS : T ⊆ S) (A : Op L) :
    ‖A - localize S A‖ ≤ 2 * ‖A - localize T A‖ := by
  have hfix : localize S (localize T A) = localize T A :=
    localize_fixed_of_subset hTS (Imbrie.localize_idem T A)
  have e : A - localize S A = (A - localize T A) - localize S (A - localize T A) := by
    rw [Anderson.localize_sub, hfix]
    abel
  rw [e]
  have h1 := norm_sub_le (A - localize T A) (localize S (A - localize T A))
  have h2 := WeakLink.norm_localize_le S (A - localize T A)
  linarith

/-! ### The bimodule property -/

theorem avg_mul_of_commute {P A : Op L} (hPA : Commute P A) (X : Op L) :
    Anderson.avg P (X * A) = Anderson.avg P X * A := by
  have e : P * (X * A) * P = P * X * P * A := by simp only [mul_assoc, hPA.eq]
  unfold Anderson.avg
  rw [smul_mul_assoc, add_mul, e]

theorem avg_mul_of_commute' {P A : Op L} (hPA : Commute P A) (X : Op L) :
    Anderson.avg P (A * X) = A * Anderson.avg P X := by
  have e : P * (A * X) * P = A * (P * X * P) := by
    rw [← mul_assoc P A X, hPA.eq]
    simp only [mul_assoc]
  unfold Anderson.avg
  rw [mul_smul_comm, mul_add, e]

theorem localize_compl_mul (T : Finset (Fin L)) {A : Op L}
    (hA : ∀ j ∈ T, ∀ P : Matrix (Fin 2) (Fin 2) ℂ, Commute (siteOp j P) A) :
    ∀ X : Op L, localize Tᶜ (X * A) = localize Tᶜ X * A ∧
      localize Tᶜ (A * X) = A * localize Tᶜ X := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro X
    rw [Finset.compl_empty, localize_univ, localize_univ, localize_univ]
    exact ⟨rfl, rfl⟩
  | insert j T hj ih =>
    intro X
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    have hA' : ∀ k ∈ T, ∀ P : Matrix (Fin 2) (Fin 2) ℂ, Commute (siteOp k P) A :=
      fun k hk => hA k (Finset.mem_insert_of_mem hk)
    have hj' := hA j (Finset.mem_insert_self j T)
    have e1 : Anderson.traceSite j (X * A) = Anderson.traceSite j X * A := by
      rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_of_commute (hj' _),
        avg_mul_of_commute (hj' _)]
    have e2 : Anderson.traceSite j (A * X) = A * Anderson.traceSite j X := by
      rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_of_commute' (hj' _),
        avg_mul_of_commute' (hj' _)]
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      Anderson.localize_erase _ j hjc, e1, e2]
    exact ih hA' _

/-- `localize S` is a right module map over the operators supported in `S`. -/
theorem localize_mul_of_supportedOn {S : Finset (Fin L)} {A : Op L}
    (hA : MFI.SupportedOn S A) (X : Op L) : localize S (X * A) = localize S X * A := by
  have h := (localize_compl_mul Sᶜ (A := A)
    (fun j hj P => hA j (Finset.mem_compl.1 hj) P) X).1
  rwa [compl_compl] at h

/-- `localize S` is a left module map over the operators supported in `S`. -/
theorem localize_mul_of_supportedOn' {S : Finset (Fin L)} {A : Op L}
    (hA : MFI.SupportedOn S A) (X : Op L) : localize S (A * X) = A * localize S X := by
  have h := (localize_compl_mul Sᶜ (A := A)
    (fun j hj P => hA j (Finset.mem_compl.1 hj) P) X).2
  rwa [compl_compl] at h

/-! ### Commutators -/

theorem norm_comm_le (X Y : Op L) : ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  have h1 := norm_sub_le (X * Y) (Y * X)
  have h2 := norm_mul_le X Y
  have h3 := norm_mul_le Y X
  nlinarith

/-- Two-region bound. `D` is diagonal and Hermitian, `D = ∑ g_k`; `A` is truncated to
`S₁ ⊆ S` and `B` to `T`, with `S` and `T` disjoint. -/
theorem norm_commutator_evolve_diag_le {D : Op L} (hD : D.IsHermitian) (hdiag : D.IsDiag)
    (g : Fin L → Op L) (hg : D = ∑ k, g k) {S₁ S T : Finset (Fin L)} (hS : S₁ ⊆ S)
    (hST : Disjoint S T) (A B : Op L) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (t : ℝ) :
    ‖evolve D t A * B - B * evolve D t A‖ ≤
      2 * ‖A - localize S₁ A‖ + 2 * ‖B - localize T B‖ +
        2 * (|t| * ∑ k, ‖(g k - localize S (g k)) * localize S₁ A -
          localize S₁ A * (g k - localize S (g k))‖) := by
  obtain ⟨A', hA'def⟩ : ∃ A' : Op L, A' = localize S₁ A := ⟨_, rfl⟩
  obtain ⟨B', hB'def⟩ : ∃ B' : Op L, B' = localize T B := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁def⟩ : ∃ D₁ : Op L, D₁ = localize S D := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂def⟩ : ∃ D₂ : Op L, D₂ = D - D₁ := ⟨_, rfl⟩
  rw [← hA'def, ← hB'def]
  have hA'n : ‖A'‖ ≤ 1 := by
    rw [hA'def]
    exact (WeakLink.norm_localize_le _ _).trans hA
  have hD₁H : D₁.IsHermitian := by
    rw [hD₁def]
    exact IsHermitian.localize hD S
  have hD₂H : D₂.IsHermitian := by
    rw [hD₂def]
    exact hD.sub hD₁H
  have hD₁d : D₁.IsDiag := by
    rw [hD₁def]
    exact isDiag_localize hdiag S
  have hcomm : Commute D₁ D₂ := by
    rw [hD₂def]
    exact commute_of_isDiag hD₁d (hdiag.sub hD₁d)
  have hsplit : D = D₁ + D₂ := by
    rw [hD₂def]
    abel
  have hev : ∀ X, evolve D t X = evolve D₁ t (evolve D₂ t X) := fun X => by
    rw [hsplit]
    exact evolve_add_eq_comp hcomm t X
  obtain ⟨E, hEdef⟩ : ∃ E : Op L, E = evolve D₂ t A' - A' := ⟨_, rfl⟩
  have hD₂sum : D₂ = ∑ k, (g k - localize S (g k)) := by
    rw [hD₂def, hD₁def, Finset.sum_sub_distrib, ← localize_sum, ← hg]
  have hE : ‖E‖ ≤ |t| * ∑ k, ‖(g k - localize S (g k)) * A' -
      A' * (g k - localize S (g k))‖ := by
    rw [hEdef]
    refine (norm_evolve_sub_le hD₂H t A').trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
    rw [hD₂sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  have hA'S : localize S A' = A' := by
    rw [hA'def]
    exact localize_fixed_of_subset hS (Imbrie.localize_idem _ _)
  have hB'T : localize T B' = B' := by
    rw [hB'def]
    exact Imbrie.localize_idem _ _
  have hD₁S : localize S D₁ = D₁ := by
    rw [hD₁def]
    exact Imbrie.localize_idem _ _
  have hzero : Commute B' (evolve D₁ t A') :=
    commute_evolve (Imbrie.commute_of_fixed_disjoint hST hD₁S hB'T).symm
      (Imbrie.commute_of_fixed_disjoint hST hA'S hB'T).symm t
  obtain ⟨P, hPdef⟩ : ∃ P : Op L, P = evolve D t (A - A') := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Op L, Q = evolve D₁ t E := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Op L, R = evolve D₁ t A' := ⟨_, rfl⟩
  have hdecomp : evolve D t A = P + Q + R := by
    rw [hPdef, hQdef, hRdef, hEdef, evolve_sub, evolve_sub, hev A']
    abel
  have hP : ‖P‖ ≤ ‖A - A'‖ := by
    rw [hPdef]
    exact norm_evolve_le hD t _
  have hQ : ‖Q‖ ≤ ‖E‖ := by
    rw [hQdef]
    exact norm_evolve_le hD₁H t _
  have hR : ‖R‖ ≤ 1 := by
    rw [hRdef]
    exact (norm_evolve_le hD₁H t _).trans hA'n
  have hRB : R * B' = B' * R := by
    rw [hRdef]
    exact hzero.eq.symm
  have e : evolve D t A * B - B * evolve D t A =
      (P * B - B * P) + (Q * B - B * Q) + (R * (B - B') - (B - B') * R) := by
    rw [hdecomp]
    simp only [add_mul, mul_add, mul_sub, sub_mul, hRB]
    abel
  rw [e]
  have n1 := norm_comm_le P B
  have n2 := norm_comm_le Q B
  have n3 := norm_comm_le R (B - B')
  have n4 := norm_add₃_le (a := P * B - B * P) (b := Q * B - B * Q)
    (c := R * (B - B') - (B - B') * R)
  have hP0 := norm_nonneg P
  have hQ0 := norm_nonneg Q
  have hR0 := norm_nonneg R
  have hB0 := norm_nonneg B
  have hBB0 := norm_nonneg (B - B')
  have m1 : 2 * ‖P‖ * ‖B‖ ≤ 2 * ‖A - A'‖ := by nlinarith
  have m2 : 2 * ‖Q‖ * ‖B‖ ≤ 2 * ‖E‖ := by nlinarith
  have m3 : 2 * ‖R‖ * ‖B - B'‖ ≤ 2 * ‖B - B'‖ := by nlinarith
  linarith

end MBL
