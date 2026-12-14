import imbrie.ext.anderson.Majorana
import imbrie.ext.common.Twirl
import imbrie.ext.anderson.CrossSum

/-!
# Locality of the dressed spin operators of the Anderson chain

`Anderson.tail_le_crossSum`: for every potential, site, Pauli axis and radius,

  `tail (dressing v) i a r ≤ crossSum (labeledBasis v) i r`.

The right-hand side is an explicit finite sum of absolute values of entries of
the orbital matrix that connect the two sides of a gap of size `r`.

Proof. A unitary that rotates the Jordan–Wigner Majorana operators by a real
matrix `V` (`Rotation N V`) maps a Pauli at site `i` to an operator whose
commutator with any operator at site `j` is bounded by the entries `V x l` with
`l ≤ i` and `x ≥ j`. This is applied to the adjoint dressing (for `j` to the
right of `i`) and, after conjugating the commutator, to the dressing itself
(for `j` to the left). The Pauli-twirl bound of `Twirl.lean` turns the
commutators into the tail.
-/

open Matrix Finset MBL
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson

/-! ### Commutators -/

/-- The commutator `X P - P X`. -/
def comm {L : ℕ} (X P : Op L) : Op L := X * P - P * X

theorem comm_mul {L : ℕ} (A B P : Op L) : comm (A * B) P = A * comm B P + comm A P * B := by
  unfold comm
  noncomm_ring

theorem comm_smul {L : ℕ} (c : ℂ) (X P : Op L) : comm (c • X) P = c • comm X P := by
  unfold comm
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

theorem comm_sum {L : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Op L) (P : Op L) :
    comm (∑ x ∈ s, X x) P = ∑ x ∈ s, comm (X x) P := by
  unfold comm
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb0]

theorem norm_comm_le_two {L : ℕ} {X P : Op L} (hX : ‖X‖ ≤ 1) (hP : ‖P‖ ≤ 1) :
    ‖comm X P‖ ≤ 2 := by
  unfold comm
  have h1 : ‖X * P‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one_of hX (norm_nonneg _) hP)
  have h2 : ‖P * X‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one_of hP (norm_nonneg _) hX)
  linarith [norm_sub_le (X * P) (P * X)]

theorem norm_comm_mul_le {L : ℕ} {A B : Op L} (P : Op L) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖comm (A * B) P‖ ≤ ‖comm A P‖ + ‖comm B P‖ := by
  rw [comm_mul]
  have h1 : ‖A * comm B P‖ ≤ ‖comm B P‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  have h2 : ‖comm A P * B‖ ≤ ‖comm A P‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hB)
  linarith [norm_add_le (A * comm B P) (comm A P * B)]

/-! ### Rotations of the Majorana operators -/

/-- `N` is unitary and rotates the Jordan–Wigner Majorana operators by `V`. -/
structure Rotation {L : ℕ} (N : Op L) (V : Matrix (Fin L) (Fin L) ℝ) : Prop where
  mul_star : N * star N = 1
  star_mul : star N * N = 1
  maj : ∀ a : Fin 3, a ≠ 2 → ∀ k : Fin L,
    N * majorana a k * star N = ∑ x, ((V x k : ℝ) : ℂ) • majorana a x

namespace Rotation

variable {L : ℕ} {N : Op L} {V : Matrix (Fin L) (Fin L) ℝ}

theorem norm_le (hR : Rotation N V) : ‖N‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ hR.star_mul

theorem norm_star_le (hR : Rotation N V) : ‖star N‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ (by rw [star_star]; exact hR.mul_star)

theorem norm_dress_le (hR : Rotation N V) {X : Op L} (hX : ‖X‖ ≤ 1) :
    ‖N * X * star N‖ ≤ 1 := by
  have h1 : ‖N * X‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one_of hR.norm_le (norm_nonneg _) hX)
  exact (norm_mul_le _ _).trans (mul_le_one_of h1 (norm_nonneg _) hR.norm_star_le)

theorem dress_mul (hR : Rotation N V) (X Y : Op L) :
    N * (X * Y) * star N = (N * X * star N) * (N * Y * star N) := by
  calc
    N * (X * Y) * star N = N * X * 1 * Y * star N := by simp only [mul_one, mul_assoc]
    _ = _ := by
      rw [← hR.star_mul]
      simp only [mul_assoc]

/-- Commutator of a rotated Majorana operator with an operator at site `j`. -/
theorem norm_comm_majorana_le (hR : Rotation N V) (a : Fin 3) (ha : a ≠ 2) (k j : Fin L)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : ‖siteOp j Q‖ ≤ 1) :
    ‖comm (N * majorana a k * star N) (siteOp j Q)‖ ≤ 2 * ∑ x ∈ Ici j, |V x k| := by
  rw [hR.maj a ha k, comm_sum]
  have hterm : ∀ x : Fin L, ‖comm (((V x k : ℝ) : ℂ) • majorana a x) (siteOp j Q)‖ ≤
      if x ∈ Ici j then 2 * |V x k| else 0 := by
    intro x
    rw [comm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Ici j
    · simp only [hx, ↓reduceIte]
      have h2 := norm_comm_le_two (norm_majorana_le a x) hQ
      nlinarith [abs_nonneg (V x k)]
    · simp only [hx, ↓reduceIte]
      have hlt : x.val < j.val := by
        have h1 : ¬ j ≤ x := fun h => hx (mem_Ici.mpr h)
        exact Fin.lt_def.mp (lt_of_not_ge h1)
      have h0 : comm (majorana a x) (siteOp j Q) = 0 := by
        unfold comm
        rw [majorana_commute_siteOp a hlt, sub_self]
      rw [h0, norm_zero, mul_zero]
  calc
    ‖∑ x, comm (((V x k : ℝ) : ℂ) • majorana a x) (siteOp j Q)‖
        ≤ ∑ x, ‖comm (((V x k : ℝ) : ℂ) • majorana a x) (siteOp j Q)‖ := norm_sum_le _ _
    _ ≤ ∑ x : Fin L, if x ∈ Ici j then 2 * |V x k| else 0 :=
      Finset.sum_le_sum fun x _ => hterm x
    _ = 2 * ∑ x ∈ Ici j, |V x k| := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- Commutator of a rotated `Z` with an operator at site `j`. -/
theorem norm_comm_pauli_two_le (hR : Rotation N V) (l j : Fin L)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : ‖siteOp j Q‖ ≤ 1) :
    ‖comm (N * siteOp l (pauli 2) * star N) (siteOp j Q)‖ ≤ 4 * ∑ x ∈ Ici j, |V x l| := by
  rw [siteOp_pauli_two_eq, mul_smul_comm, smul_mul_assoc, comm_smul, norm_smul, norm_neg,
    Complex.norm_I, one_mul, hR.dress_mul]
  have h0 := hR.norm_comm_majorana_le 0 (by decide) l j Q hQ
  have h1 := hR.norm_comm_majorana_le 1 (by decide) l j Q hQ
  have h := norm_comm_mul_le (siteOp j Q) (hR.norm_dress_le (norm_majorana_le 0 l))
    (hR.norm_dress_le (norm_majorana_le 1 l))
  linarith

theorem sum_lt_succ {k : ℕ} (hk : k < L) (f : Fin L → ℝ) :
    (∑ l : Fin L, if l.val < k + 1 then f l else 0) =
      (∑ l : Fin L, if l.val < k then f l else 0) + f ⟨k, hk⟩ := by
  have hsplit : ∀ l : Fin L, (if l.val < k + 1 then f l else 0) =
      (if l.val < k then f l else 0) + (if l = ⟨k, hk⟩ then f l else 0) := by
    intro l
    by_cases h1 : l.val < k
    · have h2 : l ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; simp at h1
      have h3 : l.val < k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : l = ⟨k, hk⟩
      · subst h2
        simp
      · have h3 : ¬ l.val < k + 1 := by
          intro h3
          apply h2
          apply Fin.ext
          simp only
          omega
        simp [h1, h2, h3]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Commutator of a rotated Jordan–Wigner string with an operator at site `j`. -/
theorem norm_comm_jw_le (hR : Rotation N V) (j : Fin L)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : ‖siteOp j Q‖ ≤ 1) (k : ℕ) (hk : k ≤ L) :
    ‖comm (N * jw k * star N) (siteOp j Q)‖ ≤
      ∑ l : Fin L, if l.val < k then 4 * ∑ x ∈ Ici j, |V x l| else 0 := by
  induction k with
  | zero =>
    have h0 : comm (N * jw 0 * star N) (siteOp j Q) = 0 := by
      unfold comm
      rw [jw_zero, mul_one, hR.mul_star, one_mul, mul_one, sub_self]
    rw [h0, norm_zero]
    simp
  | succ k ih =>
    have hk' : k < L := hk
    rw [jw_succ hk', hR.dress_mul, sum_lt_succ hk']
    have h := norm_comm_mul_le (siteOp j Q) (hR.norm_dress_le (norm_jw_le (L := L) k))
      (hR.norm_dress_le (norm_siteOp_pauli_le (⟨k, hk'⟩ : Fin L) 2))
    have h1 := ih hk'.le
    have h2 := hR.norm_comm_pauli_two_le ⟨k, hk'⟩ j Q hQ
    linarith

theorem sum_Iic_eq (i : Fin L) (f : Fin L → ℝ) :
    ∑ l ∈ Iic i, f l = (∑ l : Fin L, if l.val < i.val then f l else 0) + f i := by
  have hsplit : ∀ l : Fin L, (if l ∈ Iic i then f l else 0) =
      (if l.val < i.val then f l else 0) + (if l = i then f l else 0) := by
    intro l
    by_cases h1 : l.val < i.val
    · have h2 : l ≠ i := fun e => by rw [e] at h1; omega
      have h3 : l ∈ Iic i := mem_Iic.mpr (Fin.le_def.mpr h1.le)
      simp [h1, h2, h3]
    · by_cases h2 : l = i
      · subst h2
        simp
      · have h3 : l ∉ Iic i := by
          intro h3
          have h4 : l.val ≤ i.val := Fin.le_def.mp (mem_Iic.mp h3)
          apply h2
          apply Fin.ext
          omega
        simp [h1, h2, h3]
  rw [← Finset.univ_inter (Iic i), ← Finset.sum_ite_mem]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Commutator bound.** A rotated Pauli at site `i` and an operator at site
`j` almost commute if the rotation has small entries from the sites `≥ j` to
the indices `≤ i`. -/
theorem norm_comm_pauli_le (hR : Rotation N V) (i j : Fin L) (a : Fin 3)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : ‖siteOp j Q‖ ≤ 1) :
    ‖comm (N * siteOp i (pauli a) * star N) (siteOp j Q)‖ ≤
      4 * ∑ l ∈ Iic i, ∑ x ∈ Ici j, |V x l| := by
  have hnn : ∀ l : Fin L, 0 ≤ ∑ x ∈ Ici j, |V x l| :=
    fun l => Finset.sum_nonneg fun x _ => abs_nonneg _
  have hsum := sum_Iic_eq i (fun l => ∑ x ∈ Ici j, |V x l|)
  have hrest : 0 ≤ ∑ l : Fin L, if l.val < i.val then ∑ x ∈ Ici j, |V x l| else 0 :=
    Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact hnn l
      · exact le_rfl
  by_cases ha : a = 2
  · subst ha
    have h := hR.norm_comm_pauli_two_le i j Q hQ
    have := hnn i
    linarith
  · rw [siteOp_pauli_eq, hR.dress_mul]
    have h := norm_comm_mul_le (siteOp j Q) (hR.norm_dress_le (norm_jw_le (L := L) i.val))
      (hR.norm_dress_le (norm_majorana_le a i))
    have h1 := hR.norm_comm_jw_le j Q hQ i.val i.isLt.le
    have h2 := hR.norm_comm_majorana_le a ha i j Q hQ
    have hfac : (∑ l : Fin L, if l.val < i.val then 4 * ∑ x ∈ Ici j, |V x l| else 0) =
        4 * ∑ l : Fin L, if l.val < i.val then ∑ x ∈ Ici j, |V x l| else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [hfac] at h1
    have := hnn i
    linarith

end Rotation

/-! ### The two rotations given by the Anderson dressing -/

theorem labeledBasis_row_orthogonal {L : ℕ} (v : Fin L → ℝ) (y x : Fin L) :
    ∑ k, labeledBasis v y k * labeledBasis v x k = if y = x then 1 else 0 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp (labeledBasis_orthogonal v)
  have h1 := congrFun (congrFun h y) x
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h1

theorem rotation_adjoint {L : ℕ} (v : Fin L → ℝ) :
    Rotation (star (dressing v : Op L)) (labeledBasis v) where
  mul_star := by rw [star_star]; exact adjoint_mul_self v
  star_mul := by rw [star_star]; exact self_mul_adjoint v
  maj a ha k := by rw [star_star]; exact majorana_conj v a ha k

theorem rotation_dressing {L : ℕ} (v : Fin L → ℝ) :
    Rotation (dressing v : Op L) (labeledBasis v)ᵀ where
  mul_star := self_mul_adjoint v
  star_mul := adjoint_mul_self v
  maj a ha y := by
    have key : star (dressing v : Op L) *
        (∑ k, ((labeledBasis v y k : ℝ) : ℂ) • majorana a k) * (dressing v : Op L) =
        majorana a y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [mul_smul_comm, smul_mul_assoc, majorana_conj v a ha, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have hc : ∀ x : Fin L, (∑ k, ((labeledBasis v y k : ℝ) : ℂ) * ((labeledBasis v x k : ℝ) : ℂ)) =
          if y = x then 1 else 0 := by
        intro x
        have h := congrArg (fun r : ℝ => (r : ℂ)) (labeledBasis_row_orthogonal v y x)
        by_cases hyx : y = x
        · simpa [hyx] using h
        · simpa [hyx] using h
      simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    have h2 : (dressing v : Op L) * (star (dressing v : Op L) *
        (∑ k, ((labeledBasis v y k : ℝ) : ℂ) • majorana a k) * (dressing v : Op L)) *
        star (dressing v : Op L) = ∑ k, ((labeledBasis v y k : ℝ) : ℂ) • majorana a k := by
      calc
        _ = ((dressing v : Op L) * star (dressing v : Op L)) *
            (∑ k, ((labeledBasis v y k : ℝ) : ℂ) • majorana a k) *
            ((dressing v : Op L) * star (dressing v : Op L)) := by simp only [mul_assoc]
        _ = _ := by rw [self_mul_adjoint, one_mul, mul_one]
    rw [key] at h2
    rw [h2]
    rfl

/-! ### The tail bound -/

/-- The weight crossing a cut controls every Pauli tail of a spin frame
implementing an orbital rotation in both directions. -/
theorem tail_le_crossSum_of_rotation {L : ℕ} (N : Matrix.unitaryGroup (Config L) ℂ)
    (W : Matrix (Fin L) (Fin L) ℝ) (hR1 : Rotation (star (N:Op L)) W)
    (hR2 : Rotation (N:Op L) Wᵀ) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail N i a r ≤ crossSum W i r := by
  let U : Op L := N
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self N
  let fR : Fin L → ℝ := fun j => 4 * ∑ l ∈ Iic i, ∑ x ∈ Ici j, |W x l|
  let fL : Fin L → ℝ := fun j => 4 * ∑ k ∈ Iic j, ∑ x ∈ Ici i, |W k x|
  have hfR : ∀ j, 0 ≤ fR j := fun j =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun x _ => abs_nonneg _)
  have hfL : ∀ j, 0 ≤ fL j := fun j =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun x _ => abs_nonneg _)
  let f : Fin L → ℝ := fun j =>
    (if i.val + r < j.val then fR j else 0) + (if j.val + r < i.val then fL j else 0)
  have hf : ∀ j, 0 ≤ f j := fun j => by
    dsimp only [f]
    split_ifs <;> linarith [hfR j, hfL j]
  have hτ : lbit N i a = star U * siteOp i (pauli a) * U := rfl
  have hcomm : ∀ j, j ∉ ball i r → ∀ b : Fin 3,
      opNorm (lbit N i a * siteOp j (pauli b) -
        siteOp j (pauli b) * lbit N i a) ≤ f j := by
    intro j hj b
    rw [MFI.opNorm_eq, hτ]
    have hside : i.val + r < j.val ∨ j.val + r < i.val := by
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    rcases hside with hr | hl
    · have h := hR1.norm_comm_pauli_le i j a (pauli b) (norm_siteOp_pauli_le j b)
      rw [star_star] at h
      have h2 : f j = fR j + (if j.val + r < i.val then fL j else 0) := by
        dsimp only [f]
        simp only [hr, ↓reduceIte]
      have h3 : 0 ≤ (if j.val + r < i.val then fL j else 0) := by
        split_ifs
        · exact hfL j
        · exact le_rfl
      exact h.trans (by rw [h2]; linarith)
    · have h := hR2.norm_comm_pauli_le j i b (pauli a) (norm_siteOp_pauli_le i a)
      have hid : star U * siteOp i (pauli a) * U * siteOp j (pauli b) -
          siteOp j (pauli b) * (star U * siteOp i (pauli a) * U) =
          -(star U * comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a)) * U) := by
        have e : -(star U * comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a)) * U) =
            star U * siteOp i (pauli a) * U * siteOp j (pauli b) * (star U * U) -
            (star U * U) * siteOp j (pauli b) * (star U * siteOp i (pauli a) * U) := by
          unfold comm
          noncomm_ring
        rw [e, hUU, mul_one, one_mul]
      rw [hid, norm_neg]
      have hn : ‖star U * comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a)) * U‖ ≤
          ‖comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a))‖ := by
        have h1 := hR2.norm_le
        have h2 := hR2.norm_star_le
        calc
          _ ≤ ‖star U * comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a))‖ * ‖U‖ :=
            norm_mul_le _ _
          _ ≤ ‖star U‖ * ‖comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a))‖ * ‖U‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ 1 * ‖comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a))‖ * 1 := by
            gcongr
          _ = _ := by ring
      have h2 : f j = (if i.val + r < j.val then fR j else 0) + fL j := by
        dsimp only [f]
        simp only [hl, ↓reduceIte]
      have h3 : 0 ≤ (if i.val + r < j.val then fR j else 0) := by
        split_ifs
        · exact hfR j
        · exact le_rfl
      have h4 : ‖comm (U * siteOp j (pauli b) * star U) (siteOp i (pauli a))‖ ≤ fL j := h
      exact hn.trans (h4.trans (by rw [h2]; linarith))
  have htw := opNorm_sub_localize_le (ball i r) (lbit N i a) f
    (fun j hj => ⟨hcomm j hj 0, hcomm j hj 2⟩)
  have hle : ∑ j ∈ (ball i r)ᶜ, f j ≤ ∑ j, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf j
  have hcs : ∑ j, f j = crossSum W i r := by
    unfold crossSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f, fR, fL]
    split_ifs <;> ring
  rw [← hcs]
  exact htw.trans hle

/-- **Deterministic spin locality.** The spin tails of the Anderson dressing
are bounded by the weight of the orbital matrix across the gap. -/
theorem tail_le_crossSum {L : ℕ} (v : Fin L → ℝ) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail (dressing v) i a r ≤ crossSum (labeledBasis v) i r :=
  tail_le_crossSum_of_rotation _ _ (rotation_adjoint v) (rotation_dressing v) i a r

end Anderson

end