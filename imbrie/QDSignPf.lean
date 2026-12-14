import imbrie.QDSign

/-!
# QDSignPf · the sign symmetry of the box Hamiltonian (package QS)

`signFacts : QDSign.SignFacts`, with the witness `Z_all = diag(∏_j (−1)^{s_j})`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace QDSignPf

open MBL Matrix ImbrieModel

variable {L : ℕ}

/-- `(−1)^b` for one spin. -/
def f2 (b : Fin 2) : ℝ := if b = 0 then 1 else -1

theorem f2_mul_self (b : Fin 2) : f2 b * f2 b = 1 := by
  fin_cases b <;> simp [f2]

theorem f2_mul_ne {a b : Fin 2} (h : a ≠ b) : f2 a * f2 b = -1 := by
  fin_cases a <;> fin_cases b <;> simp_all [f2]

/-- The sign of a configuration. -/
def zR (s : Config L) : ℝ := ∏ j, f2 (s j)

theorem zR_mul_self (s : Config L) : zR s * zR s = 1 := by
  unfold zR
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => f2_mul_self (s j)

/-- Two configurations agreeing off `S`: the product of their signs is read on `S`. -/
theorem zR_mul_agree (S : Finset (Fin L)) {s t : Config L} (h : ∀ j, j ∉ S → s j = t j) :
    zR s * zR t = ∏ j ∈ S, f2 (s j) * f2 (t j) := by
  unfold zR
  rw [← Finset.prod_mul_distrib]
  refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
  rw [h j hj]
  exact f2_mul_self (t j)

/-- `Z_all` as a matrix. -/
def Zm (L : ℕ) : Op L := diagonal fun s => ((zR s : ℝ) : ℂ)

theorem star_Zm : star (Zm L) = Zm L := by
  unfold Zm
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext s
  simp

theorem Zm_mul_Zm : Zm L * Zm L = 1 := by
  unfold Zm
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  rw [← Complex.ofReal_mul, zR_mul_self, Complex.ofReal_one]

theorem Zm_mem : Zm L ∈ unitaryGroup (Config L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_Zm, Zm_mul_Zm]

/-- `Z_all` as a unitary. -/
def Z (L : ℕ) : unitaryGroup (Config L) ℂ := ⟨Zm L, Zm_mem⟩

theorem coe_Z : ((Z L : unitaryGroup (Config L) ℂ) : Op L) = Zm L := rfl

theorem conj_apply (A : Op L) (s t : Config L) :
    (Zm L * A * Zm L) s t = ((zR s * zR t : ℝ) : ℂ) * A s t := by
  unfold Zm
  rw [mul_diagonal, diagonal_mul, Complex.ofReal_mul]
  ring

/-- Diagonal matrices are fixed. -/
theorem conj_diagonal (d : Config L → ℂ) : Zm L * diagonal d * Zm L = diagonal d := by
  ext s t
  rw [conj_apply]
  by_cases hst : s = t
  · subst hst
    rw [zR_mul_self, Complex.ofReal_one, one_mul]
  · simp [diagonal_apply_ne _ hst]

/-- `σ^x_i` changes sign. -/
theorem conj_siteOp_x (i : Fin L) :
    Zm L * siteOp i (pauli 0) * Zm L = -siteOp i (pauli 0) := by
  ext s t
  rw [conj_apply, Matrix.neg_apply]
  unfold siteOp
  simp only [Matrix.of_apply]
  split_ifs with h
  · by_cases hi : s i = t i
    · have hb : ∀ b : Fin 2, pauli 0 b b = 0 := by
        intro b; fin_cases b <;> simp [pauli]
      have hp : pauli 0 (s i) (t i) = 0 := by rw [hi]; exact hb _
      rw [hp]; simp
    · have hs : zR s * zR t = -1 := by
        rw [zR_mul_agree {i} (fun j hj => h j (by simpa using hj)), Finset.prod_singleton]
        exact f2_mul_ne hi
      rw [hs]; simp
  · simp

/-- **The box Hamiltonian at `γ` is conjugate to the one at `−γ`.** -/
theorem conj_boxHam (γ : ℝ) (ω : Disorder) (o : ℤ) :
    Zm L * boxHam γ ω o L * Zm L = boxHam (-γ) ω o L := by
  have hsum : ∀ X : Fin L → Op L, Zm L * (∑ i, X i) * Zm L = ∑ i, Zm L * X i * Zm L := by
    intro X
    rw [Finset.mul_sum, Finset.sum_mul]
  unfold boxHam
  rw [Matrix.mul_add, Matrix.add_mul, hsum]
  unfold bareDiagonal
  rw [conj_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flipTerm
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_siteOp_x, smul_neg, ← neg_smul]
  congr 1
  push_cast
  ring

/-- `localize` commutes with conjugation by `Z_all`. -/
theorem localize_conj (S : Finset (Fin L)) (A : Op L) :
    localize S (Zm L * A * Zm L) = Zm L * localize S A * Zm L := by
  ext s t
  rw [conj_apply]
  unfold localize
  simp only [Matrix.of_apply]
  split_ifs with h
  · have hsum : ∑ w : Config L, (Zm L * A * Zm L) (splice S s w) (splice S t w) =
        ((zR s * zR t : ℝ) : ℂ) * ∑ w : Config L, A (splice S s w) (splice S t w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [conj_apply]
      have hw : ∀ j, j ∉ S → splice S s w j = splice S t w j := by
        intro j hj; simp [splice, hj]
      rw [zR_mul_agree S hw, zR_mul_agree S h]
      have e : ∏ j ∈ S, f2 (splice S s w j) * f2 (splice S t w j) =
          ∏ j ∈ S, f2 (s j) * f2 (t j) :=
        Finset.prod_congr rfl fun j hj => by simp [splice, hj]
      rw [e]
    rw [hsum]
    ring
  · simp

/-- **Tails are unchanged by `Z_all` on the right.** -/
theorem tail_mul_Z (V : unitaryGroup (Config L) ℂ) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail (V * Z L) i a r = tail V i a r := by
  have hl : lbit (V * Z L) i a = Zm L * lbit V i a * Zm L := by
    unfold lbit
    rw [Matrix.UnitaryGroup.mul_val, star_mul, coe_Z, star_Zm]
    simp only [mul_assoc]
  unfold tail
  rw [hl, localize_conj, ← Matrix.sub_mul, ← Matrix.mul_sub]
  change ‖Zm L * (lbit V i a - localize (ball i r) (lbit V i a)) * Zm L‖ =
    ‖lbit V i a - localize (ball i r) (lbit V i a)‖
  rw [← coe_Z, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- **Package QS.** -/
theorem signFacts : QDSign.SignFacts :=
  ⟨fun L => ⟨Z L, fun γ ω o => by rw [coe_Z, star_Zm]; exact conj_boxHam γ ω o,
    fun V i a r => tail_mul_Z V i a r⟩⟩

end QDSignPf
