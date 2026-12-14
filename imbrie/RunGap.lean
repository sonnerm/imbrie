import imbrie.RunFirstBirth

/-! The singleton test computes the actual spacing of a Hermitian matrix, including degeneracies. -/
noncomputable section
open MBL Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix

def center (M : Op 1) := ((spinMatrix M 0 0).re + (spinMatrix M 1 1).re)/2
def lowerLevel (M : Op 1) := center M-gap₂ M/2
def upperLevel (M : Op 1) := center M+gap₂ M/2

theorem level_spacing (M : Op 1) : lowerLevel M ≤ upperLevel M ∧ upperLevel M-lowerLevel M = gap₂ M := by
  have h : 0 ≤ gap₂ M := Real.sqrt_nonneg _
  unfold upperLevel lowerLevel
  constructor <;> linarith

theorem level_polynomial (M : Op 1) (hm : M.IsHermitian) :
    (spinMatrix M).charpoly =
      (X-C (lowerLevel M : ℂ))*(X-C (upperLevel M : ℂ)) := by
  let A := spinMatrix M
  have sym (i j : Fin 2) : star (A i j) = A j i :=
    congrFun (congrFun hm.eq (fun _ => j)) (fun _ => i)
  have real_entry (i : Fin 2) : ((A i i).re : ℂ) = A i i := by
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im (sym i i)
      simp at hi ⊢
      linarith
  have trace : A.trace = (lowerLevel M : ℂ)+upperLevel M := by
    change A.trace = ↑((((A 0 0).re+(A 1 1).re)/2-gap₂ M/2) : ℝ) + ↑((((A 0 0).re+(A 1 1).re)/2+gap₂ M/2) : ℝ)
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    push_cast
    rw [real_entry 0,real_entry 1]
    ring
  have off := Complex.mul_conj (A 0 1)
  change A 0 1 * star (A 0 1) = _ at off
  rw [sym] at off
  have sq : gap₂ M ^ 2 = ((A 0 0).re-(A 1 1).re)^2 + 4*Complex.normSq (A 0 1) := by
    apply Real.sq_sqrt
    simp only [Complex.sub_re]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have det : A.det = (lowerLevel M : ℂ)*upperLevel M := by
    rw [Matrix.det_fin_two,off,← real_entry 0,← real_entry 1,← Complex.ofReal_mul]
    norm_cast
    unfold lowerLevel upperLevel center
    change _ = (((A 0 0).re+(A 1 1).re)/2-gap₂ M/2)*(((A 0 0).re+(A 1 1).re)/2+gap₂ M/2)
    nlinarith [sq]
  change A.charpoly = _
  rw [Matrix.charpoly_fin_two,trace,det,map_add,map_mul]
  ring

theorem total_hermitian {L} (xs : List (Regular L)) : (total xs).IsHermitian := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact (regular_hermitian x).add ih

theorem block_hermitian {N} (t : Trial N) (ω : Disorder) (o : ℤ) (b : ℕ) :
    (t.block ω o b).IsHermitian := by
  have bare : (bareDiagonal ω o 1).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext s
    simp
  exact (bare.add (total_hermitian _)).add (total_hermitian _)

end ImbrieModel.RegularRun
