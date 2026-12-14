import imbrie.ext.weak_link.Locality
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Operator-norm remainder after cancelling the first order of a restored cut. -/
noncomputable section

open MBL Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace WeakLink.Approx

variable {n : Type*} [Fintype n] [DecidableEq n]

private def cutRotation (S : Matrix n n ℂ) (h : star S = -S) (t : ℝ) :
    unitaryGroup n ℂ := by
  let X := t • S
  have sk : star X = -X := by simp [X,star_smul,h]
  let inv := invertibleExpOfMemBall (𝕂 := ℂ) (x := X)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
  refine ⟨exp X, ?_⟩
  change exp X ∈ unitary (Matrix n n ℂ)
  rw [Unitary.mem_iff,star_exp,sk]
  exact ⟨inv.invOf_mul_self,inv.mul_invOf_self⟩

theorem matrix_exp_skew_unitary (S : Matrix n n ℂ) (h : star S = -S) :
    exp S ∈ unitaryGroup n ℂ := by
  have prop := (cutRotation S h 1).property
  change exp ((1:ℝ) • S) ∈ unitaryGroup n ℂ at prop
  simpa only [one_smul] using prop

private theorem norm_exp_skew_le_one (S : Matrix n n ℂ) (h : star S = -S) (t : ℝ) :
    ‖exp (t • S)‖ ≤ 1 := by
  let U := cutRotation S h t
  have unit : ‖U.val‖ * ‖U.val‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self,show star U.val * U.val = 1 from Unitary.coe_star_mul_self U]
  have one : ‖(1 : Matrix n n ℂ)‖ * ‖(1 : Matrix n n ℂ)‖ = ‖(1 : Matrix n n ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self,star_one,one_mul]
  change ‖U.val‖ ≤ 1
  have split : ‖(1 : Matrix n n ℂ)‖ * (‖(1 : Matrix n n ℂ)‖-1)=0 := by linear_combination one
  rcases mul_eq_zero.mp split with h | h <;> nlinarith [norm_nonneg U.val]

/-- The generator norm also bounds the change of frame itself. -/
theorem matrix_rotation_distance (S : Matrix n n ℂ) (sk : star S = -S) :
    ‖exp S - 1‖ ≤ ‖S‖ := by
  have deriv (t : ℝ) := (hasDerivAt_exp_smul_const S t).hasDerivWithinAt (s := Set.Icc 0 1)
  have bound (t : ℝ) (_ : t ∈ Set.Ico (0:ℝ) 1) : ‖exp (t • S)*S‖ ≤ ‖S‖ := by
    calc
      _ ≤ ‖exp (t • S)‖*‖S‖ := norm_mul_le ..
      _ ≤ 1*‖S‖ := mul_le_mul_of_nonneg_right (norm_exp_skew_le_one S sk t) (norm_nonneg S)
      _ = _ := one_mul _
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => deriv t) bound

/-- If the generator cancels V-B and B is contractively bounded (for example the
diagonal of V), rotating costs at most twice the product of the two norms.
There is no minimum-gap or small-generator hypothesis. -/
theorem matrix_rotation_error (D V B S : Matrix n n ℂ) (sk : star S = -S)
    (cancel : S*D-D*S = B-V) (hb : ‖B‖ ≤ ‖V‖) :
    ‖exp S*(D+V)*exp (-S)-(D+B)‖ ≤ 2*‖S‖*‖V‖ := by
  let A (t : ℝ) := B + t • (V-B)
  let F (t : ℝ) := exp (t • S) * (D+A t) * exp (t • (-S))
  let G (t : ℝ) := exp (t • S) * (S*A t-A t*S) * exp (t • (-S))
  have der (t : ℝ) : HasDerivAt F (G t) t := by
    have hm : HasDerivAt (fun u : ℝ => D+A u) (V-B) t := by
      simpa [A] using (((hasDerivAt_id' t).smul_const (V-B)).const_add B).const_add D
    have hp := ((hasDerivAt_exp_smul_const S t).mul hm).mul
      (hasDerivAt_exp_smul_const' (-S) t)
    apply hp.congr_deriv
    dsimp [G]
    rw [show V-B = D*S-S*D by rw [← neg_sub B V, ← cancel]; abel]
    noncomm_ring
  have bound (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖G t‖ ≤ 2*‖S‖*‖V‖ := by
    have ht' : 0 ≤ 1-t := by linarith [ht.2]
    have he : A t = (1-t) • B + t • V := by simp [A,sub_smul,smul_sub]; abel
    have ha : ‖A t‖ ≤ ‖V‖ := by
      rw [he]
      calc
        _ ≤ ‖(1-t) • B‖ + ‖t • V‖ := norm_add_le ..
        _ = (1-t)*‖B‖ + t*‖V‖ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg,ht',ht.1]
        _ ≤ (1-t)*‖V‖ + t*‖V‖ := by gcongr
        _ = ‖V‖ := by ring
    have hsk : star (-S) = -(-S) := by simp [sk]
    have hc := (norm_sub_le (S*A t) (A t*S)).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
    calc
      ‖G t‖ ≤ (‖exp (t • S)‖ * ‖S*A t-A t*S‖) * ‖exp (t • (-S))‖ :=
        (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      _ ≤ (1*(‖S‖*‖A t‖+‖A t‖*‖S‖))*1 := by
        gcongr
        · exact norm_exp_skew_le_one S sk t
        · exact norm_exp_skew_le_one (-S) hsk t
      _ ≤ 2*‖S‖*‖V‖ := by nlinarith [mul_le_mul_of_nonneg_left ha (norm_nonneg S)]
  simpa [F,A] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (der t).hasDerivWithinAt) bound

/-- A single unitary realizes both bounds in the exact child frame. -/
theorem exists_matrix_cut_rotation (D V B S : Matrix n n ℂ) (sk : star S = -S)
    (cancel : S*D-D*S = B-V) (hb : ‖B‖ ≤ ‖V‖) :
    ∃ W : unitaryGroup n ℂ, ‖(W : Matrix n n ℂ)-1‖ ≤ ‖S‖ ∧
      ‖(W : Matrix n n ℂ)*(D+V)*star (W : Matrix n n ℂ)-(D+B)‖ ≤ 2*‖S‖*‖V‖ := by
  refine ⟨cutRotation S sk 1, ?_, ?_⟩
  · simpa [cutRotation] using matrix_rotation_distance S sk
  · simpa [cutRotation,star_exp,sk] using matrix_rotation_error D V B S sk cancel hb

theorem cut_rotation_distance {L : ℕ} (S : Op L) (sk : star S = -S) :
    ‖exp S - 1‖ ≤ ‖S‖ :=
  matrix_rotation_distance S sk

theorem cut_rotation_error {L : ℕ} (D V B S : Op L) (sk : star S = -S)
    (cancel : S*D-D*S = B-V) (hb : ‖B‖ ≤ ‖V‖) :
    ‖exp S*(D+V)*exp (-S)-(D+B)‖ ≤ 2*‖S‖*‖V‖ :=
  matrix_rotation_error D V B S sk cancel hb

theorem exists_cut_rotation {L : ℕ} (D V B S : Op L) (sk : star S = -S)
    (cancel : S*D-D*S = B-V) (hb : ‖B‖ ≤ ‖V‖) :
    ∃ W : unitaryGroup (Config L) ℂ, ‖(W : Op L)-1‖ ≤ ‖S‖ ∧
      ‖(W : Op L)*(D+V)*star (W : Op L)-(D+B)‖ ≤ 2*‖S‖*‖V‖ :=
  exists_matrix_cut_rotation D V B S sk cancel hb

end WeakLink.Approx
