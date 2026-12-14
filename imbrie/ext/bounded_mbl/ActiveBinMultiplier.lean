import imbrie.ext.bounded_mbl.GapMultiplier

/-! # Schur multipliers with repeated column bins -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

/-- If the multiplier is constant on each column bin in a given row, only
the distinct occupied bins enter the row square sum. The column multiplicity
is unrestricted and the set of possible bin labels may be infinite. -/
theorem norm_schur_of_bin_row_sq {n β : Type*} [Fintype n] [DecidableEq n] [DecidableEq β]
    (bin : n → β) (f : n → β → ℂ) (R : Matrix n n ℂ) {c : ℝ} (hc : 0≤c)
    (rows : ∀ i, ∑ b ∈ Finset.univ.image bin, ‖f i b‖^2 ≤ c^2) :
    ‖Matrix.of (fun i j => f i (bin j)*R i j)‖ ≤ c*‖R‖ := by
  classical
  let bins := Finset.univ.image bin
  have mem (j : n) : bin j ∈ bins := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let M := Matrix.of fun i j => f i (bin j)*R i j
  change ‖M‖ ≤ _
  rw [Matrix.cstar_norm_def M]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let part (b : β) : EuclideanSpace ℂ n := WithLp.toLp 2 fun j => if b=bin j then x j else 0
  let act (A : Matrix n n ℂ) := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have entry (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (i : n) :
      (act A v) i = ∑ j, A i j*v j := by
    change (toEuclideanCLM (n := n) (𝕜 := ℂ) A v) i = _
    rw [ofLp_toEuclideanCLM]
    rfl
  have eq (i : n) : (act M x) i = ∑ b ∈ bins, f i b*(act R (part b)) i := by
    simp only [entry,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change f i (bin j)*R i j*x j=∑ b ∈ bins, f i b*(R i j*(if b=bin j then x j else 0))
    rw [Finset.sum_eq_single (bin j)]
    · simp [mul_assoc]
    · intro b _ h
      simp [h]
    · exact fun h => (h (mem j)).elim
  have row (i : n) : ‖(act M x) i‖^2 ≤ c^2*∑ b ∈ bins, ‖(act R (part b)) i‖^2 := by
    rw [eq]
    calc
      _ ≤ (∑ b ∈ bins, ‖f i b*(act R (part b)) i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
      _ = (∑ b ∈ bins, ‖f i b‖*‖(act R (part b)) i‖)^2 := by simp only [norm_mul]
      _ ≤ (∑ b ∈ bins, ‖f i b‖^2)*∑ b ∈ bins, ‖(act R (part b)) i‖^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (rows i) (by positivity)
  have sqNorm (u : EuclideanSpace ℂ n) : ‖u‖^2=∑ i, ‖u i‖^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  have split : ∑ b ∈ bins, ‖part b‖^2=‖x‖^2 := by
    simp only [sqNorm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (bin j)]
    · change ‖if bin j=bin j then x j else 0‖^2=_
      simp
    · intro b _ h
      change ‖if b=bin j then x j else 0‖^2=_
      simp [h]
    · exact fun h => (h (mem j)).elim
  have op (b : β) : ‖act R (part b)‖^2 ≤ ‖R‖^2*‖part b‖^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [act,l2_opNorm_toEuclideanCLM] using (act R).le_opNorm (part b)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖act M x‖^2 = ∑ i, ‖(act M x) i‖^2 := sqNorm _
    _ ≤ ∑ i, c^2*∑ b ∈ bins, ‖(act R (part b)) i‖^2 := Finset.sum_le_sum fun i _ => row i
    _ = c^2 * ∑ b ∈ bins, ‖act R (part b)‖^2 := by rw [← Finset.mul_sum,Finset.sum_comm]; simp only [sqNorm]
    _ ≤ c^2 * ∑ b ∈ bins, ‖R‖^2*‖part b‖^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => op b) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,split]; ring

end BoundedMBL
