import imbrie.ext.bounded_mbl.ActiveBinMultiplier
import imbrie.ext.bounded_mbl.ActiveBinTail
import imbrie.ext.bounded_mbl.SpectatorGenerator

/-! # Exact inversion on the actual coupled transitions

Quantize the energies in units g/18. Well-separated transitions connect
distinct integer bins. The inverse for the integer bins is a small Schur
multiplier, including bins of arbitrary multiplicity. The half-bin
quantization error is diagonal and can be absorbed in operator norm. -/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

/-- A dimension-independent bound for the exact canonical inverse tested
only where the source matrix is nonzero. All other levels may coincide. -/
theorem swGenerator_active_bound {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (V : Matrix n n ℂ) {g : ℝ} (hg : 0<g)
    (pass : ∀ i j, V i j≠0 → g≤|e i-e j|) : ‖swGenerator e V‖ ≤ (18/g)*‖V‖ := by
  classical
  let k : ℝ := 18/g
  have hk : 0<k := div_pos (by norm_num) hg
  let z (i : n) := ⌊k*e i⌋
  let r (i : n) := k*e i-(z i:ℝ)-1/2
  have rem (i : n) : |r i|≤1/2 := by
    change |Int.fract (k*e i)-1/2|≤1/2
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (k*e i)],by linarith [Int.fract_lt_one (k*e i)]⟩
  have diff (i j : n) : (↑(z i-z j):ℝ)+(r i-r j)=k*(e i-e j) := by
    simp only [r,Int.cast_sub]; ring
  have far (i j : n) (nz : V i j≠0) : 17≤|z i-z j| := by
    have lo := mul_le_mul_of_nonneg_left (pass i j nz) hk.le
    rw [show k*g=18 by dsimp [k]; field_simp,← abs_of_pos hk,← abs_mul,← diff] at lo
    have err := (abs_sub (r i) (r j)).trans (add_le_add (rem i) (rem j))
    have h : (17:ℝ)≤|((z i-z j:ℤ):ℝ)| := by linarith [abs_add_le ((z i-z j:ℤ):ℝ) (r i-r j)]
    exact_mod_cast h
  let m (i : n) (u : ℤ) : ℂ := if 17≤|z i-u| then (((((z i-u:ℤ):ℝ)⁻¹):ℝ):ℂ) else 0
  have rows (i : n) : ∑ u ∈ Finset.univ.image z, ‖m i u‖^2 ≤ (1/2:ℝ)^2 := by
    have tail := sum_inv_sq_far_bins (Finset.univ.image z) (z i)
    rw [Finset.sum_filter] at tail
    have eq (u : ℤ) : ‖m i u‖^2 = if 17≤|z i-u| then (((z i-u:ℤ):ℝ)⁻¹)^2 else 0 := by
      by_cases f : 17≤|z i-u|
      · simp only [m,f,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      · simp [m,f]
    simp_rw [eq]
    linarith
  let A := swGenerator e V
  let D : Matrix n n ℂ := diagonal (fun i => (r i : ℂ))
  have nd : ‖D‖≤1/2 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using rem i
  let T := (k:ℂ) • V-(D*A-A*D)
  have repr : A=Matrix.of (fun i j => m i (z j)*T i j) := by
    ext i j
    by_cases zero : V i j=0
    · simp [A,swGenerator,T,D,mul_diagonal,diagonal_mul,zero]
    have f := far i j zero
    have den : e i-e j≠0 := abs_pos.mp (hg.trans_le (pass i j zero))
    have zd : z i-z j≠0 := by intro h; simp [h] at f
    have dz : ((((z i-z j:ℤ):ℝ):ℂ))≠0 := by exact_mod_cast zd
    have de : ((e i-e j:ℝ):ℂ)≠0 := by exact_mod_cast den
    have val : ((((z i-z j:ℤ):ℝ):ℂ)) + ((r i:ℂ)-(r j:ℂ))=(k:ℂ)*((e i-e j:ℝ):ℂ) := by
      exact_mod_cast diff i j
    simp only [A,swGenerator,T,D,m,f,ite_true,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,mul_diagonal,diagonal_mul,Complex.ofReal_inv]
    field_simp [de,dz]
    linear_combination val
  have nt : ‖T‖≤k*‖V‖+‖A‖ := by
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · simp [norm_smul,abs_of_pos hk]
    · refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_right nd (norm_nonneg A)]
  have bound := norm_schur_of_bin_row_sq z m T (c:=1/2) (by norm_num) rows
  rw [← repr] at bound
  change ‖A‖≤k*‖V‖
  linarith

end BoundedMBL
