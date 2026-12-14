import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # The operator-norm perturbation bound for Hermitian eigenvalues in descending order -/

noncomputable section
open Matrix Module
open scoped InnerProductSpace Matrix.Norms.L2Operator
namespace BoundedMBL.OrderedHermitianWeyl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {n : ℕ}

private def flag (b : OrthonormalBasis (Fin n) ℂ E) (S : Finset (Fin n)) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (fun j : S => b j.val))

omit [FiniteDimensional ℂ E] in
private theorem dim_flag (b : OrthonormalBasis (Fin n) ℂ E) (S : Finset (Fin n)) :
    finrank ℂ (flag b S)=S.card := by
  rw [← Fintype.card_coe]
  exact finrank_span_eq_card (b.toBasis.linearIndependent.comp (fun j : S => j.val) Subtype.val_injective)

omit [FiniteDimensional ℂ E] in
private theorem orth_flag (b : OrthonormalBasis (Fin n) ℂ E) {S : Finset (Fin n)} {v : E}
    (hv : v∈flag b S) {i : Fin n} (hi : i∉S) : ⟪b i,v⟫_ℂ=0 := by
  change v ∈ Submodule.span ℂ _ at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact b.orthonormal.2 (fun h => hi (h.symm ▸ j.property))
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_right,ha,hb]
  | smul c a _ ha => simp [inner_smul_right,ha]

private theorem ray {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : finrank ℂ E=n) (v : E) :
    (⟪v,T v⟫_ℂ).re = ∑ i,hT.eigenvalues hn i*‖⟪hT.eigenvectorBasis hn i,v⟫_ℂ‖^2 := by
  let b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner v (T v),Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq := hT.eigenvectorBasis_apply_self_apply hn v i
  simp only [OrthonormalBasis.repr_apply_apply] at eq
  change (⟪v,b i⟫_ℂ*⟪b i,T v⟫_ℂ).re=_
  rw [eq,← mul_assoc,mul_comm (⟪v,b i⟫_ℂ),mul_assoc]
  change ((hT.eigenvalues hn i : ℂ) * (⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ)).re = _
  rw [Complex.re_ofReal_mul]
  congr 1
  change RCLike.re (⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ) = ‖⟪b i,v⟫_ℂ‖^2
  rw [inner_mul_symm_re_eq_norm,norm_mul,norm_inner_symm v,pow_two]

private theorem ordered_one {A B : E →ₗ[ℂ] E} (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hn : finrank ℂ E=n) (c : ℝ) (i : Fin n) :
    ha.eigenvalues hn i-hb.eigenvalues hn i-c ≤ ‖(A-B-(c:ℂ) • LinearMap.id).toContinuousLinearMap‖ := by
  let a := ha.eigenvectorBasis hn
  let b := hb.eigenvectorBasis hn
  let P := flag a (Finset.Iic i)
  let Q := flag b (Finset.Ici i)
  have nd : ¬Disjoint P Q := by
    intro hd
    have h := Submodule.finrank_add_finrank_le_of_disjoint hd
    rw [show finrank ℂ P = _ from dim_flag a (Finset.Iic i),
      show finrank ℂ Q = _ from dim_flag b (Finset.Ici i),Fin.card_Iic,Fin.card_Ici,hn] at h
    omega
  rw [Submodule.disjoint_def] at nd
  push Not at nd
  obtain ⟨v,hp,hq,hv⟩ := nd
  have lower : ha.eigenvalues hn i*‖v‖^2 ≤ (⟪v,A v⟫_ℂ).re := by
    rw [ray ha hn,← a.sum_sq_norm_inner_right v,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j ≤ i
    · exact mul_le_mul_of_nonneg_right (ha.eigenvalues_antitone hn h) (sq_nonneg _)
    · have z := orth_flag a hp (show j∉Finset.Iic i by simpa using h)
      change _*‖⟪a j,v⟫_ℂ‖^2 ≤ _*‖⟪a j,v⟫_ℂ‖^2
      simp [z]
  have upper : (⟪v,B v⟫_ℂ).re ≤ hb.eigenvalues hn i*‖v‖^2 := by
    rw [ray hb hn,← b.sum_sq_norm_inner_right v,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hb.eigenvalues_antitone hn h) (sq_nonneg _)
    · have z := orth_flag b hq (show j∉Finset.Ici i by simpa using h)
      change _*‖⟪b j,v⟫_ℂ‖^2 ≤ _*‖⟪b j,v⟫_ℂ‖^2
      simp [z]
  let T := (A-B-(c:ℂ) • LinearMap.id).toContinuousLinearMap
  have hbound := (Complex.re_le_norm (⟪v,T v⟫_ℂ)).trans ((norm_inner_le_norm v (T v)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)))
  change (⟪v,A v-B v-(c:ℂ) • v⟫_ℂ).re ≤ ‖v‖*(‖T‖*‖v‖) at hbound
  simp only [inner_sub_right,Complex.sub_re,inner_smul_right,Complex.re_ofReal_mul] at hbound
  rw [show (⟪v,v⟫_ℂ).re=‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) v] at hbound
  apply le_of_mul_le_mul_right (a:=‖v‖^2) _ (sq_pos_of_pos (norm_pos_iff.mpr hv))
  change _≤‖T‖*_
  nlinarith only [lower,upper,hbound]

/-- The scalar displacement is removed before taking the operator norm. -/
theorem sorted_shifted_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (c : ℝ) (i : Fin (Fintype.card ι)) :
    |ha.eigenvalues₀ i-hb.eigenvalues₀ i-c| ≤ ‖A-B-(c:ℂ) • 1‖ := by
  have go {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (d : ℝ) :
      hX.eigenvalues₀ i-hY.eigenvalues₀ i-d ≤ ‖X-Y-(d:ℂ) • 1‖ := by
    rw [Matrix.cstar_norm_def,map_sub,map_sub,map_smul,map_one]
    exact ordered_one (isSymmetric_toEuclideanLin_iff.mpr hX)
      (isSymmetric_toEuclideanLin_iff.mpr hY) finrank_euclideanSpace d i
  apply abs_le.mpr
  have rev := go hb ha (-c)
  rw [Complex.ofReal_neg,neg_smul,show B-A- -((c:ℂ) • 1)= -(A-B-(c:ℂ) • 1) by abel,norm_neg] at rev
  exact ⟨by linarith only [rev],go ha hb c⟩

/-- The index counts eigenvalues with multiplicity, in descending order. -/
theorem sorted_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    |ha.eigenvalues₀ i-hb.eigenvalues₀ i| ≤ ‖A-B‖ := by
  simpa using sorted_shifted_sub_le ha hb 0 i

/-- Matrix labels use the same reindexing of the descending list at both endpoints. -/
theorem shifted_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) (i : ι) :
    |hA.eigenvalues i-hB.eigenvalues i-c| ≤ ‖A-B-(c:ℂ) • 1‖ :=
  sorted_shifted_sub_le hA hB c _

end BoundedMBL.OrderedHermitianWeyl
