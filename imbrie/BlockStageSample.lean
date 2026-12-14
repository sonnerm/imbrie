import imbrie.BlockStageRun
import imbrie.BlockStageCompletion

noncomputable section
open MBL Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open RegularRun Prefix
open RegularRun.Spin (up down)

private theorem spin_cases (i : Config 1) : i=up ∨ i=down := by
  have e := spinLabel.symm_apply_apply i
  generalize v : spinLabel i = a at e
  fin_cases a <;> first | exact Or.inl e.symm | exact Or.inr e.symm

theorem label_gap {K : Op 1} (h : K.IsHermitian) {i j : Config 1} (ne : i ≠ j) :
    |h.eigenvalues i-h.eigenvalues j| = gap₂ K := by
  have eq := level_polynomial K h
  change (Matrix.reindex spinLabel spinLabel K).charpoly = _ at eq
  rw [Matrix.charpoly_reindex,h.charpoly_eq,← Equiv.prod_comp spinLabel.symm,Fin.prod_univ_two] at eq
  have values (z : ℝ) :
      (z-h.eigenvalues up)*(z-h.eigenvalues down) = (z-lowerLevel K)*(z-upperLevel K) := by
    have e := congrArg (Polynomial.eval (z : ℂ)) eq
    simp only [eval_mul,eval_sub,eval_X,eval_C] at e
    apply Complex.ofReal_injective
    push_cast
    exact e
  have gap : |h.eigenvalues up-h.eigenvalues down| = gap₂ K := by
    apply (sq_eq_sq₀ (abs_nonneg _) (show 0 ≤ gap₂ K from Real.sqrt_nonneg _)).mp
    rw [sq_abs,← (level_spacing K).2]
    have prod := values 0
    have one := values 1
    have sum : h.eigenvalues up + h.eigenvalues down = lowerLevel K + upperLevel K := by nlinarith
    nlinarith [congrArg (fun v : ℝ => v^2) sum]
  rcases spin_cases i with rfl | rfl <;> rcases spin_cases j with rfl | rfl
  · contradiction
  · exact gap
  · rw [abs_sub_comm]; exact gap
  · contradiction

/-- Every raw origin vanishes at a pure, fully open one-cell cutoff, including its diagonal. -/
theorem pure_residual {K : Op 1} (h : K.IsHermitian) (χ : Birth.Stage.Cutoff)
    (W : Op 1) {δ : ℝ} (pos : 0 < δ) (enough : 2*δ ≤ gap₂ K) :
    (oneCell h 1).residual χ δ W = 0 := by
  let f := oneCell h 1
  apply f.physical.symm.injective
  change f.physical.symm (f.residual χ δ W) = f.physical.symm 0
  rw [map_zero]
  ext i j
  rw [f.residual_entry]
  by_cases eq : i=j
  · subst j
    have diag : f.physical.symm (f.O W) i i = 0 := by
      simp only [Frame.O,Frame.D,map_sub,StarAlgEquiv.symm_apply_apply,Matrix.sub_apply,diagonal_apply_eq]
      rw [oneCell_table]; simp [f]
    rw [diag,mul_zero]; rfl
  · have bound : 2 ≤ |(f.energy i-f.energy j)/δ| := by
      rw [abs_div,abs_of_pos pos,le_div_iff₀ pos]
      change _ ≤ |h.eigenvalues i-h.eigenvalues j|
      rw [label_gap h eq]; exact enough
    simp [χ.one _ bound]

namespace Sample
open RegularRun.Spin.Sample

theorem actual_gate : birthGate window.block window.first.birthThreshold = 1 := by
  have ht : window.first.birthThreshold = test.birthThreshold := by
    change (finish ω 0 4 test).birthThreshold = _
    simp only [finish,decision_born,↓reduceIte]
  rw [ht,sample_threshold]
  exact birthGate_one (by norm_num) sample_gap

theorem no_raw (x : Word 1) (hx : x ∈ window.stage.active) : (window.stage.raw x).value = 0 := by
  have h := (List.mem_filter.mp hx).2
  change decide (4 ≤ x.degree ∧ x.degree < 6) = true at h
  simp only [decide_eq_true_eq] at h
  have fac : RegularRun.δ num ω 0 x.degree = (13/16)*(1/2)^x.degree := by
    rw [RegularRun.δ,radius,Real.rpow_mul_natCast (by norm_num [num,Birth.Construction.num])]
    change _ * (num.ε ^ num.κpre)^_ = _
    rw [Birth.Construction.prefixFactor]
  change (oneCell (block_hermitian _ _ _ _) (birthGate window.block window.first.birthThreshold)).residual χ
    (RegularRun.δ num ω 0 x.degree) x.value = 0
  rw [actual_gate,fac]
  apply pure_residual
  · positivity
  · apply le_trans _ sample_gap
    rcases (by omega : x.degree=4 ∨ x.degree=5) with e | e <;> norm_num [e]

theorem pending_zero : window.stage.pending = 0 := by
  apply List.sum_eq_zero
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  unfold Stage.origin
  rw [no_raw x hx]
  simp [GraphRotation.ConnectorGraded.Exact.defectSum]

theorem no_comparison :
    ¬ gap₂ (boxHam γ ω 0 1) < (Real.sqrt (3*(4:ℕ))+1)*num.ε^(num.κB*(4:ℕ)) := by
  have old := original_test
  change decide (gap₂ (boxHam γ ω 0 1) <
    (Real.sqrt (3*(3:ℕ))+1)*num.ε^(num.κB*(3:ℕ))) = false at old
  simp only [decide_eq_false_iff_not,not_lt] at old ⊢
  have factor (k : ℕ) : num.ε^(num.κB*k) = (1/2 : ℝ)^k := by
    rw [Real.rpow_mul_natCast (by norm_num [num,Birth.Construction.num])]
    change (num.ε^num.κpre)^k = _
    rw [Birth.Construction.prefixFactor]
  rw [factor] at old ⊢
  norm_num at old ⊢
  have hs := Real.sq_sqrt (show 0 ≤ (12 : ℝ) by norm_num)
  nlinarith

end Sample
end ImbrieModel.BlockStage
