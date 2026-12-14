import imbrie.ext.bounded_mbl.Basic
import imbrie.ext.anderson.weak_box.WeakBoxSpin

/-! # All-length localization of the zero-interaction slice -/

open MeasureTheory MBL Matrix
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

theorem map_unif_mul {a : ℝ} (ha : a ≠ 0) :
    WeakLink.unif.map (a * ·) = Anderson.boxLaw |a| := by
  have pre : (a * ·) ⁻¹' Set.Icc (-|a|) |a| = Set.Icc (-1 : ℝ) 1 := by
    ext x
    change (-|a| ≤ a*x ∧ a*x ≤ |a|) ↔ (-1 ≤ x ∧ x ≤ 1)
    rw [← abs_le, ← abs_le, abs_mul]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ (abs_pos.mpr ha) : |a| * |x| ≤ |a| * 1 ↔ |x| ≤ 1)
  have dens : (fun x => (Anderson.boxDensity |a| x : ℝ≥0∞)) =
      (Set.Icc (-|a|) |a|).indicator (fun _ => ENNReal.ofReal (1/(2*|a|))) := by
    funext x
    by_cases h : |x| ≤ |a|
    · rw [Set.indicator_of_mem (show x ∈ Set.Icc (-|a|) |a| from abs_le.mp h)]
      simp [Anderson.boxDensity,h,ENNReal.ofReal]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (-|a|) |a| from fun hm => h (abs_le.mpr hm))]
      simp [Anderson.boxDensity,h]
  rw [Anderson.boxLaw,dens,withDensity_indicator measurableSet_Icc,withDensity_const,
    WeakLink.unif,Measure.map_smul,← pre,← Measure.restrict_map (by fun_prop) measurableSet_Icc,
    Real.map_volume_mul_left ha,Measure.restrict_smul,smul_smul]
  congr 1
  rw [abs_inv,one_div,_root_.mul_inv_rev,ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat, mul_comm]
  all_goals fun_prop

private theorem hop_eq {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    hop i j = (2 : ℂ) • (siteOp i (star Anderson.lower) * siteOp j Anderson.lower +
      star (siteOp i (star Anderson.lower) * siteOp j Anderson.lower)) := by
  rw [star_mul,Anderson.star_siteOp,Anderson.star_siteOp,star_star,
    Anderson.siteOp_commute hij.symm (star Anderson.lower) Anderson.lower]
  ext s t
  simp only [hop,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Anderson.siteOp_mul_siteOp_apply hij]
  split_ifs
  · generalize s i = x
    generalize t i = y
    generalize s j = z
    generalize t j = w
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> norm_num [pauli,Anderson.lower,Matrix.star_apply]
  · ring

theorem free_ham {J : ℝ} (hJ : J ≠ 0) (ω : Disorder) (L : ℕ) :
    hamiltonian J 0 L ω = (2*(J : ℂ)) • Anderson.spinFamily L (fun i => -J⁻¹*ω i) +
      (∑ i : Fin L, (ω i.val : ℂ)) • (1 : Op L) := by
  have hz : pauli 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-2 : ℂ) • Anderson.occupation := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli,Anderson.occupation, Matrix.one_apply]
  unfold hamiltonian chainHam Anderson.spinFamily Anderson.hamiltonian
  rw [Finset.smul_sum,Finset.sum_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz,Anderson.siteOp_add,MFI.siteOp_one,Anderson.siteOp_smul]
  have hscalar : (2*(J : ℂ))*((-J⁻¹*ω i.val : ℝ) : ℂ) = (ω i.val : ℂ)*(-2) := by
    have hn : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
    push_cast; field_simp [hn]
  by_cases hi : i.val+1 < L
  · have hn : i ≠ (⟨i.val+1,hi⟩ : Fin L) := by intro e; have := congrArg Fin.val e; simp at this
    simp only [hi,↓reduceDIte,Complex.ofReal_zero,zero_smul,add_zero,hop_eq hn,
      smul_add,smul_smul,hscalar]
    rw [mul_comm (J : ℂ) 2]; abel
  · simp only [hi,↓reduceDIte,add_zero,smul_add,smul_smul,hscalar,add_comm,zero_add]

/-- At zero interaction and every real hopping, the bounded model has exact
exponent-one ensemble localization uniformly over all sites and lengths. -/
theorem isLIOMLocalized_free (J : ℝ) : IsLIOMLocalized law (hamiltonian J 0) := by
  by_cases hJ : J = 0
  · subst J; exact isLIOMLocalized_zero 0
  let a := -J⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hJ)
  let f (ω : Disorder) : Anderson.Disorder := fun i => a*ω i
  have hf : Measurable f := by dsimp [f]; fun_prop
  let := Anderson.isProbabilityMeasure_boxLaw (abs_pos.mpr ha)
  have hmap : law.map f = Anderson.disorderLaw (Anderson.boxLaw |a|) := by
    unfold law Anderson.disorderLaw
    rw [Measure.infinitePi_map_pi (f := fun (_ : ℕ) x => a*x) _ (by intro i; fun_prop)]
    simp only [map_unif_mul ha]
  obtain ⟨w⟩ := Anderson.weakBox_liom |a| (abs_pos.mpr ha)
  refine ⟨{ w with U := fun L ω => w.U L (f ω), conserved := ?_, tail_bound := ?_ }⟩
  · intro L
    let P (v : Anderson.Disorder) := ∀ i : Fin L, Commute (Anderson.spinFamily L v) (lbit (w.U L v) i 2)
    have h : ∀ᵐ v ∂law.map f, P v := by rw [hmap]; exact w.conserved L
    filter_upwards [ae_of_ae_map hf.aemeasurable h] with ω hw
    intro i
    rw [free_ham hJ]
    exact ((hw i).smul_left _).add_left ((Commute.one_left _).smul_left _)
  · intro L i M hM
    let event := {v : Anderson.Disorder | ∃ (a : Fin 3) (r : ℕ), M < Real.exp ((r : ℝ)/w.ξ) * tail (w.U L v) i a r}
    change law (f ⁻¹' event) ≤ _
    refine (Measure.le_map_apply (μ := law) hf.aemeasurable event).trans ?_
    rw [hmap]
    exact w.tail_bound L i M hM

theorem isPLIOMLocalized_free (J : ℝ) : IsPLIOMLocalized law (hamiltonian J 0) 1 :=
  (isLIOMLocalized_free J).pliom

end BoundedMBL
