import imbrie.ext.anderson.Dynamical

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Anderson

/-- The first L coordinates of the infinite i.i.d. potential have the finite product law. -/
theorem disorderLaw_map_first_sites (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : ℕ) :
    (disorderLaw ν).map (fun ω => fun i : Fin L => ω i.val) = Measure.pi (fun _ : Fin L => ν) := by
  let I := Finset.range L
  let e : I ≃ Fin L :=
    { toFun := fun i => ⟨i.val, Finset.mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin L => ℝ) e
  have hproj : (fun (ω : ℕ → ℝ) (i : Fin L) => ω i.val) = reindex ∘ I.restrict := by
    funext ω i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin L => ℝ) e (I.restrict ω) j).symm
  rw [hproj, ← Measure.map_map reindex.measurable (measurable_pi_iff.mpr fun i : I => measurable_pi_apply i.val), disorderLaw,
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (μ := fun _ : Fin L => ν)

/-- Equality of the finite and infinite product expectations of the all-time amplitude. -/
theorem integral_timeSup_first_sites (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {L : ℕ} (x y : Fin L) :
    (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw ν)) =
      ∫ v, timeSup v x y ∂(Measure.pi (fun _ : Fin L => ν)) := by
  have hm : Measurable (fun (ω : ℕ → ℝ) (i : Fin L) => ω i.val) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  rw [← disorderLaw_map_first_sites ν L, integral_map hm.aemeasurable
    (measurable_timeSup x y).aestronglyMeasurable]

/-- A decay bound under the finite product measure is exactly the repository's input. -/
theorem dynamicalLocalization_iff_finite_product (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    DynamicalLocalization ν ↔
      ∃ A q : ℝ, 0 ≤ A ∧ 0 ≤ q ∧ q < 1 ∧ ∀ L (x y : Fin L),
        (∫ v, timeSup v x y ∂(Measure.pi (fun _ : Fin L => ν))) ≤
          A * q ^ Nat.dist x.val y.val := by
  unfold DynamicalLocalization
  simp_rw [integral_timeSup_first_sites]

/-- The finite-volume eigenfunction correlator. -/
def eigenfunctionCorrelator {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) : ℝ :=
  ∑ k, |(eigenbasis v).val x k * (eigenbasis v).val y k|

theorem timeSup_le_eigenfunctionCorrelator {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    timeSup v x y ≤ eigenfunctionCorrelator v x y := by
  apply ciSup_le
  intro t
  unfold transition
  apply (norm_sum_le _ _).trans
  have hphase (a u : ℝ) : ‖phase a u‖ = 1 := by simp [phase, Complex.norm_exp]
  simp only [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    eigenfunctionCorrelator, abs_mul, le_refl]

theorem eigenfunctionCorrelator_le_one {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    eigenfunctionCorrelator v x y ≤ 1 := by
  let w := (eigenbasis v).val
  have hnorm (i : Fin L) : ∑ k, (w i k)^2 = 1 := (weightsOfBasis (eigenbasis v)).col i
  calc
    eigenfunctionCorrelator v x y ≤ ∑ k, ((w x k)^2 + (w y k)^2) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      change |w x k * w y k| ≤ _
      rw [abs_mul]
      nlinarith [sq_nonneg (|w x k| - |w y k|), sq_abs (w x k), sq_abs (w y k)]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hnorm, hnorm]; norm_num

/-- A nonnegative integral estimate on the correlator gives the exact target with the same A,q. -/
theorem dynamicalLocalization_of_correlator_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ L (x y : Fin L),
      (∫⁻ v, ENNReal.ofReal (eigenfunctionCorrelator v x y) ∂(Measure.pi (fun _ : Fin L => ν))) ≤
        ENNReal.ofReal (A * q ^ Nat.dist x.val y.val)) : DynamicalLocalization ν := by
  apply (dynamicalLocalization_iff_finite_product ν).mpr
  refine ⟨A, q, hA, hq, hq1, ?_⟩
  intro L x y
  have ht (v : Fin L → ℝ) : 0 ≤ timeSup v x y := by
    apply (norm_nonneg (transition v x y 0)).trans
    exact le_ciSup (show BddAbove (Set.range fun t => ‖transition v x y t‖) from
      ⟨1, fun _ ⟨t,ht⟩ => ht ▸ norm_transition_le_one v x y t⟩) 0
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall ht)
    (measurable_timeSup x y).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (pow_nonneg hq _))
  exact (lintegral_mono fun v => ENNReal.ofReal_le_ofReal
    (timeSup_le_eigenfunctionCorrelator v x y)).trans (hbound L x y)

end Anderson
