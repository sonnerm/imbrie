import imbrie.ext.anderson.weak_box.RatioKernel

/-! The reciprocal operator in the averaged Anderson transfer operator. -/
open MeasureTheory Set Filter
open scoped ENNReal

namespace AndersonTransfer

noncomputable abbrev ComplexL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Inversion on the punctured real line, with its Jacobian. -/
theorem lintegral_reciprocal (g : ℝ → ℝ≥0∞) :
    (∫⁻ x, g x) = ∫⁻ s : ℝ, ENNReal.ofReal |(s ^ 2)⁻¹| * g s⁻¹ := by
  let f := fun s : ℝ => s⁻¹
  have himg : f '' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact inv_ne_zero hr
    · intro hs
      exact ⟨s⁻¹, inv_ne_zero hs, inv_inv _⟩
  have hd : ∀ s ∈ ({0}ᶜ : Set ℝ), HasDerivWithinAt f (-(s^2)⁻¹) {0}ᶜ s := by
    intro s hs
    exact (hasDerivAt_inv hs).hasDerivWithinAt
  have h := lintegral_image_deriv (measurableSet_singleton (0:ℝ)).compl hd
    (fun _ _ _ _ h => inv_injective h) g
  simpa only [himg, restrict_compl_singleton, abs_neg, f] using h

theorem reciprocal_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun s : ℝ => s⁻¹) volume volume := by
  refine ⟨measurable_inv, Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hS hzero
  rw [Measure.map_apply measurable_inv hS]
  let D := S \ {0}
  have hD : volume D = 0 := measure_mono_null Set.sdiff_subset hzero
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => s⁻¹) D := by
    intro s hs
    exact (hasDerivAt_inv hs.2).differentiableAt.differentiableWithinAt
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hD
  apply measure_mono_null (t := ((fun s : ℝ => s⁻¹) '' D) ∪ {0})
  · intro s hs
    by_cases h : s = 0
    · exact Or.inr h
    · exact Or.inl ⟨s⁻¹, ⟨hs, inv_ne_zero h⟩, inv_inv s⟩
  · exact measure_union_null hnull (measure_singleton 0)

/-- Formula for the reciprocal operator on representatives of complex L². -/
noncomputable def reciprocalRep (f : ℝ → ℂ) (s : ℝ) : ℂ := |s⁻¹| • f s⁻¹

theorem reciprocalRep_aestronglyMeasurable {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (reciprocalRep f) volume :=
  ((measurable_abs.comp measurable_inv).aestronglyMeasurable).smul
    (hf.comp_quasiMeasurePreserving reciprocal_quasiMeasurePreserving)

theorem reciprocal_eLpNorm {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (reciprocalRep f) 2 volume = eLpNorm f 2 volume := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (reciprocalRep_aestronglyMeasurable hf), ENNReal.toReal_ofNat]
  congr 1
  simp only [ENNReal.rpow_two]
  rw [lintegral_reciprocal (fun x => ‖f x‖ₑ ^ 2)]
  apply lintegral_congr
  intro s
  simp only [reciprocalRep, enorm_smul, mul_pow, Real.enorm_eq_ofReal_abs, abs_abs]
  congr 1
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← abs_pow, inv_pow]

theorem reciprocal_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (reciprocalRep f) 2 volume :=
  memLp_iff.mpr ((reciprocal_eLpNorm hf.aestronglyMeasurable).symm ▸ hf.eLpNorm_lt_top)

noncomputable def reciprocalLp (f : ComplexL2) : ComplexL2 :=
  (reciprocal_memLp (Lp.memLp f)).toLp (reciprocalRep f)

theorem reciprocalLp_ae (f : ComplexL2) :
    ⇑(reciprocalLp f) =ᵐ[volume] reciprocalRep f :=
  MemLp.coeFn_toLp _

private theorem ae_inv_comp {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    ∀ᵐ s : ℝ, f s⁻¹ = g s⁻¹ := reciprocal_quasiMeasurePreserving.tendsto_ae h

theorem reciprocalLp_involutive : Function.Involutive reciprocalLp := by
  intro f
  apply Lp.ext
  filter_upwards [reciprocalLp_ae (reciprocalLp f), ae_inv_comp (reciprocalLp_ae f),
    (countable_singleton (0 : ℝ)).ae_notMem volume] with s h₁ h₂ hs
  rw [h₁, reciprocalRep, h₂, reciprocalRep, inv_inv, abs_inv, smul_smul,
    inv_mul_cancel₀ (abs_ne_zero.mpr hs), one_smul]

/-- The weighted reciprocal map is a complex-linear surjective isometry of L². -/
noncomputable def reciprocalIsometry : ComplexL2 ≃ₗᵢ[ℂ] ComplexL2 :=
  LinearIsometryEquiv.ofSurjective
    { toFun := reciprocalLp
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [reciprocalLp_ae (f+g), ae_inv_comp (Lp.coeFn_add f g),
          Lp.coeFn_add (reciprocalLp f) (reciprocalLp g),
          reciprocalLp_ae f, reciprocalLp_ae g] with s h₁ h₂ h₃ h₄ h₅
        simp only [h₁, reciprocalRep, h₂, Pi.add_apply, smul_add, h₃, h₄, h₅]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [reciprocalLp_ae (c • f), ae_inv_comp (Lp.coeFn_smul c f),
          Lp.coeFn_smul c (reciprocalLp f), reciprocalLp_ae f] with s h₁ h₂ h₃ h₄
        simpa only [h₁, reciprocalRep, h₂, Pi.smul_apply, h₃, h₄, RingHom.id_apply]
          using (smul_comm |s⁻¹| c (f s⁻¹))
      norm_map' := by
        intro f
        exact (Lp.norm_toLp _ (reciprocal_memLp (Lp.memLp f))).trans (congrArg ENNReal.toReal (reciprocal_eLpNorm (Lp.aestronglyMeasurable f))) }
    reciprocalLp_involutive.surjective

theorem reciprocalIsometry_apply_ae (f : ComplexL2) :
    ⇑(reciprocalIsometry f) =ᵐ[volume] reciprocalRep f := reciprocalLp_ae f

/-- Restriction after inversion corresponds to the reciprocal set before it. -/
theorem reciprocal_indicator (S : Set ℝ) (f : ℝ → ℂ) :
    S.indicator (reciprocalRep f) =
      reciprocalRep (((fun t : ℝ => t⁻¹) ⁻¹' S).indicator f) := by
  classical
  funext s
  by_cases hs : s ∈ S <;> simp [reciprocalRep, hs]

/-- Exact norm identity for the large-|s| part of the reciprocal operator.
The two sides assign the same integral to the omitted pole. -/
theorem reciprocal_tail_norm (B : ℝ) (hB : 0 < B) (f : ComplexL2) :
    eLpNorm ({s : ℝ | B < |s|}.indicator (⇑(reciprocalIsometry f))) 2 volume =
      eLpNorm ({s : ℝ | |s| < B⁻¹}.indicator (⇑f)) 2 volume := by
  classical
  rw [eLpNorm_congr_ae ((reciprocalIsometry_apply_ae f).indicator (s := {s : ℝ | B < |s|})),
    reciprocal_indicator, reciprocal_eLpNorm ((Lp.aestronglyMeasurable f).indicator
      (measurable_inv (measurableSet_lt measurable_const measurable_abs)))]
  apply eLpNorm_congr_ae
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with s hs
  have ha : 0 < |s| := abs_pos.mpr hs
  have h : B < |s⁻¹| ↔ |s| < B⁻¹ := by
    rw [abs_inv]
    constructor <;> intro h <;> apply (lt_inv_comm₀ (by positivity) (by positivity)).mp h
  simp [indicator_apply, -abs_inv, h]

end AndersonTransfer
