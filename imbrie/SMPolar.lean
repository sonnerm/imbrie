import imbrie.SLPolar

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ImbrieModel.SMPolar
open SLPolar

/-- Sup norm of `x` on the coordinates in `S`. -/
def supN {κ : Type*} (S : Finset κ) (x : κ → ℝ) : ℝ := ((S.sup fun k => ‖x k‖₊ : ℝ≥0) : ℝ)

/-- Polar coordinates for lintegrals. -/
theorem polar_lintegral {T : Type*} [Fintype T] [Nonempty T] (φ : (T → ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ z, φ z = ∫⁻ y : Metric.sphere (0 : T → ℝ) 1,
      ∫⁻ r : Ioi (0:ℝ), φ (r.1 • y.1)
        ∂(Measure.volumeIoiPow (Module.finrank ℝ (T → ℝ) - 1)) ∂(volume : Measure (T → ℝ)).toSphere := by
  have hmp := (volume : Measure (T → ℝ)).measurePreserving_homeomorphUnitSphereProd
  set e := homeomorphUnitSphereProd (T → ℝ) with he
  have h1 : ∫⁻ z, φ z = ∫⁻ x : ({0}ᶜ : Set (T → ℝ)), φ x
      ∂(volume : Measure (T → ℝ)).comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h1]
  have h2 := hmp.lintegral_comp_emb e.measurableEmbedding (fun p => φ (e.symm p).1)
  simp only [Homeomorph.symm_apply_apply] at h2
  rw [h2, lintegral_prod _ ]
  · rfl
  · exact (hφ.comp (measurable_subtype_coe.comp e.symm.measurable)).aemeasurable

/-- Radial integral of `r^n` over `(0,1]`. -/
theorem lintegral_pow_Ioc (n : ℕ) :
    ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r ^ n) = 1 / ((n : ℝ≥0∞) + 1) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1]
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [integral_pow]
    norm_num
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [← ENNReal.ofReal_natCast, ENNReal.ofReal_add]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le _

/-- Radial integral against `volumeIoiPow`, truncated at `1`. -/
theorem radial_inner (n : ℕ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ r : Ioi (0:ℝ), (Iic (1:ℝ)).indicator F r.1 ∂(Measure.volumeIoiPow n)
      = ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r ^ n) * F r := by
  have hd : Measurable fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.1 ^ n) :=
    (ENNReal.measurable_ofReal.comp ((measurable_subtype_coe).pow_const n))
  have hm : Measurable fun r : Ioi (0:ℝ) => (Iic (1:ℝ)).indicator F r.1 :=
    (hF.indicator measurableSet_Iic).comp measurable_subtype_coe
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  have : ∀ r : Ioi (0:ℝ), (fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.1 ^ n)) r *
      (fun r : Ioi (0:ℝ) => (Iic (1:ℝ)).indicator F r.1) r =
      (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (r ^ n) * F r) r.1 := by
    intro r
    by_cases h : r.1 ≤ 1 <;> simp [indicator, h]
  simp only [Pi.mul_apply]
  rw [lintegral_congr this]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r => (Iic (1:ℝ)).indicator (fun r => ENNReal.ofReal (r ^ n) * F r) r),
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]

/-- Joint measurability of the radial reprojection. -/
theorem measurable_reproj {T : Type*} [Fintype T] (h : (T → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    Measurable fun p : (T → ℝ) × ℝ => h ((p.2 / ‖p.1‖) • p.1) := by
  have : Measurable fun p : (T → ℝ) × ℝ => p.2 / ‖p.1‖ := measurable_snd.div measurable_fst.norm
  exact hh.comp (this.smul measurable_fst)

/-- Polar decomposition of the unit ball in a sup-norm space, integral form. -/
theorem polar_ball {T : Type*} [Fintype T] [Nonempty T] (h : (T → ℝ) → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ z in Metric.closedBall (0 : T → ℝ) 1, h z ≤ Fintype.card T *
      ∫⁻ z in Metric.closedBall (0 : T → ℝ) 1, ∫⁻ u in Ioc (0:ℝ) 1, h ((u / ‖z‖) • z) := by
  set n := Module.finrank ℝ (T → ℝ) - 1 with hn
  have hfin : Module.finrank ℝ (T → ℝ) = Fintype.card T := by simp
  have hcard : 0 < Fintype.card T := Fintype.card_pos
  have hn1 : (n : ℝ≥0∞) + 1 = Fintype.card T := by
    rw [hn, hfin]
    have : Fintype.card T - 1 + 1 = Fintype.card T := Nat.sub_add_cancel hcard
    exact_mod_cast this
  set G : (T → ℝ) → ℝ≥0∞ := fun z => ∫⁻ u in Ioc (0:ℝ) 1, h ((u / ‖z‖) • z) with hG
  have hGm : Measurable G := (measurable_reproj h hh).lintegral_prod_right'
  set g : (T → ℝ) → ℝ≥0∞ := fun y => ∫⁻ u in Ioc (0:ℝ) 1, h (u • y) with hg
  have hind : ∀ (φ : (T → ℝ) → ℝ≥0∞), Measurable φ →
      ∫⁻ z in Metric.closedBall (0 : T → ℝ) 1, φ z =
      ∫⁻ y : Metric.sphere (0 : T → ℝ) 1, ∫⁻ r : Ioi (0:ℝ),
        (Iic (1:ℝ)).indicator (fun r => φ (r • y.1)) r.1 ∂(Measure.volumeIoiPow n)
          ∂(volume : Measure (T → ℝ)).toSphere := by
    intro φ hφ
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
      polar_lintegral _ (hφ.indicator Metric.isClosed_closedBall.measurableSet)]
    refine lintegral_congr fun y => lintegral_congr fun r => ?_
    have hy : ‖y.1‖ = 1 := by simp
    have : r.1 • y.1 ∈ Metric.closedBall (0 : T → ℝ) 1 ↔ r.1 ∈ Iic (1:ℝ) := by
      rw [mem_closedBall_zero_iff, norm_smul, hy, mul_one, Real.norm_eq_abs,
        abs_of_pos r.2]
      rfl
    by_cases hr : r.1 ≤ 1
    · rw [indicator_of_mem (this.2 hr), indicator_of_mem (show r.1 ∈ Iic (1:ℝ) from hr)]
    · rw [indicator_of_notMem (fun h' => hr (this.1 h')),
        indicator_of_notMem (show r.1 ∉ Iic (1:ℝ) from hr)]
  rw [hind h hh, hind G hGm]
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun y => ?_
  have hy : ‖y.1‖ = 1 := by simp
  have hGy : ∀ r : ℝ, 0 < r → G (r • y.1) = g y.1 := by
    intro r hr
    simp only [hG, hg, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
    refine lintegral_congr fun u => ?_
    rw [div_mul_cancel₀ _ hr.ne']
  have hhm : Measurable fun r : ℝ => h (r • y.1) := hh.comp (measurable_id.smul_const _)
  rw [radial_inner n _ hhm]
  have : ∀ r : Ioi (0:ℝ), (Iic (1:ℝ)).indicator (fun r => G (r • y.1)) r.1
      = (Iic (1:ℝ)).indicator (fun _ => g y.1) r.1 := by
    intro r
    by_cases hr : r.1 ≤ 1
    · rw [indicator_of_mem (show r.1 ∈ Iic (1:ℝ) from hr),
        indicator_of_mem (show r.1 ∈ Iic (1:ℝ) from hr), hGy _ r.2]
    · rw [indicator_of_notMem (show r.1 ∉ Iic (1:ℝ) from hr),
        indicator_of_notMem (show r.1 ∉ Iic (1:ℝ) from hr)]
  have hpm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ n) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const n)
  rw [lintegral_congr this, radial_inner n _ measurable_const, lintegral_mul_const _ hpm,
    lintegral_pow_Ioc, hn1]
  calc _ ≤ ∫⁻ r in Ioc (0:ℝ) 1, 1 * h (r • y.1) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        refine mul_le_mul_left ?_ _
        simpa using ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.1.le hr.2 : r ^ n ≤ 1)
    _ = g y.1 := by simp [hg]
    _ = _ := by
        have h0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard.ne'
        have h1 : (Fintype.card T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [one_div, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]

section
attribute [local instance 10000] Subtype.fintype

theorem supN_eq {κ : Type*} (S : Finset κ) (x : κ → ℝ) :
    supN S x = ‖fun k : {k // k ∈ S} => x k‖ := by
  classical
  rw [← coe_nnnorm, Pi.nnnorm_def, supN]
  congr 1
  rw [Finset.univ_eq_attach, Finset.sup_attach S (fun k => ‖x k‖₊)]

theorem measurable_supN {κ : Type*} (S : Finset κ) : Measurable (supN S : (κ → ℝ) → ℝ) := by
  have : (supN S : (κ → ℝ) → ℝ) = fun x => ‖fun k : {k // k ∈ S} => x k‖ :=
    funext (supN_eq S)
  rw [this]
  exact (Measurable.of_eval fun k => measurable_pi_apply k.1).norm

theorem measurable_dil {κ : Type*} (S : Finset κ) [DecidablePred (· ∈ S)] :
    Measurable fun p : ℝ × (κ → ℝ) => dil S p.1 p.2 := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k ∈ S
  · have : (fun p : ℝ × (κ → ℝ) => dil S p.1 p.2 k) = fun p => p.1 * p.2 k := by
      funext p; simp [dil, hk]
    rw [this]
    exact measurable_fst.mul ((measurable_pi_apply k).comp measurable_snd)
  · have : (fun p : ℝ × (κ → ℝ) => dil S p.1 p.2 k) = fun p => p.2 k := by
      funext p; simp [dil, hk]
    rw [this]
    exact (measurable_pi_apply k).comp measurable_snd

/-- **Polar decomposition of the cube in one block, integral form.** -/
theorem lintegral_cube_le_radial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (hS : S.Nonempty) (f : (κ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in univ.pi fun _ : κ => Icc (-1:ℝ) 1, f x ≤
      S.card * ∫⁻ x in univ.pi fun _ : κ => Icc (-1:ℝ) 1,
        ∫⁻ u in Ioc (0:ℝ) 1, f (dil S (u / supN S x) x) := by
  have : Nonempty {k // k ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) (· ∈ S) with he
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => ℝ) (· ∈ S)
  set C : Set (κ → ℝ) := univ.pi fun _ : κ => Icc (-1:ℝ) 1 with hC
  have hCm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set Cθ : Set ({k // k ∉ S} → ℝ) := univ.pi fun _ => Icc (-1:ℝ) 1 with hCθ
  set K : (κ → ℝ) → ℝ≥0∞ := fun x => ∫⁻ u in Ioc (0:ℝ) 1, f (dil S (u / supN S x) x) with hK
  have hKm : Measurable K := by
    refine Measurable.lintegral_prod_right' (f := fun p : (κ → ℝ) × ℝ =>
      f (dil S (p.2 / supN S p.1) p.1)) ?_
    refine hf.comp (?_ : Measurable fun p : (κ → ℝ) × ℝ => dil S (p.2 / supN S p.1) p.1)
    have hg : Measurable fun p : (κ → ℝ) × ℝ => (p.2 / supN S p.1, p.1) :=
      (measurable_snd.div ((measurable_supN S).comp measurable_fst)).prodMk measurable_fst
    exact (measurable_dil S).comp hg
  have hsymm : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ),
      e.symm (x, θ) k = if h : k ∈ S then x ⟨k, h⟩ else θ ⟨k, h⟩ := by
    intro x θ k; rfl
  have hsS : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ) (h : k ∈ S),
      e.symm (x, θ) k = x ⟨k, h⟩ := by
    intro x θ k h; rw [hsymm]; simp [h]
  have hsN : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ) (h : k ∉ S),
      e.symm (x, θ) k = θ ⟨k, h⟩ := by
    intro x θ k h; rw [hsymm]; simp [h]
  have hsplit : ∀ Ψ : (κ → ℝ) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ x, Ψ x = ∫⁻ θ, ∫⁻ z, Ψ (e.symm (z, θ)) := by
    intro Ψ hΨ
    have h2 : ∫⁻ x, Ψ (e.symm (e x)) = ∫⁻ p, Ψ (e.symm p) :=
      hmp.lintegral_comp_emb e.measurableEmbedding (fun p => Ψ (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h2
    rw [h2, Measure.volume_eq_prod]
    exact lintegral_prod_symm (fun p => Ψ (e.symm p)) (hΨ.comp e.symm.measurable).aemeasurable
  have hmemC : ∀ z θ, e.symm (z, θ) ∈ C ↔ z ∈ Metric.closedBall (0 : {k // k ∈ S} → ℝ) 1 ∧ θ ∈ Cθ := by
    intro z θ
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        have := hx k.1 (mem_univ _)
        rw [hsS _ _ _ k.2] at this
        simpa [abs_le] using this
      · intro k _
        have := hx k.1 (mem_univ _)
        rw [hsN _ _ _ k.2] at this
        exact this
    · rintro ⟨hz, hθ⟩ k _
      by_cases hk : k ∈ S
      · rw [hsS _ _ _ hk]
        have := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hz) ⟨k, hk⟩
        simpa [abs_le] using this
      · rw [hsN _ _ _ hk]
        exact hθ ⟨k, hk⟩ (mem_univ _)
  have hsupN : ∀ z θ, supN S (e.symm (z, θ)) = ‖z‖ := by
    intro z θ
    rw [supN_eq]
    have : (fun k : {k // k ∈ S} => e.symm (z, θ) k) = z := funext fun k => hsS _ _ _ k.2
    rw [this]
    convert rfl
  have hdil : ∀ (c : ℝ) z θ, dil S c (e.symm (z, θ)) = e.symm (c • z, θ) := by
    intro c z θ
    funext k
    by_cases hk : k ∈ S
    · simp [dil, hk, hsymm]
    · simp [dil, hk, hsymm]
  have hslice : ∀ (Ψ : (κ → ℝ) → ℝ≥0∞) (θ : {k // k ∉ S} → ℝ),
      ∫⁻ z, C.indicator Ψ (e.symm (z, θ)) =
        Cθ.indicator (fun θ => ∫⁻ z in Metric.closedBall (0 : {k // k ∈ S} → ℝ) 1,
          Ψ (e.symm (z, θ))) θ := by
    intro Ψ θ
    by_cases hθ : θ ∈ Cθ
    · rw [indicator_of_mem hθ, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ Metric.closedBall (0 : {k // k ∈ S} → ℝ) 1
      · rw [indicator_of_mem hz, indicator_of_mem ((hmemC z θ).2 ⟨hz, hθ⟩)]
      · rw [indicator_of_notMem hz,
          indicator_of_notMem (fun h => hz ((hmemC z θ).1 h).1)]
    · rw [indicator_of_notMem hθ]
      have : ∀ z, C.indicator Ψ (e.symm (z, θ)) = 0 := fun z =>
        indicator_of_notMem (fun h => hθ ((hmemC z θ).1 h).2) _
      simp [this]
  rw [← lintegral_indicator hCm, ← lintegral_indicator hCm,
    hsplit _ (hf.indicator hCm), hsplit _ (hKm.indicator hCm)]
  simp only [hslice]
  have hc1 : Fintype.card {k // k ∈ S} = S.card := by simp
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun θ => ?_
  by_cases hθ : θ ∈ Cθ
  · simp only [indicator_of_mem hθ]
    have hh : Measurable fun z : {k // k ∈ S} → ℝ => f (e.symm (z, θ)) :=
      hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have key := polar_ball _ hh
    rw [hc1] at key
    refine le_trans key (le_of_eq ?_)
    congr 1
    refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z _ => ?_
    simp only [hK, hsupN, hdil]
  · simp [indicator_of_notMem hθ]

end

end ImbrieModel.SMPolar
