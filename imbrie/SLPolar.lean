import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ImbrieModel.SLPolar

/-- Polar slice bound in a sup-norm space. -/
theorem polar_aux {T : Type*} [Fintype T] [Nonempty T] {F : Set (T → ℝ)}
    (hF : MeasurableSet F) (W : ℝ≥0∞)
    (h : ∀ y : T → ℝ, ‖y‖ = 1 → volume {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ u • y ∈ F} ≤ W) :
    volume (F ∩ Metric.closedBall (0 : T → ℝ) 1) ≤ Fintype.card T * 2 ^ Fintype.card T * W := by
  classical
  have hmp := (volume : Measure (T → ℝ)).measurePreserving_homeomorphUnitSphereProd
  set e := homeomorphUnitSphereProd (T → ℝ) with he
  set A : Set (({0}ᶜ : Set (T → ℝ))) := Subtype.val ⁻¹' (F ∩ Metric.closedBall 0 1) with hA
  have hAm : MeasurableSet A :=
    measurable_subtype_coe (hF.inter Metric.isClosed_closedBall.measurableSet)
  have h1 : volume (F ∩ Metric.closedBall (0 : T → ℝ) 1)
      = (volume : Measure (T → ℝ)).comap Subtype.val A := by
    rw [comap_subtype_coe_apply (measurableSet_singleton _).compl, hA,
      Subtype.image_preimage_coe]
    rw [← measure_sdiff_null (s := F ∩ Metric.closedBall (0 : T → ℝ) 1) (measure_singleton 0)]
    congr 1
    ext x; simp [and_comm]
  set B : Set (Metric.sphere (0 : T → ℝ) 1 × Ioi (0:ℝ)) := e.symm ⁻¹' A with hB
  have hBm : MeasurableSet B := e.symm.measurable hAm
  have h2 : (volume : Measure (T → ℝ)).comap Subtype.val A
      = ((volume : Measure (T → ℝ)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (T → ℝ) - 1))) B := by
    rw [← hmp.measure_preimage hBm.nullMeasurableSet]
    congr 1
    ext x; simp [hB]
  rw [h1, h2, Measure.prod_apply hBm]
  have hfin : Module.finrank ℝ (T → ℝ) = Fintype.card T := by simp
  have key : ∀ y : Metric.sphere (0 : T → ℝ) 1,
      Measure.volumeIoiPow (Module.finrank ℝ (T → ℝ) - 1) (Prod.mk y ⁻¹' B) ≤ W := by
    intro y
    have hs : MeasurableSet (Prod.mk y ⁻¹' B) := measurable_prodMk_left hBm
    have hmem : ∀ r : Ioi (0:ℝ), r ∈ Prod.mk y ⁻¹' B ↔
        (r.1 • y.1 ∈ F ∧ ‖r.1 • y.1‖ ≤ 1) := by
      intro r
      simp [hB, hA, e]
    rw [Measure.volumeIoiPow, withDensity_apply _ hs]
    calc _ ≤ ∫⁻ r in Prod.mk y ⁻¹' B, 1 ∂(volume : Measure ℝ).comap Subtype.val :=
          setLIntegral_mono' hs (fun r hr => by
            have hy : ‖y.1‖ = 1 := by simp
            have := ((hmem r).1 hr).2
            rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos r.2] at this
            have h0 : r.1 ^ (Module.finrank ℝ (T → ℝ) - 1) ≤ 1 :=
              pow_le_one₀ r.2.le this
            simpa using ENNReal.ofReal_le_ofReal h0)
      _ = (volume : Measure ℝ).comap Subtype.val (Prod.mk y ⁻¹' B) := by simp
      _ ≤ W := by
          rw [comap_subtype_coe_apply measurableSet_Ioi]
          refine le_trans (measure_mono ?_) (h y.1 (by simp))
          rintro _ ⟨r, hr, rfl⟩
          have := (hmem r).1 hr
          have hy : ‖y.1‖ = 1 := by simp
          refine ⟨⟨r.2, ?_⟩, this.1⟩
          have := this.2
          rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos r.2] at this
          exact this
  calc _ ≤ ∫⁻ _, W ∂(volume : Measure (T → ℝ)).toSphere := lintegral_mono key
    _ = _ := by
      rw [lintegral_const, Measure.toSphere_apply_univ, hfin, Real.volume_pi_ball _ one_pos]
      rw [mul_one, ENNReal.ofReal_pow (by norm_num)]
      simp only [ENNReal.ofReal_ofNat]
      ring

/-- Dilate the coordinates in `S` by `u`; the other coordinates are spectators. -/
def dil {κ : Type*} (S : Finset κ) [DecidablePred (· ∈ S)] (u : ℝ) (y : κ → ℝ) : κ → ℝ :=
  fun k => if k ∈ S then u * y k else y k

/-- `y` restricted to `S` has sup norm exactly one. -/
def UnitOn {κ : Type*} (S : Finset κ) (y : κ → ℝ) : Prop :=
  (∀ k ∈ S, |y k| ≤ 1) ∧ ∃ k ∈ S, |y k| = 1

section
attribute [local instance 10000] Subtype.fintype

/-- REQUIRED. Polar slice bound, one block with spectators. -/
theorem volume_le_of_radial_slices {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (hS : S.Nonempty) {E : Set (κ → ℝ)} (hE : MeasurableSet E) (W : ℝ≥0∞)
    (slice : ∀ y : κ → ℝ, UnitOn S y → (∀ k, |y k| ≤ 1) →
      volume {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ dil S u y ∈ E} ≤ W) :
    volume (E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1) ≤ S.card * 2 ^ Fintype.card κ * W := by
  classical
  have : Nonempty {k // k ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) (· ∈ S) with he
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : κ => ℝ) (· ∈ S)
  set X := E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1 with hX
  have hXm : MeasurableSet X :=
    hE.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  set B := e.symm ⁻¹' X with hB
  have hBm : MeasurableSet B := e.symm.measurable hXm
  have h1 : volume X = volume B := by
    refine Eq.trans ?_ (hmp.measure_preimage_equiv B)
    congr 1
    ext x; simp [hB, he]
  set Cθ : Set ({k // k ∉ S} → ℝ) := univ.pi fun _ => Icc (-1:ℝ) 1 with hCθ
  have hCm : MeasurableSet Cθ := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsymm : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ),
      e.symm (x, θ) k = if h : k ∈ S then x ⟨k, h⟩ else θ ⟨k, h⟩ := by
    intro x θ k; rfl
  have hsS : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ) (h : k ∈ S),
      e.symm (x, θ) k = x ⟨k, h⟩ := by
    intro x θ k h; rw [hsymm]; simp [h]
  have hsN : ∀ (x : {k // k ∈ S} → ℝ) (θ : {k // k ∉ S} → ℝ) (k : κ) (h : k ∉ S),
      e.symm (x, θ) k = θ ⟨k, h⟩ := by
    intro x θ k h; rw [hsymm]; simp [h]
  have hpt : ∀ θ : {k // k ∉ S} → ℝ,
      volume ((fun x => (x, θ)) ⁻¹' B) ≤
        Cθ.indicator (fun _ => (Fintype.card {k // k ∈ S} * 2 ^ Fintype.card {k // k ∈ S} * W
          : ℝ≥0∞)) θ := by
    intro θ
    by_cases hθ : θ ∈ Cθ
    · rw [indicator_of_mem hθ]
      set F : Set ({k // k ∈ S} → ℝ) := (fun x => e.symm (x, θ)) ⁻¹' E with hF
      have hFm : MeasurableSet F :=
        (e.symm.measurable.comp (measurable_id.prodMk measurable_const)) hE
      refine le_trans (measure_mono (t := F ∩ Metric.closedBall 0 1) ?_) (polar_aux hFm W ?_)
      · intro x hx
        have hx' : e.symm (x, θ) ∈ X := hx
        refine ⟨hx'.1, ?_⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        have := hx'.2 k.1 (mem_univ _)
        rw [hsS _ _ _ k.2] at this
        simpa [abs_le] using this
      · intro y hy
        have hy1 : ∀ k : {k // k ∈ S}, |y k| ≤ 1 := fun k => by
          have := norm_le_pi_norm y k
          rw [hy] at this
          simpa using this
        obtain ⟨i, hi⟩ := Finite.exists_max (fun k => ‖y k‖)
        have hyi : ‖y i‖ = 1 := by
          refine le_antisymm (by simpa using hy1 i) ?_
          rw [← hy]
          exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
        set z := e.symm (y, θ) with hz
        have hzS : ∀ k (hk : k ∈ S), z k = y ⟨k, hk⟩ := fun k hk => by
          rw [hz, hsS _ _ _ hk]
        refine le_trans (measure_mono ?_) (slice z ⟨fun k hk => ?_, ⟨i.1, i.2, ?_⟩⟩ (fun k => ?_))
        · intro u hu
          refine ⟨hu.1, ?_⟩
          have : dil S u z = e.symm (u • y, θ) := by
            funext k
            by_cases hk : k ∈ S
            · simp [dil, hk, hsymm, hzS k hk]
            · simp [dil, hk, hsymm, hz]
          rw [this]
          exact hu.2
        · rw [hzS k hk]; exact hy1 _
        · rw [hzS _ i.2]; simpa using hyi
        · by_cases hk : k ∈ S
          · rw [hzS k hk]; exact hy1 _
          · have := hθ ⟨k, hk⟩ (mem_univ _)
            rw [hz, hsN _ _ _ hk]
            simpa [abs_le] using this
    · rw [indicator_of_notMem hθ]
      have : (fun x => (x, θ)) ⁻¹' B = ∅ := by
        ext x
        simp only [mem_preimage, hB, hX, mem_empty_iff_false, iff_false]
        intro hx
        apply hθ
        intro k _
        have := hx.2 k.1 (mem_univ _)
        rw [hsN _ _ _ k.2] at this
        exact this
      rw [this]; simp
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hBm]
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_indicator_const hCm]
  have hvol : volume Cθ = 2 ^ Fintype.card {k // k ∉ S} := by
    rw [hCθ, volume_pi_pi]
    simp [Real.volume_Icc]
    norm_num
  rw [hvol]
  have hc1 : Fintype.card {k // k ∈ S} = S.card := by simp
  have hc2 : Fintype.card {k // k ∈ S} + Fintype.card {k // k ∉ S} = Fintype.card κ := by
    have := Fintype.card_subtype_compl (fun k : κ => k ∈ S)
    have h3 := Fintype.card_subtype_le (fun k : κ => k ∈ S)
    omega
  rw [← hc2, hc1, pow_add]
  exact le_of_eq (by ring)

end

end ImbrieModel.SLPolar
