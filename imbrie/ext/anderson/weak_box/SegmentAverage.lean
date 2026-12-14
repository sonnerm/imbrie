import imbrie.ext.anderson.weak_box.SiteBlocks
import imbrie.ext.anderson.weak_box.FiniteRatioPairing

/-! Integrate the two exterior segments of the finite sample. -/
open MeasureTheory Set Function
open scoped ENNReal
namespace AndersonTransfer

theorem ratioPath_param {α : Type*} [MeasurableSpace α]
    (E u : α → ℝ) (g : α → ℝ → ℝ≥0∞) (n : ℕ) (v : α → Fin n → ℝ)
    (he : Measurable E) (hu : Measurable u) (hg : Measurable (uncurry g)) (hv : Measurable v) :
    Measurable (fun a => ratioPath (E a) (g a) n (v a) (u a)) := by
  induction n generalizing u with
  | zero => exact hg.comp (measurable_id.prodMk hu)
  | succ n ih =>
    have hnext : Measurable (fun a => (E a - u a - v a 0)⁻¹) :=
      ((he.sub hu).sub ((measurable_pi_apply 0).comp hv)).inv
    have htail : Measurable (fun a => Fin.tail (v a)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply i.succ).comp hv
    exact (ENNReal.measurable_ofReal.comp (measurable_abs.comp hnext)).mul
      (ih _ _ hnext htail)

theorem ratioPath_integral_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ℝ) (g : α → ℝ → ℝ≥0∞) (hg : Measurable (uncurry g)) (n : ℕ) (v : Fin n → ℝ) (u : ℝ) :
    ratioPath E (fun s => ∫⁻ a, g a s ∂μ) n v u = ∫⁻ a, ratioPath E (g a) n v u ∂μ := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    let s := (E-u-v 0)⁻¹
    change ENNReal.ofReal |s| * ratioPath E _ n (Fin.tail v) s =
      ∫⁻ a, ENNReal.ofReal |s| * ratioPath E (g a) n (Fin.tail v) s ∂μ
    rw [ih, lintegral_const_mul]
    exact ratioPath_param _ _ _ _ _ measurable_const measurable_const hg measurable_const

/-- The law of the left exterior ratio determines the averaged terminal test. -/
theorem left_ratio_average {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) (l : α → ℝ) (hl : Measurable l)
    (n : ℕ) (v : Fin n → ℝ) (u : ℝ) :
    (∫⁻ a, ratioPath E (fun s => ρ (E-l a-s)) n v u ∂μ) =
      ratioPath E (exteriorDensity E ρ (μ.map l)) n v u := by
  have hg : Measurable (uncurry (fun a s => ρ (E-l a-s))) := by unfold uncurry; fun_prop
  rw [← ratioPath_integral_test μ E _ hg]
  congr 1
  funext s
  exact (lintegral_map (by fun_prop : Measurable (fun u : ℝ => ρ (E-u-s))) hl).symm

/-- Integrate all the coordinates in the chain. The anchor coordinate does
not occur in H. The left segment is integrated last. -/
theorem site_block_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] {L : ℕ}
    (x y : Fin L) (hxy : x ≤ y)
    (H : Sites.Vec x.val → Sites.Vec y.rev.val → Sites.Vec (y.val-x.val) → ℝ≥0∞)
    (hm : Measurable (fun p : Sites.Vec x.val × (Sites.Vec y.rev.val × Sites.Vec (y.val-x.val)) =>
      H p.1 p.2.1 p.2.2)) :
    (∫⁻ w, H (Sites.split x y w).2.1 (Sites.split x y w).2.2.1 (Sites.split x y w).2.2.2
      ∂Sites.law ν L) =
      ∫⁻ r, ∫⁻ v, ∫⁻ l, H l r v ∂Sites.law ν x.val ∂Sites.law ν (y.val-x.val)
        ∂Sites.law ν y.rev.val := by
  let M := ((Sites.law ν x.val).prod ((Sites.law ν y.rev.val).prod (Sites.law ν (y.val-x.val))))
  let hprob (n : ℕ) : IsProbabilityMeasure (Sites.law ν n) :=
    Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => ν)
  let : IsProbabilityMeasure ((Sites.law ν y.rev.val).prod (Sites.law ν (y.val-x.val))) :=
    Measure.prod.instIsProbabilityMeasure _ _
  let : IsProbabilityMeasure M := Measure.prod.instIsProbabilityMeasure _ _
  let : IsFiniteMeasure M := ⟨by rw [measure_univ]; norm_num⟩
  let : SigmaFinite M := IsFiniteMeasure.toSigmaFinite M
  let : SFinite M := inferInstance
  let K := fun p : Sites.Vec x.val × (Sites.Vec y.rev.val × Sites.Vec (y.val-x.val)) =>
    H p.1 p.2.1 p.2.2
  let A := fun p : ℝ × (Sites.Vec x.val × (Sites.Vec y.rev.val × Sites.Vec (y.val-x.val))) => K p.2
  have hK : Measurable K := hm
  have hA : Measurable A := hm.comp measurable_snd
  have hp := Sites.split_preserves ν x y hxy
  calc
    _ = ∫⁻ p, A p ∂ν.prod M := (hp.lintegral_comp hA)
    _ = ∫⁻ p, K p ∂M := by rw [lintegral_prod (μ := ν) (ν := M) _ hA.aemeasurable]; simp [A]
    _ = ∫⁻ l, ∫⁻ rv, H l rv.1 rv.2 ∂(Sites.law ν y.rev.val).prod (Sites.law ν (y.val-x.val))
        ∂Sites.law ν x.val := lintegral_prod _ hK.aemeasurable
    _ = ∫⁻ rv, ∫⁻ l, H l rv.1 rv.2 ∂Sites.law ν x.val
        ∂(Sites.law ν y.rev.val).prod (Sites.law ν (y.val-x.val)) :=
      lintegral_lintegral_swap hK.aemeasurable
    _ = _ := lintegral_prod _ (hK.lintegral_prod_left').aemeasurable

/-- The finite sample with independent coordinates agrees with the gap
expression for the two actual push-forward exterior laws. -/
theorem independent_segment_average (ν : Measure ℝ) [IsProbabilityMeasure ν] {L : ℕ}
    (x y : Fin L) (hxy : x ≤ y) (E : ℝ) {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (left : Sites.Vec x.val → ℝ) (right : Sites.Vec y.rev.val → ℝ)
    (hl : Measurable left) (hr : Measurable right) :
    (∫⁻ w, ratioPath E (fun s => ρ (E-left (Sites.split x y w).2.1-s)) (y.val-x.val)
      (Sites.split x y w).2.2.2 (right (Sites.split x y w).2.2.1) ∂Sites.law ν L) =
      ∫⁻ u, ∫⁻ v, ratioPath E (exteriorDensity E ρ ((Sites.law ν x.val).map left))
        (y.val-x.val) v u ∂Sites.law ν (y.val-x.val) ∂(Sites.law ν y.rev.val).map right := by
  let H := fun (l : Sites.Vec x.val) (r : Sites.Vec y.rev.val) (v : Sites.Vec (y.val-x.val)) =>
    ratioPath E (fun s => ρ (E-left l-s)) (y.val-x.val) v (right r)
  have hm : Measurable (fun p : Sites.Vec x.val × (Sites.Vec y.rev.val × Sites.Vec (y.val-x.val)) => H p.1 p.2.1 p.2.2) := by
    dsimp only [H]
    apply ratioPath_param _ _ _ _ _ measurable_const (hr.comp (measurable_fst.comp measurable_snd))
    · unfold Function.uncurry
      fun_prop
    · exact measurable_snd.comp measurable_snd
  rw [site_block_integral ν x y hxy H hm]
  unfold H
  simp_rw [left_ratio_average _ E hρ left hl]
  apply Eq.symm
  apply lintegral_map _ hr
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  apply ratioPath_param _ _ _ _ _ measurable_const measurable_fst _ measurable_snd
  exact (exteriorDensity_measurable _ hρ _).comp measurable_snd

end AndersonTransfer
