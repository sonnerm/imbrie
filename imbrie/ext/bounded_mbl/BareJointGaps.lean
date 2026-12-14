import imbrie.ext.bounded_mbl.ForestRatio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Probability.Independence.Integration

/-! # Joint moments for independent coefficient rows in the original XXZ fields

Reducing each uniform field modulo its period maps it to Haar probability
on a circle. A surjective integer system of linear forms preserves product
Haar probability even when no form has a field private to it. -/

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal
noncomputable section
namespace BoundedMBL.BareJointGaps

private instance : Fact (0<(2:ℝ)) := ⟨by norm_num⟩
abbrev Circle := AddCircle (2:ℝ)

private def wrap : ℝ → Circle := (↑)
private theorem wrap_meas : Measurable wrap := (AddCircle.measurePreserving_mk 2 0).measurable
private def circleLaw := WeakLink.unif.map wrap

private instance : IsProbabilityMeasure circleLaw := inferInstanceAs (IsProbabilityMeasure (WeakLink.unif.map wrap))

private theorem circleLaw_eq : circleLaw=(2:ℝ≥0∞)⁻¹ • volume := by
  unfold circleLaw WeakLink.unif
  rw [Measure.map_smul _ wrap_meas.aemeasurable]
  congr 1
  have mp := (AddCircle.measurePreserving_mk 2 (-1)).map_eq
  norm_num at mp
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact mp

private instance : Measure.IsAddHaarMeasure circleLaw := by
  rw [circleLaw_eq]
  exact Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Matrix of integer coefficients, acting on fields of period two. -/
private def forms (A : Matrix ι τ ℤ) : (τ → Circle) →+ (ι → Circle) where
  toFun x i := ∑ j, A i j • x j
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp [Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem forms_cont (A : Matrix ι τ ℤ) : Continuous (forms A) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : τ → Circle => ∑ j, A i j • x j)
  fun_prop

omit [Fintype ι] in
private theorem wrap_form (A : Matrix ι τ ℤ) (x : τ → ℝ) (i : ι) :
    wrap (∑ j, (A i j:ℝ)*x j)=forms A (fun j => wrap (x j)) i := by
  change (QuotientAddGroup.mk' _ : ℝ →+ Circle) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← zsmul_eq_mul,map_zsmul]
  rfl

/-- Independent uniform wrapped gaps; shifts may include arbitrary fixed
spectator and interaction energies. The rank input is real surjectivity. -/
theorem wrapped_law (A : Matrix ι τ ℤ) (c : ι → ℝ)
    (rank : Function.Surjective (fun x : τ → ℝ => fun i => ∑ j, (A i j:ℝ)*x j)) :
    MeasurePreserving (fun x : τ → ℝ => fun i => wrap (c i+∑ j, (A i j:ℝ)*x j))
      (Measure.pi fun _ => WeakLink.unif) (Measure.pi fun _ => circleLaw) := by
  classical
  have onto : Function.Surjective (forms A) := by
    intro y
    choose z hz using fun i => QuotientAddGroup.mk_surjective (y i)
    obtain ⟨x,hx⟩ := rank z
    refine ⟨fun j => wrap (x j),funext fun i => ?_⟩
    rw [← wrap_form]
    exact (congrArg wrap (congrFun hx i)).trans (hz i)
  let μ := Measure.pi (fun _ : τ => circleLaw)
  let ν := Measure.pi (fun _ : ι => circleLaw)
  have : Measure.IsAddHaarMeasure (μ.map (forms A)) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ _ (forms_cont A) onto
  have mp : MeasurePreserving (forms A) μ ν :=
    ⟨(forms_cont A).measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have coord := measurePreserving_pi (fun _ : τ => WeakLink.unif) (fun _ => circleLaw)
    (fun _ => (⟨wrap_meas,rfl⟩ : MeasurePreserving wrap WeakLink.unif circleLaw))
  have shifted := (measurePreserving_add_left ν (fun i => wrap (c i))).comp (mp.comp coord)
  convert shifted using 1
  funext x i
  exact (AddCircle.coe_add ..).trans (congrArg (wrap (c i)+·) (wrap_form A x i))

private theorem circle_window (r : ℝ) :
    circleLaw {z : Circle | ‖z‖≤r} ≤ ENNReal.ofReal r := by
  rw [circleLaw,Measure.map_apply wrap_meas (measurableSet_le measurable_norm measurable_const)]
  have inbox : ∀ᵐ h ∂WeakLink.unif, h∈Icc (-1:ℝ) 1 :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  refine (measure_mono_ae (t := {h : ℝ | |h|≤r}) ?_).trans (unif_le_of_diameter _ r ?_)
  · filter_upwards [inbox] with h hh
    have eq : ‖wrap h‖=|h| := (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num : (2:ℝ)≠0)).mpr
      (by rw [abs_le]; norm_num at *; exact hh)
    exact fun (hit : ‖wrap h‖≤r) => eq ▸ hit
  · intro x hx y hy
    change |x|≤r at hx
    change |y|≤r at hy
    linarith only [abs_sub x y,hx,hy]

/-- Joint window law including exact poles. The event can be any subset
on which every displayed bare form lies in its window. In particular a
dressed comparison error can be added to each radius on that event. -/
theorem joint_window (A : Matrix ι τ ℤ) (c r : ι → ℝ)
    (rank : Function.Surjective (fun x : τ → ℝ => fun i => ∑ j, (A i j:ℝ)*x j))
    (F : Set (τ → ℝ)) (window : ∀ x∈F, ∀ i, |c i+∑ j, (A i j:ℝ)*x j|≤r i) :
    (Measure.pi fun _ : τ => WeakLink.unif) F ≤ ∏ i, ENNReal.ofReal (r i) := by
  let T := univ.pi (fun i => {z : Circle | ‖z‖≤r i})
  have mt : MeasurableSet T := MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_le measurable_norm measurable_const)
  have mp := wrapped_law A c rank
  refine (measure_mono (t := (fun x : τ → ℝ => fun i => wrap (c i+∑ j, (A i j:ℝ)*x j)) ⁻¹' T) ?_).trans ?_
  · intro x hx i _
    exact (QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples (2:ℝ))).trans (window x hx i)
  · rw [← Measure.map_apply mp.measurable mt,mp.map_eq,show T=univ.pi _ from rfl,Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => circle_window (r i)

private def kernel (σ : ℝ) (x : Circle) : ℝ≥0∞ :=
  if x=0 then ⊤ else ENNReal.ofReal (((2*‖x‖)⁻¹)^σ)

private theorem kernel_meas (σ : ℝ) : Measurable (kernel σ) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private theorem kernel_bound {σ : ℝ} (hs : 0<σ) (small : σ<1) :
    (∫⁻ x, kernel σ x ∂circleLaw) ≤ ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ)) := by
  rw [circleLaw,lintegral_map (kernel_meas _) wrap_meas]
  refine le_trans (lintegral_congr_ae ?_).le (fresh_gap_moment 0 hs small)
  have in_box : ∀ᵐ h ∂WeakLink.unif, h∈Icc (-1:ℝ) 1 := by
    apply Measure.ae_smul_measure
    exact ae_restrict_mem measurableSet_Icc
  have hn : ∀ᵐ h ∂WeakLink.unif, h≠0 := by
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards [in_box,hn] with h hbox hne
  have eq : ‖wrap h‖=|h| := (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num : (2:ℝ)≠0)).mpr
    (by rw [abs_le]; norm_num at *; exact hbox)
  have nz : wrap h≠0 := by intro z; rw [z,norm_zero] at eq; exact hne (abs_eq_zero.mp eq.symm)
  simp [kernel,nz,eq]

/-- No pivot order, determinant penalty, or dependence on the number of
fields. Every tested denominator is twice its displayed affine form. -/
theorem joint_moment (A : Matrix ι τ ℤ) (c : ι → ℝ)
    (rank : Function.Surjective (fun x : τ → ℝ => fun i => ∑ j, (A i j:ℝ)*x j))
    {σ : ℝ} (hs : 0<σ) (small : σ<1) :
    (∫⁻ x : τ → ℝ, ∏ i, ENNReal.ofReal (((2*|c i+∑ j, (A i j:ℝ)*x j|)⁻¹)^σ)
      ∂Measure.pi (fun _ => WeakLink.unif)) ≤
      ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ))^Fintype.card ι := by
  let X (x : ι → Circle) := ∏ i, kernel σ (x i)
  have mx : Measurable X := Finset.measurable_prod _ fun i _ => (kernel_meas _).comp (measurable_pi_apply i)
  let g (x : τ → ℝ) (i : ι) := c i+∑ j, (A i j:ℝ)*x j
  have mp := wrapped_law A c rank
  refine (lintegral_mono (g := fun x => X (fun i => wrap (g x i))) fun x => ?_).trans ?_
  · apply Finset.prod_le_prod fun i _ => ?_
    by_cases z : wrap (g x i)=0
    · simp [kernel,z]
    have hn := norm_pos_iff.mpr z
    have le : ‖wrap (g x i)‖ ≤ |g x i| := QuotientAddGroup.norm_mk_le_norm
    change ENNReal.ofReal _ ≤ kernel σ (wrap (g x i))
    simp only [kernel,z,ite_false]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (by positivity) _ hs.le
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left le (by norm_num))
  · refine (mp.lintegral_comp mx).le.trans ?_
    dsimp only [X]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi (μ:=fun _ : ι => circleLaw) (X:=fun _ => kernel σ) (fun _ => (kernel_meas σ).aemeasurable))
      (fun i => (kernel_meas _).comp (measurable_pi_apply i))]
    rw [← Finset.card_univ,← Finset.prod_const]
    apply Finset.prod_le_prod fun i _ => ?_
    exact ((measurePreserving_eval (fun _ : ι => circleLaw) i).lintegral_comp (kernel_meas σ)).le.trans
      (kernel_bound hs small)

end BoundedMBL.BareJointGaps
