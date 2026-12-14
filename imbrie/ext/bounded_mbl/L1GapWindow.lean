import imbrie.ext.bounded_mbl.Model
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Joint windows from an inverse secant in the sum norm

All volume comparisons take place in the same normed space. The scalar
relating Hausdorff and coordinate Lebesgue measures cancels, avoiding a
dimension-dependent comparison between the sum and maximum norms. -/

open MeasureTheory Set Module Matrix
open scoped ENNReal NNReal
noncomputable section
namespace BoundedMBL

private theorem haar_inverse_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (G : E → E) (T W : Set E) {K : ℝ≥0}
    (inv : ∀ a∈T, ∀ b∈T, dist a b ≤ K*dist (G a) (G b)) (into : G '' T ⊆ W) :
    μ T ≤ (K:ℝ≥0∞)^(finrank ℝ E)*μ W := by
  classical
  have hinj : InjOn G T := by
    intro a ha b hb eq
    exact dist_le_zero.mp (by simpa [eq] using inv a ha b hb)
  let h := Function.invFunOn G T
  have left : ∀ x∈T, h (G x)=x := hinj.leftInvOn_invFunOn
  have lip : LipschitzOnWith K h (G '' T) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa only [left a ha,left b hb] using inv a ha b hb
  let H : Measure E := Measure.hausdorffMeasure (finrank ℝ E)
  have bound : H T ≤ (K:ℝ≥0∞)^(finrank ℝ E)*H W := by
    have image := lip.hausdorffMeasure_image_le (d:=(finrank ℝ E : ℝ)) (by positivity)
    rw [ENNReal.rpow_natCast] at image
    refine (measure_mono (t:=h '' (G '' T)) ?_).trans (image.trans (mul_le_mul_right (measure_mono into) _))
    intro a ha
    exact ⟨G a,⟨a,ha,rfl⟩,left a ha⟩
  have eq := Measure.isAddLeftInvariant_eq_smul μ H
  rw [eq,Measure.smul_apply,Measure.smul_apply]
  simp only [ENNReal.smul_def,smul_eq_mul]
  exact (mul_le_mul_right bound _).trans_eq (by ac_rfl)

variable {ι : Type*} [Fintype ι]

/-- Density of the independent bounded fields on their coordinate cube. -/
theorem uniform_pi_eq :
    (Measure.pi fun _ : ι => WeakLink.unif) =
      ((2:ℝ≥0∞)⁻¹)^Fintype.card ι •
        (volume : Measure (ι → ℝ)).restrict (univ.pi (fun _ => Icc (-1:ℝ) 1)) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,volume_pi,Measure.restrict_pi_pi,Measure.pi_pi]
  simp only [WeakLink.unif,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]

/-- On any set where the original pivot fields can be recovered with
sum-norm Lipschitz constant K, the probability of a joint rectangle is
bounded by the product of the half widths times K for every row. -/
theorem l1_cube_window (G : (ι → ℝ) → ι → ℝ) (F : Set (ι → ℝ)) (center r : ι → ℝ)
    {K : ℝ≥0} (inv : ∀ x∈F, ∀ y∈F, (∑ i, |x i-y i|) ≤ K*(∑ i, |G x i-G y i|))
    (windows : ∀ x∈F, ∀ i, |G x i-center i|≤r i) :
    (Measure.pi fun _ : ι => WeakLink.unif) F ≤ (K:ℝ≥0∞)^Fintype.card ι * ∏ i, ENNReal.ofReal (r i) := by
  classical
  let E := PiLp 1 (fun _ : ι => ℝ)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let e : E ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι => ℝ)
  let μ := (volume : Measure (ι → ℝ)).map e.symm
  have pull (S : Set (ι → ℝ)) : μ (e ⁻¹' S)=volume S := by
    have emb : MeasurableEmbedding (e.symm : (ι → ℝ) → E) := e.symm.toHomeomorph.measurableEmbedding
    rw [show μ=(volume : Measure (ι → ℝ)).map e.symm from rfl,emb.map_apply]
    simp
  let W := univ.pi (fun i => Icc (center i-r i) (center i+r i))
  let f (v : E) := e.symm (G (e v))
  have bound := haar_inverse_window μ f (e ⁻¹' F) (e ⁻¹' W) (K:=K) (by
    intro a ha b hb
    change dist (a : PiLp 1 _) b ≤ K*dist (f a : PiLp 1 _) (f b)
    rw [PiLp.dist_eq_of_L1,PiLp.dist_eq_of_L1]
    simp only [Real.dist_eq]
    change (∑ i, |e a i-e b i|) ≤ K*(∑ i, |e (f a) i-e (f b) i|)
    simpa only [f,e.apply_symm_apply] using inv (e a) ha (e b) hb) (by
    rintro _ ⟨a,ha,rfl⟩
    change e (e.symm _)∈W
    rw [e.apply_symm_apply]
    intro i _
    exact ⟨by linarith [(abs_le.mp (windows _ ha i)).1],
      by linarith [(abs_le.mp (windows _ ha i)).2]⟩)
  have dim : finrank ℝ E = Fintype.card ι := e.toLinearEquiv.finrank_eq.trans (by simp)
  rw [pull,pull,dim] at bound
  have size : volume W=(2:ℝ≥0∞)^Fintype.card ι*(∏ i, ENNReal.ofReal (r i)) := by
    rw [show W=univ.pi _ from rfl,volume_pi,Measure.pi_pi]
    simp only [Real.volume_Icc,show ∀ i,center i+r i-(center i-r i)=2*r i by intro i; ring,
      ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ]
  rw [uniform_pi_eq,Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right ((Measure.restrict_le_self F).trans bound) _).trans_eq ?_
  rw [size]
  calc
    _ = (((2:ℝ≥0∞)⁻¹)^Fintype.card ι*2^Fintype.card ι)*
        ((K:ℝ≥0∞)^Fintype.card ι*∏ i, ENNReal.ofReal (r i)) := by ac_rfl
    _ = _ := by rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

end BoundedMBL
