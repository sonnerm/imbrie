import imbrie.ext.bounded_mbl.SpectralWeights
import imbrie.ext.bounded_mbl.CutTreeWindows

/-! # Windowed Schur returns paid against lower-face histories -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

def inverseFailure {ι : Type*} [Fintype ι] (p w : ι → Disorder → ℝ) (K : ℕ) (t : ℝ) :=
  {ω | (∃ j, |p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j, w j ω / |p j ω|}

lemma measurable_inverseFailure {ι : Type*} [Fintype ι] (p w : ι → Disorder → ℝ)
    (mp : ∀ j, Measurable (p j)) (mw : ∀ j, Measurable (w j)) (K : ℕ) (t : ℝ) :
    MeasurableSet (inverseFailure p w K t) := by
  rw [show inverseFailure p w K t = (⋃ j, {ω | |p j ω| ≤ ((2:ℝ)^K)⁻¹}) ∪
      {ω | t ≤ ∑ j,w j ω / |p j ω|} by ext; simp [inverseFailure]]
  exact (MeasurableSet.iUnion fun j => measurableSet_le (mp j).abs measurable_const).union
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => (mw j).div (mp j).abs))

/-- Evaluate a full return majorant on each shift line using one resampled
uniform field. Its cost uses the pole count only at the last dyadic scale. -/
theorem inverse_slice {ι : Type*} [Fintype ι] (S : Finset ℕ) (p w : ι → Disorder → ℝ)
    {a : ℝ} (sgn : |a|=1) (mp : ∀ j, Measurable (p j)) (mw : ∀ j, Measurable (w j))
    (shift : ∀ j ω h, p j (shiftFields S h ω)=p j ω+a*h)
    (fixed : ∀ j ω h,w j (shiftFields S h ω)=w j ω)
    (pos : ∀ j ω, 0 ≤ w j ω) {b : ℝ} (bd : ∀ ω, ∑ j,w j ω ≤ b) (K : ℕ) {t : ℝ} (ht : 0<t) :
    ShiftSlice S (inverseFailure p w K t)
      (ENNReal.ofReal (Fintype.card ι*((2:ℝ)^K)⁻¹+b*(1+3*K)/t)) := by
  intro ω
  let line (y : ℝ) := shiftFields S (y+1) ω
  have mline : Measurable line := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simp only [line,shiftFields,ite_eq_left hj]; fun_prop
    · simpa only [line,shiftFields,ite_eq_right hj] using (measurable_const : Measurable (fun _ : ℝ => ω j))
  let X (ν : Disorder) := line (ν 0)
  have mx : Measurable X := mline.comp (measurable_pi_apply 0)
  have sx (j : ι) (ν : Disorder) (h : ℝ) :
      p j (X (shiftFields {0} h ν))=p j (X ν)+a*h := by
    simp [X,line,shift,shiftFields]; ring
  have den := law_moving_inverse {0} (fun j ν => p j (X ν)) (fun j ν => w j (X ν)) sgn
    (fun j => (mp j).comp mx) sx (fun j => (mw j).comp mx)
    (fun j ν h => by simp only [X,line,fixed]) (fun j ν => pos j (X ν)) (fun ν => bd (X ν)) K ht
  have evalLaw : law.map (fun ν : Disorder => ν 0) = WeakLink.unif := Measure.infinitePi_map_eval _ _
  change WeakLink.unif (line ⁻¹' inverseFailure p w K t) ≤ _
  rw [← evalLaw,Measure.map_apply (show Measurable (fun ν : Disorder => ν 0) from measurable_pi_apply 0) (mline (measurable_inverseFailure p w mp mw K t))]
  have lift := ENNReal.ofReal_le_ofReal den
  rw [ofReal_measureReal] at lift
  change law {ν | (∃ j, |p j (X ν)| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j (X ν)/|p j (X ν)|} ≤ _
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul,mul_one] using lift

/-- Uniform control of a physical Schur entry on an energy interval, on
one invariant history. The child size occurs only in the face sum. -/
theorem law_return_on_faces {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : Disorder → ℝ) (mz : Measurable z) (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω)
    (B : Disorder → Matrix m T ℂ) (mb : Measurable B) (x y : m) (fixed : ∀ ω h,B (shiftFields (regionFields o S) h ω)=B ω)
    {b : ℝ} (bd : ∀ ω r,r=x ∨ r=y → ∑ j,‖B ω r j‖^2 ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t)
    (A : Set Disorder) (ma : MeasurableSet A) (inv : ∀ ω h, shiftFields (regionFields o S) h ω ∈ A ↔ ω ∈ A) :
    let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S i s T (z ω+d) ω) (B ω) x y t'
    law (A ∩ {ω | ¬ (pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^K)⁻¹ → pass ω d (2*t))}) ≤
      ENNReal.ofReal (T.card*((2:ℝ)^K)⁻¹ + (b/2)*(1+3*K)/t) *
        ∑ j ∈ regionFields o S, law {ω | Function.update ω j (-1) ∈ A} := by
  intro pass
  let p (j : T) (ω : Disorder) := channelPole J Δ o S i s T a (z ω) j ω
  have mp := measurable_channelPole_offset J Δ o S i s T a z mz
  obtain ⟨w,mw,wf,wp,mass,sub⟩ := channel_return_majorant J Δ o S i hi s T sgn side z mz zf B mb x y fixed bd K ht
  apply (measure_mono (Set.inter_subset_inter_right A sub)).trans
  apply law_slice_on_faces (regionFields o S) ⟨_,(mem_regionFields o S i).mpr hi⟩ A ma inv
    (inverseFailure p w K t) (measurable_inverseFailure p w mp mw K t)
  simpa only [Fintype.card_coe] using inverse_slice _ p w sgn mp mw (fun j ω h => by dsimp only [p]; rw [zf,channelPole_shift J Δ o S i hi])
    wf wp mass K ht

/-- A test on the entire first-order mixing sum in a source row. Each
gap is normalized by its own signed slope before cutting off the poles. -/
theorem CutHistory.Window.mixing {ι : Type*} [Fintype ι] {A B : CutHistory} (dis : Disjoint A.sites B.sites)
    (W : ι → CutHistory.Window A B) (v : ι → Disorder → ℝ) (mv : ∀ j, Measurable (v j))
    (vl : ∀ j ω h, v j (shiftFields A.sites h ω)=v j ω)
    (vr : ∀ j ω h, v j (shiftFields B.sites h ω)=v j ω)
    (loc : ∀ j ω ν, (∀ i ∈ A.sites ∪ B.sites, ω i=ν i) → v j ω=v j ν)
    (pos : ∀ j ω, 0 ≤ v j ω) {b : ℝ} (mass : ∀ ω, ∑ j,v j ω / |(W j).slope| ≤ b)
    (K : ℕ) (t : ℝ) (ht : 0<t) :
    ∃ R : CutHistory.SliceWindow A B,
      R.cost = ENNReal.ofReal (Fintype.card ι*((2:ℝ)^K)⁻¹+b*(1+3*K)/t) ∧
      ∀ ω, ω ∉ R.event → (∀ j, (W j).gap ω ≠ 0) ∧ ∑ j,v j ω / |(W j).gap ω| < t := by
  let p (j : ι) (ω : Disorder) := (W j).gap ω / (W j).slope
  let w (j : ι) (ω : Disorder) := v j ω / |(W j).slope|
  have mp j : Measurable (p j) := (W j).measurable.div_const _
  have mw j : Measurable (w j) := (mv j).div_const _
  have nn j ω : 0 ≤ w j ω := div_nonneg (pos j ω) (abs_nonneg _)
  have left j ω h : p j (shiftFields A.sites h ω)=p j ω+1*h := by
    dsimp [p]; rw [(W j).left]; field_simp [(W j).nonzero]
  have right j ω h : p j (shiftFields B.sites h ω)=p j ω+(-1)*h := by
    dsimp [p]; rw [(W j).right]; field_simp [(W j).nonzero]
  have congrE {ω ν : Disorder} (pp : ∀ j,p j ω=p j ν) (ww : ∀ j,w j ω=w j ν) :
      ω ∈ inverseFailure p w K t ↔ ν ∈ inverseFailure p w K t := by
    simp only [inverseFailure,Set.mem_ofPred_eq,pp,ww]
  let test : CutHistory.SliceWindow A B := {
    disjoint := dis
    event := inverseFailure p w K t
    measurable := measurable_inverseFailure p w mp mw K t
    local_on := fun ω ν eq => congrE (fun j => by simp only [p,(W j).local_on ω ν eq])
      (fun j => by simp only [w,loc j ω ν eq])
    invariant := fun ω h => congrE
      (fun j => by rw [CutHistory.shift_union A B dis,right,left]; ring)
      (fun j => by simp only [CutHistory.shift_union A B dis,w,vr,vl])
    cost := ENNReal.ofReal (Fintype.card ι*((2:ℝ)^K)⁻¹+b*(1+3*K)/t)
    left := inverse_slice A.sites p w (by norm_num : |(1:ℝ)|=1) mp mw left
      (fun j ω h => by simp only [w,vl]) nn mass K ht
    right := inverse_slice B.sites p w (by norm_num : |(-1:ℝ)|=1) mp mw right
      (fun j ω h => by simp only [w,vr]) nn mass K ht
  }

  refine ⟨test,rfl,?_⟩
  intro ω good
  change ¬ ((∃ j, |p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω / |p j ω|) at good
  push Not at good
  refine ⟨fun j eq => ?_,?_⟩
  · have h := good.1 j
    simp only [p,eq,zero_div,abs_zero] at h
    exact (not_lt_of_ge (by positivity)) h
  · simpa only [p,w,abs_div,div_div_div_cancel_right₀ (abs_ne_zero.mpr (W _).nonzero)] using good.2

end BoundedMBL
