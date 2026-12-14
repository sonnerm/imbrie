import imbrie.ext.bounded_mbl.RepairedBoundaryRatios

/-! # Joint true ratio failures at exposed charge-changing interfaces -/

open MBL MBL.Imbrie Matrix MeasureTheory Set
open scoped ENNReal Classical Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum
variable {L m : ℕ} {ι : Type} [Fintype ι]

/-- Rectangular windows, including exact poles, for a whole family with
independent transfer rows on the shifted blocks. -/
theorem covariant_windows {τ : Type*} [Fintype τ] [DecidableEq τ]
    (P : Fin L → τ) (G : (Fin L → ℝ) → Config L → ℝ)
    (mG : ∀ s, Measurable fun y => G y s)
    (shiftG : ∀ y (h : τ → ℝ) s, G (y+fun j => h (P j)) s=G y s+∑ k,h k*charge P s k) (o : ℕ)
    (T : Finset τ) (s t : ι → Config L) (c r : ι → ℝ) {e : ℝ} (he : 0<e)
    (onto : Function.Surjective (fun x : T → ℝ => fun i => ∑ j : T, (transfer P (s i) (t i) j:ℝ)*x j)) :
    let E (ω : Disorder) := G (fun j => ω (o+j.val))
    law {ω | ∀ i, |E ω (s i)-E ω (t i)-c i|≤r i} ≤
      (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈T)).card*
        ∏ i, ENNReal.ofReal (r i/(2*e)) := by
  intro E
  let z (h : T → ℝ) (k : τ) := if hk : k∈T then e*h ⟨k,hk⟩ else 0
  let v (h : T → ℝ) (j : Fin L) := z h (P j)
  let w (j : Fin L) := if P j∈T then e else 0
  let Ev (y : Fin L → ℝ) := G y
  let gap (y : Fin L → ℝ) (i : ι) := Ev y (s i)-Ev y (t i)-c i
  let A := {y | ∀ i, |gap y i|≤r i}
  have mA : MeasurableSet A := by
    change MeasurableSet {y | ∀ i, |gap y i|≤r i}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le ((((mG _).sub (mG _)).sub_const _).abs) measurable_const
  have mv : Measurable v := measurable_pi_iff.mpr fun j => by
    by_cases mem : P j∈T <;> simp [v,z,mem]
    fun_prop
  have size : ∀ᵐ h ∂Measure.pi (fun _ : T => WeakLink.unif), ∀ j, |v h j|≤w j := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : P j∈T
    · have one : ∀ᵐ y ∂WeakLink.unif, y∈Icc (-1:ℝ) 1 := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
      have hh := (measurePreserving_eval (fun _ : T => WeakLink.unif) (⟨P j,hj⟩ : T)).quasiMeasurePreserving.ae one
      exact hh.mono fun h ok => by simpa [v,z,w,hj,abs_mul,abs_of_pos he] using mul_le_mul_of_nonneg_left (abs_le.mpr ok) he.le
    · simp [v,z,w,hj]
  have test y h (i : ι) : gap (y+v h) i=gap y i+2*e*∑ j : T,(transfer P (s i) (t i) j:ℝ)*h j := by
    simp only [gap,Ev,v,shiftG,add_sub_add_comm]
    have sum : (∑ k, z h k*charge P (s i) k)-(∑ k, z h k*charge P (t i) k)=
        2*e*∑ j : T,(transfer P (s i) (t i) j:ℝ)*h j := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      simp_rw [← mul_sub,← transfer_twice]
      let term k := z h k*(2*(transfer P (s i) (t i) k:ℝ))
      calc
        _ = ∑ k∈T,term k := (Finset.sum_subset (Finset.subset_univ T)
          (fun k _ outside => by simp [term,z,outside])).symm
        _ = ∑ k : T, term k := (Finset.sum_coe_sort T term).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [term,z,k.property,↓reduceDIte]
          ring
    linarith only [sum]
  let F := A.indicator (fun _ => (1:ℝ≥0∞))
  have mF : Measurable F := measurable_const.indicator mA
  have cap (y : Fin L → ℝ) : (∫⁻ h, F (y+v h) ∂Measure.pi (fun _ : T => WeakLink.unif)) ≤
      ∏ i, ENNReal.ofReal (r i/(2*e)) := by
    let B := (fun h => y+v h) ⁻¹' A
    have mB : MeasurableSet B := (measurable_const.add mv) mA
    have eq (h) : F (y+v h) = B.indicator (fun _ => (1:ℝ≥0∞)) h := by
      by_cases hh : y+v h∈A
      · simp [F,B,hh]
      · simp [F,B,hh]
    simp_rw [eq]
    rw [lintegral_indicator mB,lintegral_const,Measure.restrict_apply_univ,one_mul]
    apply BareJointGaps.joint_window (fun i (j:T) => transfer P (s i) (t i) j)
      (fun i => gap y i/(2*e)) _ onto
    intro h hit i
    have eq' : gap y i/(2*e)+(∑ j : T,(transfer P (s i) (t i) j:ℝ)*h j)=gap (y+v h) i/(2*e) := by
      rw [test]
      field_simp
    rw [eq',abs_div,abs_of_pos (by positivity : 0<2*e)]
    exact div_le_div_of_nonneg_right (hit i) (by positivity)
  have bound := BlockShiftRank.shift_average v mv w size F mF _ cap
  simp only [F,lintegral_indicator mA,lintegral_const,Measure.restrict_apply_univ,one_mul] at bound
  let X (ω : Disorder) (j : Fin L) := ω (o+j.val)
  have mp : MeasurePreserving X law (Measure.pi fun _ => WeakLink.unif) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),box_fields_law o L⟩
  change law (X ⁻¹' A)≤_
  rw [mp.measure_preimage mA.nullMeasurableSet]
  simpa only [w,apply_ite (fun t : ℝ => 1+t),apply_ite ENNReal.ofReal,add_zero,ENNReal.ofReal_one,
    ← Finset.prod_filter,Finset.prod_const] using bound

/-- Rectangular windows, including exact poles, for a whole family with
independent transfer rows on the shifted blocks. -/
theorem physical_windows {τ : Type*} [Fintype τ] [DecidableEq τ]
    (P : Fin L → τ) (anchor : τ → Fin L) (right : Function.RightInverse anchor P) (J Δ : ℝ) (o : ℕ)
    (T : Finset τ) (s t : ι → Config L) (c r : ι → ℝ) {e : ℝ} (he : 0<e)
    (onto : Function.Surjective (fun x : T → ℝ => fun i => ∑ j : T, (transfer P (s i) (t i) j:ℝ)*x j)) :
    let E (ω : Disorder) := energy P anchor J Δ (fun j => ω (o+j.val))
    law {ω | ∀ i, |E ω (s i)-E ω (t i)-c i|≤r i} ≤
      (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈T)).card*
        ∏ i, ENNReal.ofReal (r i/(2*e)) := by
  exact covariant_windows P (energy P anchor J Δ) (measurable_energy P anchor J Δ)
    (energy_shift P anchor right J Δ) o T s t c r he onto

end BoundedMBL.RepairedBlockSpectrum
