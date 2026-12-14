import imbrie.RepairedLieField
import imbrie.TransverseRepresentative
import imbrie.InstallResidual
import imbrie.InitialStep

/-! # Installing the full physical diagonal after the graded first transition -/

noncomputable section
open MBL MBL.Imbrie MeasureTheory Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField

def installed (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) {L : ℕ} (s : Config L) :=
  physicalEnergy γ ε o (clipTransverse ω) s

theorem physicalFrame_value (γ t : ℝ) (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) :
    (physicalFrame (L:=L) γ (Real.exp (-t/20)) o ω).val = firstRepairFrameValue γ t o ω L := by
  simp [physicalFrame,repairFrame,bulkFrame,ClearSweep.frame,firstRepairFrameValue,Interaction.total,generator]

theorem response_prices {z C : ℝ} (hz : 0<z) (hC : 0<C) {t γ : ℝ}
    (ht : max (2/z) (2*C) ≤ t) (size : |γ|=Real.exp (-t)) :
    let ε := Real.exp (-t/20)
    |γ|/ε ≤ z ∧ C*(|γ|^2/ε^3) ≤ Real.exp (-t) := by
  intro ε
  have h₁ := (le_max_left ..).trans ht
  have h₂ := (le_max_right ..).trans ht
  rw [show 2/z = 2*(1/z) by ring] at h₁
  have one : 1/z ≤ Real.exp (19*t/20) := by linarith [Real.add_one_le_exp (19*t/20),one_div_pos.mpr hz]
  have cost : C ≤ Real.exp (17*t/20) := by linarith [Real.add_one_le_exp (17*t/20)]
  dsimp only [ε]
  rw [size,← Real.exp_sub]
  constructor
  · rw [show -t - -t/20 = -(19*t/20) by ring, Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using (div_le_iff₀ hz).1 one)
  · rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub]
    exact (mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add]; congr 1; ring)

/-- The first corrected energy is measurable at each label, agrees almost
surely with the actual repaired Hamiltonian diagonal, and has a clear-field
slope decaying with the transverse coupling, uniformly over every box. -/
theorem attained_corrected_first_transition (P : DisorderLaw) :
    ∃ T : ℝ, ∀ (γ t : ℝ), T≤t → |γ|=Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      let p := firstPrices t (firstFrameFactor t)
      let ε := Real.exp (-t/20)
      ∃ (seed : ScaleClass P γ t p o L 0) (x : ScaleClass P γ t p o L 1),
        seed.energy = (fun ω => bareEnergy ω o) ∧ x.energy = (fun ω s => installed γ ε o ω s) ∧
        x.paid = firstCollarComponents ε o L ∧ GapResponse o x.paid x.energy (Real.exp (-t)) ∧
        (∀ᵐ ω ∂law P, ∀ s, x.energy ω s = (inEigenbasis (x.U ω) (boxHam γ ω o L) s s).re) ∧
        Nonempty (ScaleStep seed x) := by
  obtain ⟨z,C,hz,hC,physical⟩ := physical_gap_secant
  let T₀ := max 1000 (960*(P.densityBound:ℝ))
  refine ⟨max T₀ (max (2/z) (2*C)),?_⟩
  intro γ t high size o L p ε
  have ht₀ : T₀ ≤ t := (le_max_left ..).trans high
  have ht : 1000≤t := (le_max_left ..).trans ht₀
  have ⟨small,price⟩ := response_prices hz hC ((le_max_right ..).trans high) size
  let E (ω : ImbrieModel.Disorder) (s : Config L) := installed γ ε o ω s
  have resp : GapResponse o (firstCollarComponents ε o L) E (Real.exp (-t)) := by
    intro ω s u i _ x y
    dsimp only
    intro hx hy
    have est := physical γ t ht size small (clipTransverse ω) (clipTransverse_bound ω) o L i x y s u hx hy
    exact est.trans (mul_le_mul_of_nonneg_right price (abs_nonneg _))
  have half : Real.exp (-t) ≤ p.slope 1 := by
    change Real.exp (-t) ≤ 1/2
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp t])
  have cap : GapResponse o (firstCollarComponents ε o L) E (p.slope 1) := by
    intro ω s u i ne x y
    dsimp only
    intro hx hy
    exact (resp ω s u i ne x y hx hy).trans (mul_le_mul_of_nonneg_right half (abs_nonneg _))
  have four : 4*Real.exp (-(11*t/8)) ≤ p.strength 1 := by
    have room : 4 ≤ Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
    refine (mul_le_mul_of_nonneg_right room (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; norm_num [p,firstPrices]; ring
  have weight : p.κ 1*t ≤ t/40 := by norm_num [p,firstPrices]; linarith
  have density : 24*(P.densityBound:ℝ) ≤ Real.exp (t/40) := by
    have hd := (le_max_right ..).trans ht₀
    linarith [Real.add_one_le_exp (t/40)]
  have original := physical_first_repair_with_frame P γ t p o L ht size (by rfl) (by rfl)
  have witness := firstClass_of_repair_install_matching_residual P γ t ε p o L (by linarith)
    weight _ four (firstInstalledEnergy γ ε o) E
    (fun s => (physicalEnergy_measurable γ ε o s).comp clipTransverse_measurable) cap
    (law_first_collar_hullPrice P p (by linarith) density (by rfl) (by rfl) o)
    (fun ω V => V.val = firstRepairFrameValue γ t o ω L) (by
      filter_upwards [original,clipTransverse_ae P] with ω cert clip
      obtain ⟨V,G,frame,form,gi,gb,tail⟩ := cert
      rw [firstInstalled_diagonal] at form
      refine ⟨V,G,frame,form,gi,gb,?_,tail⟩
      intro s
      have eq : physicalFrame (L:=L) γ ε o ω = V := Subtype.ext ((physicalFrame_value ..).trans frame.symm)
      dsimp only [E,installed,physicalEnergy]
      rw [clip,eq,form]
      simp [waiting_diagonal,ε])
  obtain ⟨x,energy,paid,_,frame⟩ := witness
  refine ⟨initialClass P γ t ht size o L,x,rfl,energy,paid,by simpa only [paid,energy] using resp,?_,
    first_transition_of_frame P γ t ht₀ size o L x paid frame⟩
  filter_upwards [frame,clipTransverse_ae P] with ω fr clip
  intro s
  have eq : physicalFrame (L:=L) γ ε o ω = x.U ω := Subtype.ext ((physicalFrame_value ..).trans fr.symm)
  simp only [energy,E,installed,clip,physicalEnergy,eq]

end ImbrieModel.Multiscale.FirstField
