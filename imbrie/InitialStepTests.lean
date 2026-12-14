import imbrie.Prices

/-! # The shell, acceptance test and anchored failure budget of the first step -/

noncomputable section
open MBL Matrix MeasureTheory BoundedMBL.Multiscale
open ImbrieModel.ParallelRepair
open scoped ENNReal
namespace ImbrieModel.Multiscale
variable {L : ℕ}

def firstShell (γ : ℝ) (o : ℤ) (ω : Disorder) (j : Fin L) : ShellGate L where
  window := ball j 1
  gate := bareGate γ o ω j
  support := (bareGate_spec γ o ω j).1.support

/-- A whole interval of the collar mask lies in one maximal component. -/
theorem collarInterval_contained {M W : Finset (Fin L)} (hit : CollarInterval M W) :
    ∃ I ∈ contiguousComponents M, W ⊆ I := by
  classical
  let B := (Finset.univ : Finset (Finset (Fin L))).filter
    (fun I => CollarInterval M I ∧ W ⊆ I)
  have member : W ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit,Finset.Subset.refl _⟩
  obtain ⟨I,hI,largest⟩ := Finset.exists_max_image B Finset.card ⟨W,member⟩
  obtain ⟨covered,sub⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I,mem_contiguousComponents.mpr ⟨covered,?_⟩,sub⟩
  intro J hJ inc
  exact (Finset.eq_of_subset_of_card_le inc (largest J
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ,sub.trans inc⟩))).symm

theorem firstShell_paid (γ ε : ℝ) (o : ℤ) (ω : Disorder) {j : Fin L}
    (hj : j ∈ isolated (firstBad ε o L ω)) :
    ∃ I ∈ firstCollarComponents ε o L ω, (firstShell γ o ω j).window ⊆ I := by
  classical
  have res := mem_firstBad.mp (Finset.mem_filter.mp hj).1
  apply collarInterval_contained
  refine ⟨⟨j,by simp [firstShell,ball]⟩,?_,ball_interval j 1⟩
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,res,ha⟩

/-- In the seed frame, every accepted nonzero matrix entry has the physical
spin-flip destination. The bare cutoff gives a strictly stronger exponential
ratio than the gain required by the scale schedule. -/
theorem first_ratio (P : DisorderLaw) (γ t ext : ℝ) (ht : 0 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) :
    ∀ᵐ ω ∂law P, ∀ j ∈ regularSites L o (Real.exp (-t/20)) ω, ∀ s u,
      ‖(bareFlips γ ω o L).term j s u‖ ≤ Real.exp (-(firstPrices t ext).gain*t*(1:ℕ)) *
        |bareEnergy ω o s - bareEnergy ω o u| := by
  classical
  have ratio : |γ|/Real.exp (-t/20) ≤ Real.exp (-(firstPrices t ext).gain*t*(1:ℕ)) := by
    rw [size,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    norm_num [firstPrices]
    linarith
  filter_upwards [ae_transverse_bound P] with ω bound
  intro j hj s u
  have pass := pass_of_not_siteResonant γ (Real.exp_pos _) (Finset.mem_filter.mp hj).2 (bound _)
  change ‖(((_ : ℝ) : ℂ) • siteOp j (pauli 0)) s u‖ ≤ _
  rw [FirstRotation.transverse_entry]
  split_ifs with dest
  · subst u
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (pass s).trans (mul_le_mul_of_nonneg_right ratio (abs_nonneg _))
  · rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- A rejected degree-one source anchored at i can only be the flip at i.
This includes the threshold d=0. Larger thresholds make the event empty. -/
theorem first_failure_price (P : DisorderLaw) (γ t ext : ℝ)
    (ht : max 1000 (960*(P.densityBound:ℝ)) ≤ t) (o : ℤ) (L : ℕ) (i : Fin L) (d : ℕ) :
    law P {ω | ∃ h, h ∉ regularSites L o (Real.exp (-t/20)) ω ∧
      (bareFlips γ ω o L).term h ≠ 0 ∧ i ∈ (bareFlips γ ω o L).region h ∧ d ≤ 1} ≤
      ENNReal.ofReal ((firstPrices t ext).hullFactor * Real.exp (-(firstPrices t ext).hullRate*t*d)) := by
  classical
  by_cases degree : d ≤ 1
  · have h := law_sites_resonant_le P {o+(i.val:ℤ)} (Real.exp (-t/20))
    simp only [Finset.card_singleton,pow_one,Finset.mem_singleton,forall_eq] at h
    apply (measure_mono ?_).trans (h.trans ?_)
    · rintro ω ⟨j,miss,_,anchor,_⟩
      have eq : i = j := Finset.mem_singleton.mp anchor
      subst j
      exact mem_firstBad.mp (Finset.mem_compl.mpr miss)
    · have price : (4:ℝ)*(P.densityBound:ℝ)*Real.exp (-t/20) ≤
          (firstPrices t ext).hullFactor * Real.exp (-(firstPrices t ext).hullRate*t*d) := by
        have ht₀ := (le_max_left _ _).trans ht
        have hρ := (le_max_right _ _).trans ht
        have factor : 4*(P.densityBound:ℝ) ≤ Real.exp (t/40) := by linarith [Real.add_one_le_exp (t/40)]
        calc
          _ ≤ Real.exp (t/40)*Real.exp (-t/20) := mul_le_mul_of_nonneg_right factor (Real.exp_pos _).le
          _ ≤ Real.exp (-(firstPrices t ext).hullRate*t*d) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have dd : (d:ℝ) ≤ 1 := by exact_mod_cast degree
            dsimp [firstPrices]
            nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr dd),ht₀]
          _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num [firstPrices])
      simpa [ENNReal.ofReal_mul, mul_assoc] using ENNReal.ofReal_le_ofReal price
  · simp [degree]

end ImbrieModel.Multiscale
