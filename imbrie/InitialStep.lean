import imbrie.InitialStepTests

/-! # The physical scale-zero to scale-one transition -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open ImbrieModel.ParallelRepair
open scoped ENNReal
namespace ImbrieModel.Multiscale

theorem firstFrameFactor_nonneg {t : ℝ} (ht : 1000 ≤ t) : 0 ≤ firstFrameFactor t := by
  have qlt : firstLieRatio t < 1 := (first_scale_prices t ht).1
  have hF : 0 ≤ firstObservationFactor t :=
    div_nonneg (by positivity) (sub_nonneg.mpr qlt.le)
  have hden : 0 ≤ 1-Real.exp (-(t/40)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  unfold firstFrameFactor
  positivity

def initialClass (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 0 :=
  physicalSeed P γ t _ o L (firstPrices_seed _ (by linarith) size) (firstFrameFactor_nonneg ht)

/-- The first graded tests and gates depend on the seed, paid collars and
physical frame, so they also certify a class with the residual diagonal installed. -/
theorem first_transition_of_frame (P : DisorderLaw) (γ t : ℝ)
    (ht : max 1000 (960*(P.densityBound:ℝ)) ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ)
    (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
    (frame : ∀ᵐ ω ∂law P, (x.U ω).val = firstRepairFrameValue γ t o ω L) :
    Nonempty (ScaleStep (initialClass P γ t ((le_max_left _ _).trans ht) size o L) x) := by
  classical
  let ε := Real.exp (-t/20)
  refine ⟨{
    Label := Fin L
    source := fun ω => bareFlips γ ω o L
    rest := fun _ => ⟨fun _ => ∅,fun _ => 0,fun _ _ _ _ => Commute.zero_right _⟩
    split := .of_forall fun ω => by
      change (bareFlips γ ω o L).total = (bareFlips γ ω o L).total + ∑ _ : Fin L, (0 : Op L)
      simp
    degree := fun _ => 1
    degree_pos := fun _ => Nat.zero_lt_one
    pass := regularSites L o ε
    ratio := first_ratio P γ t (firstFrameFactor t) (by linarith [(le_max_left _ _).trans ht]) size o L
    failure_price := first_failure_price P γ t (firstFrameFactor t) ht o L
    repairs := fun ω => (isolated (firstBad ε o L ω)).toList.map (firstShell γ o ω)
    repair_paid := ?_
    frame := ?_
    keep := fun _ _ _ _ h => (Finset.notMem_empty _ h).elim
  }⟩
  · intro ω g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    rw [paid]
    exact firstShell_paid γ ε o ω (Finset.mem_toList.mp hj)
  · filter_upwards [frame] with ω hω
    simpa [firstRepairFrameValue,initialClass,physicalSeed,firstShell,List.map_map,Function.comp_def,bareFlips,ε] using hω

/-- An actual first ScaleStep, uniformly over all translated physical boxes.
The source consists of every bare transverse flip. The frame in the output
class is the product of the paid singleton repairs and the exponential of
the generators computed from precisely the passing flips in the input. -/
theorem attained_first_transition (P : DisorderLaw) (γ t : ℝ)
    (ht : max 1000 (960*(P.densityBound:ℝ)) ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) :
    let ε := Real.exp (-t/20)
    let p := firstPrices t (firstFrameFactor t)
    let seed := initialClass P γ t ((le_max_left _ _).trans ht) size o L
    ∃ x : ScaleClass P γ t p o L 1, x.energy = firstInstalledEnergy γ ε o ∧
      x.paid = firstCollarComponents ε o L ∧ x.active = x.paid ∧ Nonempty (ScaleStep seed x) := by
  classical
  intro ε p seed
  obtain ⟨x,energy,paid,active,frame⟩ := attained_first_scale_with_frame P γ t ht size o L
  exact ⟨x,energy,paid,active,first_transition_of_frame P γ t ht size o L x paid frame⟩

end ImbrieModel.Multiscale
