import imbrie.LogSquaredSchedule

/-! # Occupancy of the terminal hulls at the linear sweep schedule -/

noncomputable section
open MBL MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal

namespace ImbrieModel.Multiscale.LogSquaredSchedule

/-- A site belongs to a paid hull only if an actual bare test has failed
within the terminal padding radius. The number of tests in this window
costs at most half of the exponential decay of the mark density. -/
theorem eventually_paid_density (P : DisorderLaw) :
    ∀ᶠ t : ℝ in atTop, let N := ⌊t/2000000⌋₊
      ∀ (o : ℤ) (L : ℕ) (i : Fin L),
        law P {ω | ∃ I ∈ FiniteOrderHull.paid (width N) (radius N) t o L ω, i ∈ I} ≤
          ENNReal.ofReal (Real.exp (-t/32)) := by
  classical
  filter_upwards [eventually_ge_atTop (2000000:ℝ),
      eventually_marks_density P (κ := 1) zero_le_one] with t ht marks
  intro N o L i
  let d := radius N
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hcap : (N:ℝ) ≤ t/2000000 := Nat.floor_le (by linarith)
  have hr : (d:ℝ) ≤ 4*(N:ℝ) := by
    have : d ≤ 4*N := by dsimp only [d,radius,width]; omega
    exact_mod_cast this
  let E (j : Fin L) := {ω | j ∈ FiniteOrderHull.marks (width N) t o L ω}
  have cover : {ω | ∃ I ∈ FiniteOrderHull.paid (width N) d t o L ω, i ∈ I} ⊆
      ⋃ j ∈ ball i d, E j := by
    rintro ω ⟨I,hI,hi⟩
    have padded : i ∈ pad d (FiniteOrderHull.marks (width N) t o L ω) :=
      (mem_contiguousComponents.mp hI).1.2.1 hi
    obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp padded
    have close : j ∈ ball i d := by
      simpa only [ball,Finset.mem_filter,Finset.mem_univ,true_and,and_comm] using near
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨close,hj⟩⟩
  apply (measure_mono cover).trans
  apply (measure_biUnion_finset_le ..).trans
  let p := ENNReal.ofReal (Real.exp (-t/16))
  have single (j : Fin L) : law P (E j) ≤ p := marks N hN (by rw [last_one]) o L j
  refine (Finset.sum_le_sum (g := fun _ => p) fun j _ => single j).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  have card : ((ball i d).card:ℝ≥0∞) ≤ (2*d+1:ℕ) := by
    exact_mod_cast MFI.card_ball_le i d
  refine (show ((ball i d).card:ℝ≥0∞)*p ≤ (2*d+1:ℕ)*p from ?_).trans ?_
  · exact mul_le_mul_left card p
  · dsimp only [p]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.exp (t/32) * Real.exp (-t/16) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        push_cast
        linarith only [ht,hcap,hr,Real.add_one_le_exp (t/32)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end ImbrieModel.Multiscale.LogSquaredSchedule
