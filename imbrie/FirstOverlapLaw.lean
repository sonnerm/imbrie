import imbrie.FirstRemainderTrial
import imbrie.FiniteScaleGapTest

/-! # Local hull law for the complete physical first remainder trial -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.FirstOverlapLaw
open FrozenSector FiniteScaleHull FirstRemainderTrial

variable {L n : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}

/-- A short interval witness fits inside the deterministic enclosing box at
its anchor. The frozen-sector representation handles actual box boundaries. -/
theorem bareWindowWitness_gapTest (ω : Disorder) (i : Fin L)
    (hit : BareWindowWitness t o n ω i) :
    chunk o i.val ((n+2)+2) ω ∈ gapTest ((n+2)+2) (Real.exp (-t/100)) := by
  obtain ⟨I,hi,width,interval,s,u,ne,outside,gap⟩ := hit
  let leftmost := I.min' ⟨i,hi⟩
  let rightmost := I.max' ⟨i,hi⟩
  have hl : leftmost ∈ I := I.min'_mem _
  have hr : rightmost ∈ I := I.max'_mem _
  have shape : I = Finset.Icc leftmost rightmost :=
    Finset.Subset.antisymm (fun j hj => Finset.mem_Icc.mpr ⟨I.min'_le j hj, I.le_max' j hj⟩)
      (interval _ hl _ hr)
  have card : I.card = rightmost.val+1-leftmost.val := by
    rw [shape, Fin.card_Icc]
  have ordered : leftmost.val ≤ rightmost.val := I.min'_le _ hr
  have hR := rightmost.isLt
  let J : Interval L I.card := ⟨leftmost.val, by omega⟩
  have start : J.start = leftmost.val := rfl
  have finish : J.start+I.card = rightmost.val+1 := by omega
  have member (j : Fin L) : j ∈ I ↔ J.start ≤ j.val ∧ j.val < J.start + I.card := by
    rw [finish, start, shape, Finset.mem_Icc]
    change (leftmost.val ≤ j.val ∧ j.val ≤ rightmost.val) ↔ _
    omega
  have fill (v : Config L) (frozen : ∀ j ∉ I, v j = 0) :
      J.fill 0 (fun j => v (J.site j)) = v := by
    funext j
    by_cases h : J.start ≤ j.val ∧ j.val < J.start+I.card
    · have idx : J.site ⟨j.val-J.start, by omega⟩ = j := Fin.ext (by
        change J.start+(j.val-J.start) = j.val
        omega)
      simp only [Interval.fill, dite_eq_left h, idx]
    · have zero := frozen j (mt (member j).mp h)
      simp [Interval.fill,h,zero]
  have hs := fill s (fun _ h => (outside _ h).1)
  have hu := fill u (fun _ h => (outside _ h).2)
  let S : Config I.card := fun j => s (J.site j)
  let U : Config I.card := fun j => u (J.site j)
  have diff : S ≠ U := by
    intro eq
    apply ne
    exact hs.symm.trans ((congrArg (J.fill 0) eq).trans hu)
  have mi := (member i).mp hi
  apply gapTest_of_frozen J 0 S U diff o ω i.val ((n+2)+2) (by omega) (by omega)
  rw [hs,hu]
  exact gap.le

private theorem old_gap_covered (ω : Disorder) (i j : Fin L) (near : i ∈ ball j 1)
    (res : SiteResonant (Real.exp (-t/20)) ω (o+(j.val:ℤ))) :
    chunk o i.val ((n+2)+2) ω ∈ oldTest (Real.exp (-t/20)) ((n+2)+1) := by
  apply oldMask_covered
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,res,?_⟩
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near ⊢
  omega

/-- The actual occupied mask is covered pointwise by the same local tests
as the finite-scale hull law. -/
theorem family_cover
    (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
    (ht : 1000 ≤ t) (cutoff : n ≤ 4) (ω : Disorder) (i : Fin L)
    (hit : i ∈ ((family x energy paid ht n cutoff).newPaid ω).biUnion id) :
    chunk o i.val ((n+2)+2) ω ∈ oldTest (Real.exp (-t/20)) ((n+2)+1) ∪
      gapTest ((n+2)+2) (widened t (Real.exp (-t/100)) (n+2)) := by
  rcases newPaid_bare_mask x energy paid ht n cutoff ω i hit with ⟨j,near,res⟩ | bare
  · exact Or.inl (old_gap_covered (n := n) ω i j near res)
  · obtain ⟨s,u,ne,gap⟩ := bareWindowWitness_gapTest ω i bare
    exact Or.inr ⟨s,u,ne,gap.trans (le_add_of_nonneg_right (by positivity))⟩

/-- The anchored log-squared law holds for the actual merged paid components
of the complete first-remainder family. -/
theorem law_family_closedPaid
    (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
    (cold : trialThreshold P (n+2) ≤ t) (size : |γ| = Real.exp (-t))
    (cutoff : n ≤ 4) (i : Fin L) (m : ℕ) :
    let ht : 1000 ≤ t := (le_max_left ..).trans cold
    let F := family x energy paid ht n cutoff
    let a := t/(2000*((4*((n+2)+2)+1:ℕ):ℝ))
    law P {ω | ∃ I ∈ F.closedPaid ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  intro ht F a
  exact hull_of_local_tests P (n+2) γ t (Real.exp (-t/100)) cold size le_rfl o
    (fun ω => (F.newPaid ω).biUnion id) (family_cover x energy paid ht cutoff) i m

/-- An attained first scale, its complete short buffered family and the
separate closed paid law, uniformly over origins and box lengths. -/
theorem attained_first_overlap_law (P : DisorderLaw) (γ t : ℝ) (n : ℕ) (cutoff : n ≤ 4)
    (high : max 1000 (960*(P.densityBound:ℝ)) ≤ t)
    (cold : trialThreshold P (n+2) ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) :
    let ε := Real.exp (-t/20)
    let p := firstPrices t (firstFrameFactor t)
    let seed := initialClass P γ t ((le_max_left _ _).trans high) size o L
    let a := t/(2000*((4*((n+2)+2)+1:ℕ):ℝ))
    ∃ (x : ScaleClass P γ t p o L 1)
      (F : BufferedTrial.Family x (RemainderTrial.Label (RemainderTrial.shortSupports L n)) (1/100)),
      x.energy = firstInstalledEnergy γ ε o ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid ∧ Nonempty (ScaleStep seed x) ∧
      ∀ (i : Fin L) (m : ℕ),
        law P {ω | ∃ I ∈ F.closedPaid ω, NearHull i I ∧ m ≤ I.card} ≤
          ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  obtain ⟨x,energy,paid,active,frame⟩ := attained_first_scale_with_frame P γ t high size o L
  exact ⟨hermitianClass x, family x energy paid ((le_max_left ..).trans cold) n cutoff,
    energy,paid,active,first_transition_of_frame P γ t high size o L (hermitianClass x) paid frame,
    law_family_closedPaid x energy paid cold size cutoff⟩

end ImbrieModel.Multiscale.FirstOverlapLaw
