import imbrie.ext.bounded_mbl.DressedIslandLayer
import imbrie.ext.bounded_mbl.SecondBoxHulls

/-! # Footprints for a second proposal with dimer repair -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

/-- The fused components and the windows read by the first comparison. -/
def secondProposalFootprints (F B : Region L) (R : ℕ) : Hulls L :=
  secondBoxCores F B R ∪ F.image (fun j => ball j 6)

theorem dressedCore_subset_secondBoxCore (F B : Region L) (R : ℕ) {I : Region L}
    (hI : I ∈ dressedCores F) : ∃ Q ∈ secondBoxCores F B R, I ⊆ Q := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hI
  exact secondBoxCore_covers_old F B R b (Finset.mem_filter.mp hb).2.1

theorem nearHull_mono_region {i : Fin L} {I Q : Region L} (h : I ⊆ Q) : NearHull i I → NearHull i Q := by
  rintro ⟨j,hj,hi⟩
  have size := Finset.card_le_card h
  exact ⟨j,h hj,MBL.LightCone.ball_subset_ball (by simpa using size) hi⟩

theorem clearAt_dressedFootprints_of_secondProposal {F B : Region L} {R r : ℕ} {i : Fin L}
    (h : ClearAt (secondProposalFootprints F B R) i r) : ClearAt (dressedFootprints F) i r := by
  intro I hI hi
  rcases Finset.mem_union.mp hI with core | window
  · obtain ⟨Q,hQ,sub⟩ := dressedCore_subset_secondBoxCore F B R core
    exact (Nat.mul_le_mul_left 4 (Finset.card_le_card sub)).trans
      (h Q (Finset.mem_union_left _ hQ) (nearHull_mono_region sub hi))
  · exact h I (Finset.mem_union_right _ window) hi

theorem secondProposalFootprint_intervals (F B : Region L) (R : ℕ) :
    ∀ I ∈ secondProposalFootprints F B R, ∀ i ∈ I, ∀ j ∈ I, Finset.Icc i j ⊆ I := by
  intro I hI
  rcases Finset.mem_union.mp hI with core | window
  · exact (secondBoxCore_geometry F B R).intervals I core
  · exact first_footprint_intervals F I (Finset.mem_union_right _ window)

/-- Replacing the paid hulls by the fused components and first comparison
windows keeps the same dimer rotation and preserves the layer profile. -/
theorem secondProposal_dimer_layer (F B : Region L) (R : ℕ) (G : Frame L)
    (J Δ : ℝ) (ω : Disorder) (σ : ℝ) :
    let v : RepairLayer L := ⟨G,secondProposalFootprints F B R,dimerRepairs F J Δ ω⟩
    v.rotation=dimerFrame F J Δ ω ∧ v.Profile σ := by
  intro v
  have old := dimer_layer_profile F J Δ ω σ
  refine ⟨old.1,secondProposalFootprint_intervals F B R,?_⟩
  intro b hb
  have props := old.2.2 b hb
  refine ⟨Finset.mem_union_right _ ?_,props.2⟩
  change b ∈ dimerRepairs F J Δ ω at hb
  unfold dimerRepairs at hb
  obtain ⟨label,_,rfl⟩ := List.mem_map.mp hb
  exact Finset.mem_image.mpr ⟨label.property.choose,
    (Finset.mem_filter.mp label.property.choose_spec.1).1,rfl⟩

/-- Any predicate of both masks is measurable. -/
theorem measurable_secondProposal_masks (J Δ g d : ℝ) (p : ℕ) (P : Region L → Region L → Prop) :
    MeasurableSet {ω | P (failedMask J Δ g L ω) (secondBoxMask J Δ d L p ω)} := by
  classical
  have eq : {ω | P (failedMask J Δ g L ω) (secondBoxMask J Δ d L p ω)} =
      ⋃ F : Region L, {ω | failedMask J Δ g L ω=F} ∩ {ω | P F (secondBoxMask J Δ d L p ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨_,rfl,h⟩
    · rintro ⟨F,eq,h⟩
      rwa [eq]
  rw [eq]
  exact MeasurableSet.iUnion fun F =>
    (measurable_mask_property J Δ g (· = F)).inter (measurable_secondBoxMask_property J Δ d p (P F))

theorem secondProposal_layer_measurable (J Δ g d : ℝ) (p R : ℕ) (G : Disorder → Frame L)
    (hG : ∀ s t, Measurable fun ω => (G ω).val s t) :
    let F := failedMask J Δ g L
    let B := secondBoxMask J Δ d L p
    LayerMeasurable fun ω =>
      (⟨G ω,secondProposalFootprints (F ω) (B ω) R,dimerRepairs (F ω) J Δ ω⟩ : RepairLayer L) := by
  intro F B
  have old := dimer_layer_measurable (L := L) J Δ g
  constructor
  · rintro ⟨H,D⟩
    let geometry := fun ω => (dimerRepairs (F ω) J Δ ω).map
      (fun b => (b.footprint,b.seed.window,b.shells.map ShellGate.window))
    have geom : MeasurableSet {ω | geometry ω = D} := by
      let E (Q : Hulls L) := {ω | (dressedFootprints (F ω),geometry ω)=(Q,D)}
      have eq : {ω | geometry ω=D} = ⋃ Q : Hulls L, E Q := by
        ext ω
        simp [E]
      rw [eq]
      exact MeasurableSet.iUnion fun Q => old.geometry (Q,D)
    have foot : MeasurableSet {ω | secondProposalFootprints (F ω) (B ω) R = H} :=
      measurable_secondProposal_masks J Δ g d p (fun F B => secondProposalFootprints F B R=H)
    change MeasurableSet {ω | (secondProposalFootprints (F ω) (B ω) R,geometry ω)=(H,D)}
    have eq : {ω | (secondProposalFootprints (F ω) (B ω) R,geometry ω)=(H,D)} =
        {ω | secondProposalFootprints (F ω) (B ω) R = H} ∩ {ω | geometry ω=D} := by ext; simp
    rw [eq]
    exact foot.inter geom
  · intro n s t
    cases n with
    | zero => simpa only [RepairLayer.gates,List.getElem?_cons_zero,Option.getD_some] using hG s t
    | succ n => simpa only [RepairLayer.gates,List.getElem?_cons_succ] using old.gates (n+1) s t

/-- Both the newly fused cores and the first comparison windows fit the
scale-three risk slot together. -/
theorem secondProposal_hull_law_of_box_bounds {J Δ g d : ℝ} (boxes : FirstBoxBound J Δ g)
    (p R : ℕ) (recent : ∀ A, law (secondBoxFailures J Δ d L p A) ≤ (ENNReal.ofReal (secondBoxHullRate R))^A.card)
    (i : Fin L) (M : ℝ) (hm : 1≤M) :
    let F := failedMask J Δ g L
    let B := secondBoxMask J Δ d L p
    let H := fun ω => secondProposalFootprints (F ω) (B ω) R
    law (hullEvent (geometricSchedule J) H i M) ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) := by
  intro F B H
  have eq : hullEvent (geometricSchedule J) H i M =
      hullEvent (geometricSchedule J) (fun ω => secondBoxCores (F ω) (B ω) R) i M ∪
      hullEvent (geometricSchedule J) (fun ω => (F ω).image (fun j => ball j 6)) i M := by
    ext ω
    constructor
    · rintro ⟨I,hI,near,large⟩
      rcases Finset.mem_union.mp hI with hI | hI
      · exact Or.inl ⟨I,hI,near,large⟩
      · exact Or.inr ⟨I,hI,near,large⟩
    · rintro (⟨I,hI,near,large⟩ | ⟨I,hI,near,large⟩)
      · exact ⟨I,Finset.mem_union_left _ hI,near,large⟩
      · exact ⟨I,Finset.mem_union_right _ hI,near,large⟩
  rw [eq]
  refine (measure_union_le ..).trans ((add_le_add (secondBox_hull_law_of_marks p R (mark_law_of_box_bound boxes) recent i M hm)
    (dimer_window_law_of_box_bound boxes le_rfl i M hm)).trans_eq ?_)
  have pos : 0<M := by linarith
  rw [← ENNReal.ofReal_add (by positivity [Real.rpow_nonneg pos.le (-1)])
    (by positivity [Real.rpow_nonneg pos.le (-1)])]
  congr 1
  ring

theorem secondProposal_hull_law {J Δ ν C d : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (p R : ℕ) (hd : d ≤ secondBoxGap ν C (secondBoxHullRate R) p) (i : Fin L) (M : ℝ) (hm : 1≤M) :
    let F := failedMask J Δ (firstGap ν C) L
    let B := secondBoxMask J Δ d L p
    let H := fun ω => secondProposalFootprints (F ω) (B ω) R
    law (hullEvent (geometricSchedule J) H i M) ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) := by
  apply secondProposal_hull_law_of_box_bounds (firstBoxBound_of_lla lla hν) p R _ i M hm
  intro A
  exact (measure_mono (secondBoxFailures_mono J Δ hd L p A)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos R) (secondBoxHullRate_le_one R) L p A)

end BoundedMBL
