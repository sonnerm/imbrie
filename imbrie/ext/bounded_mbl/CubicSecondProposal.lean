import imbrie.ext.bounded_mbl.CanonicalSecondProposal
import imbrie.ext.bounded_mbl.CubicSchedule
import imbrie.ext.bounded_mbl.DressedSecondExterior
import imbrie.ext.bounded_mbl.DressedSecondFields
import imbrie.ext.bounded_mbl.SecondSmallBoxes
import imbrie.ext.bounded_mbl.SecondProposalCores

/-! # The cubic second transition in the physical induction class -/

open MBL Matrix MeasureTheory MBL.Imbrie NormedSpace
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass Interaction
variable {L : ℕ}

def secondThreshold (ν C : ℝ) := min (firstGap ν C) (secondBoxGap ν C (secondBoxHullRate 28) 27)

private theorem frame_comp (V U : Frame L) (X : Op L) :
    inEigenbasis (V*U) X=inEigenbasis V (inEigenbasis U X) := by simp [inEigenbasis,mul_assoc]

/-- A radius-eleven source reads a physical test in a clipped radius-28
window. The fused cores include that window and the old guarded components. -/
theorem second_reserved_supports (J Δ g h : ℝ) (ω : Disorder) (hd : h ≤ g) :
    let F := failedMask J Δ g L ω
    let N := secondBoxMask J Δ h L 27 ω
    let B := secondRejected (secondSource F J Δ g ω) J Δ h ω 11
    let C := (islandReserved F J Δ ω).append B
    ∀ j, C.term j ≠ 0 → ∃ I ∈ secondBoxCores F N 28, C.region j ⊆ I := by
  classical
  intro F N B C j nz
  cases j with
  | inl j =>
    have mem : j ∈ F \ isolatedDimers F := by
      by_contra no
      apply nz
      change inEigenbasis _ ((reservedPairs J (F \ isolatedDimers F)).term j)=0
      simp only [reservedPairs,no,ite_false,inEigenbasis,mul_zero,zero_mul]
    obtain ⟨P,hP,sub⟩ := remaining_pair_paid F (fun k hk => (Finset.mem_filter.mp hk).2.1) j mem
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨I,hi,cover⟩ := secondBoxCore_covers_old F N 28 b (Finset.mem_filter.mp hb).2.1
    exact ⟨I,hi,sub.trans cover⟩
  | inr j =>
    by_cases hL : 3 ≤ L
    swap
    · exact (nz (secondRejected_small_zero hd (by omega) F ω j)).elim
    have failed : ¬secondPass J Δ h ω 11 j := by
      intro pass
      apply nz
      change B.term j=0
      simp [B,secondRejected,Interaction.select,pass]
    have mem : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,failed⟩
    exact secondBoxCore_covers F N hL (by decide : 2 ≤ 28) (by decide : 11 ≤ 28) mem

private theorem reserved_inside {J Δ g h : ℝ} (le : h≤g) (ω : Disorder) :
    let F := failedMask J Δ g L ω
    let B := secondBoxMask J Δ h L 27 ω
    let K := islandReserved F J Δ ω
    let V := secondRejected (secondSource F J Δ g ω) J Δ h ω 11
    ∀ I, (K.append V).bySupport.term I≠0 → ∃ P ∈ secondBoxCores F B 28, I⊆P := by
  classical
  intro F B K V I nz
  obtain ⟨z,eq,nt⟩ := bySupport_witness (K.append V) I nz
  obtain ⟨P,hP,sub⟩ := second_reserved_supports J Δ g h ω le z nt
  exact ⟨P,hP,eq ▸ sub⟩

/-- Two consecutive physical proposals, with a sharp bare base, a quadratic
first scale and a cubic second scale. Every surviving linear or quadratic
source is contained in a paid interval of at least three sites. -/
theorem canonical_cubic_proposal_of_box_bounds (g h : ℝ) (gp : 0<g) (hp : 0<h) (le : h≤g) :
    ∃ j k₁ k₂ : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g →
      (∀ L S, law (secondBoxFailures J Δ h L 27 S) ≤ (ENNReal.ofReal (secondBoxHullRate 28))^S.card) → ∀ L,
      let p := cubicSchedule J k₁ k₂
      let x₀ := cubicBase J Δ k₁ k₂ L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        let v := canonicalSecondProposal x g h k₂
        x.Regular (k₁*|J|^2) ∧ (∀ ω, paidHulls (x.layers ω)=firstFootprints (failedMask J Δ g L ω)) ∧
          ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v := by
  classical
  obtain ⟨j₁,k₁,hj₁,hk₁,first⟩ := cubic_first_proposal g gp
  obtain ⟨j₂,k₂,hj₂,hk₂,run⟩ := canonical_physical_second gp hp
  obtain ⟨j₃,hj₃,fields⟩ := second_fields gp
  have budget : 0<secondSpinBudget := by unfold secondSpinBudget; positivity
  refine ⟨min (min j₁ j₂) (min j₃ (min 1 (secondSpinBudget/k₂))),k₁,k₂,
    lt_min (lt_min hj₁ hj₂) (lt_min hj₃ (lt_min zero_lt_one (by positivity))),hk₁,hk₂,?_⟩
  intro J Δ sm boxes recent L p x₀
  have left := sm.trans (min_le_left ..)
  have right := sm.trans (min_le_right ..)
  have cut := right.trans (min_le_right ..)
  have bound : k₂*|J|^2 ≤ secondSpinBudget := by
    have sq : |J|^2≤|J| := by nlinarith only [mul_le_mul_of_nonneg_left (cut.trans (min_le_left ..)) (abs_nonneg J)]
    nlinarith only [mul_le_mul_of_nonneg_left sq hk₂.le,(le_div_iff₀ hk₂).mp (cut.trans (min_le_right ..))]
  obtain ⟨u,a,b,c,s,rx,hist,frame,diag₁⟩ := first k₂ J Δ (left.trans (min_le_left ..)) boxes L
  refine ⟨u,a,b,c,s,?_⟩
  intro x
  let F := failedMask J Δ g L
  let M := secondBoxMask J Δ h L 27
  let S := fun ω => dimerFrame (F ω) J Δ ω
  let Q := fun ω => secondSource (F ω) J Δ g ω
  let D := fun ω => ((islandDiagonal (F ω) J Δ ω).append (Q ω).diagPart).bySupport
  let K := fun ω => ((islandReserved (F ω) J Δ ω).append (secondRejected (Q ω) J Δ h ω 11)).bySupport
  let A := fun ω => secondGenerator (F ω) J Δ g h ω
  let U := fun ω => secondFrame (F ω) J Δ g h ω
  let R := fun ω => secondCubicError (F ω) J Δ g h ω
  have all := run J Δ (left.trans (min_le_right ..)) L
  let G := fun ω => (S ω)⁻¹*(U ω*S ω)
  let v : Proposal L := {
    G := G, S := S, middle := fun ω => inEigenbasis (G ω) (inEigenbasis (x.U ω) (hamiltonian J Δ L ω)),
    spill := fun ω => (R ω).total, bulk := fun _ => zeroR L, feedback := R, D := D, C := K,
    cores := fun ω => secondBoxCores (F ω) (M ω) 28,
    footprints := fun ω => secondProposalFootprints (F ω) (M ω) 28,
    repairs := fun ω => dimerRepairs (F ω) J Δ ω, bulkCost := 0, feedbackCost := k₂*|J|^3, tailCost := 1/4 }
  let H := fun ω => paidHulls (v.history x ω)
  have hist₂ (ω) : H ω=v.footprints ω ∪ firstFootprints (F ω) := by
    change v.footprints ω ∪ paidHulls (x.layers ω)=_; rw [hist]
  have gate (ω) : S ω*(G ω*x.U ω)=U ω*(S ω*x.U ω) := by simp [G,← mul_assoc]
  have energy (ω) (d : Config L) : ((v.D ω).total d d).re=secondInstalledEnergy J Δ g ω d := by
    simp [v,D,secondInstalledEnergy,Q,F,bySupport_total,append_total]
  change x.Regular _ ∧ _ ∧ ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v
  refine ⟨rx,hist,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [x.form] with ω eq
    rw [← eq]; simp [v,zeroR,total]
  · exact .of_forall fun _ => ⟨fun _ nz => (nz rfl).elim,fun i => by simp [v,zeroR,weight]⟩
  · refine .of_forall fun ω => ?_
    change inEigenbasis (S ω) (inEigenbasis (G ω) (inEigenbasis (x.U ω) _))=_
    rw [← frame_comp,← frame_comp,show S ω*G ω*x.U ω=U ω*(S ω*x.U ω) by rw [mul_assoc,gate],
      (frame ω).1,hamiltonian_eq_boxHam]
    simpa only [v,D,K,Q,S,F,bySupport_total,append_total] using (all ω).2.1
  · refine .of_forall fun ω => ?_
    have ds := islandDiagonal_local (F ω) J Δ ω
    have qs := (Q ω).part_intervals (intervals_of_balls id (fun _ => 11) (fun _ => rfl))
    refine ⟨grouped_diag ?_,grouped_intervals (intervals_append ds.2.1 qs.1)⟩
    rintro (j|j)
    · exact ds.1 j
    · exact (Q ω).diagPart_real j
  · exact .of_forall fun ω => reserved_inside le ω
  · exact .of_forall fun ω => secondBoxCore_geometry (F ω) (M ω) 28
  · have f := fields J Δ (right.trans (min_le_left ..)) L H
      (fun ω => hist₂ ω ▸ Finset.subset_union_right) (fun i => by
        simp_rw [hist₂]; exact measurable_secondProposal_masks J Δ g h 27 (fun f m =>
          ∀ I∈secondProposalFootprints f m 28 ∪ firstFootprints f, ¬NearHull i I))
    refine ⟨fun d => by simpa only [energy] using f.measurable d,f.clear_measurable,?_⟩
    intro i d ω y z; dsimp only; intro hy hz
    have old (w : Disorder) : (x.D w).total=boxHam 0 Δ w 0 L := diag₁ w
    rw [energy,energy,old,old]; exact f.secant i d ω y z hy hz
  · exact .of_forall fun ω => secondProposal_dimer_layer (F ω) (M ω) 28 (G ω) J Δ ω _
  · exact .of_forall fun ω => by simp [v,zeroR,total,inEigenbasis]
  · exact .of_forall fun ω => (all ω).2.2
  · change 0+k₂*|J|^3≤p.strength 2
    rw [zero_add,cubicSchedule_two]
  · exact fun _ => Finset.subset_union_left
  · intro i t ht
    change law (hullEvent (geometricSchedule J) (fun ω => secondProposalFootprints (F ω) (M ω) 28) i t) ≤
      ENNReal.ofReal ((1/2:ℝ)^2*t^(-(1:ℝ)))
    rw [show (1/2:ℝ)^2=1/4 by norm_num]
    exact secondProposal_hull_law_of_box_bounds boxes 27 28 (recent L) i t ht
  · norm_num [v,p,cubicSchedule,quadraticSchedule,geometricSchedule]
  · norm_num [p,cubicSchedule,quadraticSchedule,geometricSchedule]
  · refine .of_forall fun ω i d r clear => ?_
    have clear' : ClearAt (v.footprints ω) i r := fun I hI => clear I (Finset.mem_union_left _ hI)
    have e := dressed_second_exterior_increment (F ω) J Δ ω (fieldGenerator J Δ g ω) (x.U ω)
      (by rw [(frame ω).1]; rfl) (fieldGenerator_skew ..)
      (intervals_of_balls id (fun _ => 5) (fun _ => rfl)) (frame ω).2 (A ω) (U ω) rfl (secondGenerator_skew ..)
      (secondGenerator_intervals (F ω) J Δ g h ω) (fun i => ((all ω).1 i).trans bound) i d r (clearAt_dressedFootprints_of_secondProposal clear')
    change Real.exp (1*r)*increment (x.U ω) (S ω*(G ω*x.U ω)) i d r≤1/4
    rw [one_mul,gate]; exact e

theorem cubic_second_proposals_of_box_bounds (g h : ℝ) (gp : 0<g) (hp : 0<h) (le : h≤g) :
    ∃ j k₁ k₂ : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g →
      (∀ L S, law (secondBoxFailures J Δ h L 27 S) ≤ (ENNReal.ofReal (secondBoxHullRate 28))^S.card) → ∀ L,
      let p := cubicSchedule J k₁ k₂
      let x₀ := cubicBase J Δ k₁ k₂ L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k₁*|J|^2) ∧ ∃ (v : Proposal L),
          ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v ∧
          v.bulkCost+v.feedbackCost=k₂*|J|^3 ∧
          ∀ ω, let F := failedMask J Δ g L ω
            v.S ω=dimerFrame F J Δ ω ∧ v.cores ω=secondBoxCores F (secondBoxMask J Δ h L 27 ω) 28 := by
  obtain ⟨j,k₁,k₂,hj,hk₁,hk₂,run⟩ := canonical_cubic_proposal_of_box_bounds g h gp hp le
  refine ⟨j,k₁,k₂,hj,hk₁,hk₂,?_⟩
  intro J Δ sm boxes recent L p x₀
  obtain ⟨u,a,b,c,s,reg,_,av,bv,cv,sv⟩ := run J Δ sm boxes recent L
  exact ⟨u,a,b,c,s,reg,_,av,bv,cv,sv,zero_add _,fun _ => ⟨rfl,rfl⟩⟩

theorem cubic_second_proposals (ν C : ℝ) (hν : 0<ν) :
    ∃ j k₁ k₂ : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C → ∀ L,
      let p := cubicSchedule J k₁ k₂
      let x₀ := cubicBase J Δ k₁ k₂ L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k₁*|J|^2) ∧ ∃ (v : Proposal L),
          ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v ∧
          v.bulkCost+v.feedbackCost=k₂*|J|^3 ∧
          ∀ ω, let F := failedMask J Δ (firstGap ν C) L ω
            v.S ω=dimerFrame F J Δ ω ∧ v.cores ω=secondBoxCores F (secondBoxMask J Δ (secondThreshold ν C) L 27 ω) 28 := by
  let g := firstGap ν C
  let h := secondThreshold ν C
  have gp : 0<g := firstGap_pos ..
  have hp : 0<h := lt_min gp (secondBoxGap_pos ν C (secondBoxHullRate_pos 28) 27)
  obtain ⟨j,k₁,k₂,hj,hk₁,hk₂,run⟩ := cubic_second_proposals_of_box_bounds g h gp hp (min_le_left ..)
  refine ⟨j,k₁,k₂,hj,hk₁,hk₂,?_⟩
  intro J Δ sm lla L
  apply run J Δ sm (firstBoxBound_of_lla lla hν) _ L
  intro n S
  exact (measure_mono (secondBoxFailures_mono J Δ (min_le_right .. : h≤_) n 27 S)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos 28) (secondBoxHullRate_le_one 28) n 27 S)

end BoundedMBL
