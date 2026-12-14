import imbrie.ext.bounded_mbl.CubicSecondProposal
import imbrie.ext.bounded_mbl.RegularSecondError

/-! # Two consecutive physical transitions with regular outgoing data -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass

/-- The same canonical proposal witnesses the second transition, its
response budget, and the regularity of its scale-two output. -/
def TwoRegularScales (J Δ g h k₁ k₂ q : ℝ) (L : ℕ) : Prop :=
  let p := cubicSchedule J k₁ k₂
  let x₀ := cubicBase J Δ k₁ k₂ L
  ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
      (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
    let x := step x₀ u a b c s
    let v := canonicalSecondProposal x g h k₂
    x.Regular (k₁*|J|^2) ∧
      ∃ (a₂ : ChargedElimination x v) (b₂ : InternalRepair x v)
        (c₂ : RangeBudget p 1 v) (s₂ : SelectedCoreControl x v),
        ResponseBudget x v (q*|J|^2) ∧ (step x v a₂ b₂ c₂ s₂).Regular (q*|J|^2) ∧
        v.bulkCost+v.feedbackCost=k₂*|J|^3

theorem regular_cubic_second_of_box_bounds (g h : ℝ) (gp : 0<g) (hp : 0<h) (le : h≤g) :
    ∃ j k₁ k₂ q : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ 0<q ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g →
      (∀ L S, law (secondBoxFailures J Δ h L 27 S) ≤ (ENNReal.ofReal (secondBoxHullRate 28))^S.card) →
      ∀ L, TwoRegularScales J Δ g h k₁ k₂ q L := by
  obtain ⟨j,k₁,k₂,hj,hk₁,hk₂,run⟩ := canonical_cubic_proposal_of_box_bounds g h gp hp le
  obtain ⟨j',q,hj',hq,reg⟩ := second_error_regular gp hp le
  refine ⟨min j j',k₁,k₂,q,lt_min hj hj',hk₁,hk₂,hq,?_⟩
  intro J Δ sm boxes law₂ L
  let p := cubicSchedule J k₁ k₂
  let x₀ := cubicBase J Δ k₁ k₂ L
  obtain ⟨u,a,b,c,s,rx,hist,a₂,b₂,c₂,s₂⟩ := run J Δ (sm.trans (min_le_left ..)) boxes law₂ L
  let x := step x₀ u a b c s
  let v := canonicalSecondProposal x g h k₂
  let F := failedMask J Δ g L
  let M := secondBoxMask J Δ h L 27
  let H := fun ω => paidHulls (v.history x ω)
  have old (ω) : firstFootprints (F ω)⊆H ω := by
    change _ ⊆ v.footprints ω ∪ paidHulls (x.layers ω)
    rw [show paidHulls (x.layers ω)=firstFootprints (F ω) from hist ω]
    exact Finset.subset_union_right
  have paid (ω) : secondBoxCores (F ω) (M ω) 28 ⊆ H ω := fun _ hI =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hI)
  obtain ⟨er,cr⟩ := reg J Δ (sm.trans (min_le_right ..)) L H old paid
  have response : ResponseBudget x v (q*|J|^2) := by
    exact ⟨⟨0,q*|J|^2,by simp,RemainderResponse.const _ _ _ le_rfl,er⟩,cr,
      fun Z => measurable_secondProposal_masks J Δ g h 27 (fun f m => secondBoxCores f m 28=Z),
      secondProposal_layer_measurable J Δ g h 27 28 _ (secondBulkFrame_measurable J Δ g h)⟩
  exact ⟨u,a,b,c,s,rx,a₂,b₂,c₂,s₂,response,step_regular x v a₂ b₂ c₂ s₂ response rx.history,zero_add _⟩

/-- For any LLA exponent and constant, a single positive interval of hopping
strengths and a single set of coefficients work for all box lengths and all
Ising couplings satisfying that LLA. The scale-two remainder is cubic at
weight one and its resampling budget is quadratic. -/
theorem regular_cubic_second (ν C : ℝ) (hν : 0<ν) :
    ∃ j k₁ k₂ q : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ 0<q ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C →
      ∀ L, TwoRegularScales J Δ (firstGap ν C) (secondThreshold ν C) k₁ k₂ q L := by
  let g := firstGap ν C
  let h := secondThreshold ν C
  have gp : 0<g := firstGap_pos ..
  have hp : 0<h := lt_min gp (secondBoxGap_pos ν C (secondBoxHullRate_pos 28) 27)
  obtain ⟨j,k₁,k₂,q,hj,hk₁,hk₂,hq,run⟩ := regular_cubic_second_of_box_bounds g h gp hp (min_le_left ..)
  refine ⟨j,k₁,k₂,q,hj,hk₁,hk₂,hq,?_⟩
  intro J Δ sm lla
  apply run J Δ sm (firstBoxBound_of_lla lla hν)
  intro L S
  exact (measure_mono (secondBoxFailures_mono J Δ (min_le_right .. : h≤_) L 27 S)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos 28) (secondBoxHullRate_le_one 28) L 27 S)

end BoundedMBL
