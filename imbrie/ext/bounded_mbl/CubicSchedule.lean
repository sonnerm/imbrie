import imbrie.ext.bounded_mbl.DressedSecondStep

/-! # A schedule with quadratic and cubic first and second allowances -/

open MBL Matrix MeasureTheory MBL.Imbrie Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass

/-- The first two strength caps use independent, hopping-independent
coefficients. At every subsequent index the cubic cap halves. -/
def cubicSchedule (J k₁ k₂ : ℝ) : Schedule :=
  let p := quadraticSchedule J (2*k₂*|J|)
  { p with
    strength := fun n => if n=1 then k₁*|J|^2 else p.strength n
    decay := by
      apply p.decay.congr'
      filter_upwards [eventually_ge_atTop 2] with n h
      change (n:ℝ)*p.strength n=n*(if n=1 then _ else p.strength n)
      rw [ite_eq_right (by omega)] }

theorem cubicSchedule_two (J k₁ k₂ : ℝ) : (cubicSchedule J k₁ k₂).strength 2=k₂*|J|^3 := by
  change 2*k₂*|J| * |J|^2*(1/2)^1=k₂*|J|^3
  ring

def cubicBase (J Δ k₁ k₂ : ℝ) (L : ℕ) : ScaleClass J Δ (cubicSchedule J k₁ k₂) L 0 :=
  let x := sharpBase J Δ (2*k₂*|J|) L
  { x with remainder := x.remainder }

theorem cubic_first_proposal (g : ℝ) (hg : 0<g) :
    ∃ j k₁ : ℝ, 0<j ∧ 0<k₁ ∧ ∀ k₂ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g → ∀ L,
      let p := cubicSchedule J k₁ k₂
      let x₀ := cubicBase J Δ k₁ k₂ L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k₁*|J|^2) ∧
        (∀ ω, paidHulls (x.layers ω)=firstFootprints (failedMask J Δ g L ω)) ∧
        (∀ ω, x.U ω=sweepUnitary J Δ g ω ∧ (fieldGenerator (L := L) J Δ g ω).Bounded 4 spinBudget) ∧
        (∀ ω, (x.D ω).total=boxHam 0 Δ ω 0 L) := by
  obtain ⟨j,k,hj,hk,run⟩ := regular_first_sweep_proposal_of_box_bound g hg
  refine ⟨j,k,hj,hk,?_⟩
  intro k₂ J Δ sm boxes L p x₀
  obtain ⟨u,_,paid,_,_,fixed,_,size,fb,a₀,b₀,c₀,s₀,reg,gen⟩ := run J Δ sm boxes L
  have a : ChargedElimination x₀ u := by
    refine ⟨?_,a₀.bulk⟩
    filter_upwards [a₀.rotate,x₀.form,(base J Δ _ (geometric_starts J) L).form] with ω old new eq
    rw [← new]; change inEigenbasis (u.G ω) (inEigenbasis (1 : Frame L) _) = _
    rw [← eq] at old; exact old
  have b : InternalRepair x₀ u := ⟨b₀.rotate,b₀.diagonal,b₀.reserved,b₀.geometry,b₀.field_increment,b₀.shells⟩
  have c : RangeBudget p 0 u := ⟨c₀.account,c₀.feedback,by
    change u.bulkCost+u.feedbackCost≤k*|J|^2
    rw [size,fb,add_zero]⟩
  have s : SelectedCoreControl x₀ u := ⟨s₀.contained,s₀.hulls,s₀.allowance,s₀.risk,s₀.exterior_increment⟩
  refine ⟨u,a,b,c,s,?_⟩
  intro x
  refine ⟨step_regular _ _ a b c s ⟨reg.costs,reg.reserved,reg.cores,reg.layer⟩ HistoryMeasurable.nil,?_,?_,?_⟩
  · intro ω; simp [x,step,Proposal.history,Proposal.layer,x₀,cubicBase,sharpBase,base,paidHulls,paid]
  · intro ω; refine ⟨?_,(gen ω).2⟩
    change u.S ω*(u.G ω*1)=_; rw [(fixed ω).1,one_mul,mul_one,(gen ω).1]
  · intro ω; change (u.D ω).total=_
    rw [(fixed ω).2.2,Interaction.bySupport_total]; rfl

end BoundedMBL
