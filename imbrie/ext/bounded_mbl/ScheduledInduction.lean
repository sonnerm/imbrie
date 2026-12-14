import imbrie.ext.bounded_mbl.RegularCubicSecond

/-! # Scheduled induction with separate clear-field response bounds -/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

namespace Multiscale

/-- The transition from `k` to `k+1` uses `boxRadius k` and `gap k`.
The response slopes belong to the state at their own index. -/
structure InductionSchedule extends Schedule where
  boxRadius : ℕ → ℕ
  gap : ℕ → ℝ
  remainderSlope : ℕ → ℝ
  reservedSlope : ℕ → ℝ

/-- The full size, and number of disjointness residue classes, of a test
window. The physical window can be clipped at the chain ends. -/
def InductionSchedule.boxSize (p : InductionSchedule) (k : ℕ) : ℕ :=
  2*p.boxRadius k+3

/-- The box test at a scheduled index inherits a joint law from the
per-box LLA budget, including clipped boxes and overlapping test windows. -/
theorem InductionSchedule.boxFailureLaw (p : InductionSchedule) {J Δ ν C : ℝ}
    (lla : LLA J Δ ν C) (k L : ℕ) (S : Finset ℕ) (hg : 0 < p.gap k)
    {q : ℝ≥0∞} (hq : q≤1)
    (budget : ∀ m ≤ p.boxSize k, ENNReal.ofReal ((p.gap k)^ν*C^m) ≤ q^(p.boxSize k)) :
    law (secondBoxFailures J Δ (p.gap k) L (p.boxRadius k) S) ≤ q^S.card :=
  lla.law_secondBoxFailures_le hg hq L (p.boxRadius k) S budget

end Multiscale

namespace ScaleClass
open Multiscale
variable {J Δ : ℝ} {p : Schedule} {L k : ℕ}

structure SplitRegular (x : ScaleClass J Δ p L k) (r c : ℝ) : Prop where
  remainder : RemainderResponse (fun ω => paidHulls (x.layers ω)) x.R (p.μ k) r
  reserved : RemainderResponse (fun ω => paidHulls (x.layers ω)) x.C (p.μ k) c
  cores : ∀ F, MeasurableSet {ω | x.cores ω=F}
  history : HistoryMeasurable x.layers

theorem Regular.split {x : ScaleClass J Δ p L k} {q : ℝ} (h : x.Regular q) : x.SplitRegular q q :=
  ⟨h.remainder,h.reserved,h.cores,h.history⟩

theorem SplitRegular.weaken {x : ScaleClass J Δ p L k} {r c q : ℝ}
    (h : x.SplitRegular r c) (hr : r≤q) (hc : c≤q) : x.Regular q :=
  ⟨h.remainder.weaken hr,h.reserved.weaken hc,h.cores,h.history⟩

/-- Installing the remainder's diagonal charges the remainder slope to
the field allowance. The reserved terms stay in the paid cores. -/
theorem SplitRegular.installed_fields {x : ScaleClass J Δ p L k} {r c : ℝ}
    (h : x.SplitRegular r c) :
    FieldControl Δ (fun ω => paidHulls (x.layers ω))
      (fun ω s => ((x.D ω).total s s).re+((x.R ω).total s s).re) (p.allowance k+r) :=
  x.fields.trans (h.remainder.install_diagonal (p.floor_pos.le.trans (p.floor_le k))
    _ x.fields.measurable x.fields.clear_measurable) (fun _ => le_rfl) le_rfl

structure SplitResponseBudget (x : ScaleClass J Δ p L k) (v : Proposal L) (r c : ℝ) : Prop where
  costs : ∃ a b : ℝ, a+b ≤ r ∧
    RemainderResponse (fun ω => paidHulls (v.history x ω)) v.bulk (p.μ (k+1)) a ∧
    RemainderResponse (fun ω => paidHulls (v.history x ω)) v.feedback (p.μ (k+1)) b
  reserved : RemainderResponse (fun ω => paidHulls (v.history x ω)) v.C (p.μ (k+1)) c
  cores : ∀ F, MeasurableSet {ω | v.cores ω=F}
  layer : LayerMeasurable v.layer

theorem SplitResponseBudget.weaken {x : ScaleClass J Δ p L k} {v : Proposal L} {r c q : ℝ}
    (h : SplitResponseBudget x v r c) (hr : r≤q) (hc : c≤q) : ResponseBudget x v q := by
  obtain ⟨a,b,fits,bulk,feedback⟩ := h.costs
  exact ⟨⟨a,b,fits.trans hr,bulk,feedback⟩,h.reserved.weaken hc,h.cores,h.layer⟩

/-- All estimates refer to the same proposal. In particular the feedback
budget includes the action of the repair gate on the whole bulk error. -/
structure ScheduledStep (p : InductionSchedule) (x : ScaleClass J Δ p.toSchedule L k)
    (v : Proposal L) : Prop where
  elimination : ChargedElimination x v
  repair : InternalRepair x v
  range : RangeBudget p.toSchedule k v
  cores : SelectedCoreControl x v
  response : SplitResponseBudget x v (p.remainderSlope (k+1)) (p.reservedSlope (k+1))

def ScheduledStep.output {p : InductionSchedule} {x : ScaleClass J Δ p.toSchedule L k}
    {v : Proposal L} (h : ScheduledStep p x v) : ScaleClass J Δ p.toSchedule L (k+1) :=
  step x v h.elimination h.repair h.range h.cores

theorem ScheduledStep.output_regular {p : InductionSchedule} {x : ScaleClass J Δ p.toSchedule L k}
    {v : Proposal L} (h : ScheduledStep p x v) (past : HistoryMeasurable x.layers) :
    h.output.SplitRegular (p.remainderSlope (k+1)) (p.reservedSlope (k+1)) := by
  obtain ⟨_,_,fits,bulk,feedback⟩ := h.response.costs
  exact ⟨bulk.append feedback fits,h.response.reserved,h.response.cores,.cons h.response.layer past⟩

/-- The physical proposal is needed at every scale strictly before the
stopping index, where the incoming state already has both response bounds. -/
def ScheduledClosure (J Δ : ℝ) (p : InductionSchedule) : Prop :=
  ∀ L k (x : ScaleClass J Δ p.toSchedule L k), k < p.stop L →
    x.SplitRegular (p.remainderSlope k) (p.reservedSlope k) →
    ∃ v : Proposal L, ScheduledStep p x v

theorem scheduled_run_to_stop {p : InductionSchedule} (start : p.toSchedule.Starts J)
    (hr : 0≤p.remainderSlope 0) (hc : 0≤p.reservedSlope 0)
    (advance : ScheduledClosure J Δ p) (L k : ℕ) (hk : k≤p.stop L) :
    ∃ x : ScaleClass J Δ p.toSchedule L k, x.SplitRegular (p.remainderSlope k) (p.reservedSlope k) := by
  induction k with
  | zero =>
    exact ⟨base J Δ p.toSchedule start L,(base_regular J Δ p.toSchedule start L hr).remainder,
      (base_regular J Δ p.toSchedule start L hc).reserved,
      (base_regular J Δ p.toSchedule start L hr).cores,HistoryMeasurable.nil⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨v,hv⟩ := advance L k x hk hx
    exact ⟨hv.output,hv.output_regular hx.history⟩

theorem localized_of_scheduled_closure {p : InductionSchedule} (start : p.toSchedule.Starts J)
    (hr : 0≤p.remainderSlope 0) (hc : 0≤p.reservedSlope 0) (advance : ScheduledClosure J Δ p) :
    IsPLAIOMLocalized law (hamiltonian J Δ) p.β :=
  localized_of_stopped fun L => (scheduled_run_to_stop start hr hc advance L (p.stop L) le_rfl).choose

/-- A positive hopping interval and schedules with physical closure at
every pre-stopping index suffice for the approximate localization target. -/
theorem paStatement_of_scheduled_closure
    (h : ∀ Δ ν C : ℝ, 0<ν → ∃ J₀ : ℝ, 0<J₀ ∧ ∀ J : ℝ, |J|≤J₀ → LLA J Δ ν C →
      ∃ p : InductionSchedule, p.toSchedule.Starts J ∧ 0≤p.remainderSlope 0 ∧
        0≤p.reservedSlope 0 ∧ ScheduledClosure J Δ p) : PAStatement := by
  intro Δ ν C hν
  obtain ⟨J₀,hJ₀,build⟩ := h Δ ν C hν
  refine ⟨J₀,hJ₀,fun J small lla => ?_⟩
  obtain ⟨p,start,hr,hc,advance⟩ := build J small lla
  exact ⟨p.β,localized_of_scheduled_closure start hr hc advance⟩

end ScaleClass

open Multiscale ScaleClass

/-- The independently estimated slope of the rejected quadratic rows. -/
def secondReservedSlope (J g : ℝ) := 4*Real.exp 23*quadraticRowSlope g*|J|^2

/-- The data for the checked physical transitions, with the actual radius
and threshold of the scale-one test. -/
def cubicInductionSchedule (J g h k₁ k₂ q : ℝ) : InductionSchedule where
  toSchedule := cubicSchedule J k₁ k₂
  boxRadius k := if k=1 then 27 else k
  gap k := if k=0 then g else h
  remainderSlope
    | 0 => 0
    | 1 => k₁*|J|^2
    | 2 => q*|J|^2
    | _ => 0
  reservedSlope
    | 0 => 0
    | 1 => k₁*|J|^2
    | 2 => secondReservedSlope J g
    | _ => 0

/-- The canonical second proposal fits the scheduled step with its genuine
cubic cost and the two response bounds on its output. -/
def TwoScheduledRegularScales (J Δ g h k₁ k₂ q : ℝ) (L : ℕ) : Prop :=
  let p := cubicInductionSchedule J g h k₁ k₂ q
  let x₀ := cubicBase J Δ k₁ k₂ L
  ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
      (c : RangeBudget p.toSchedule 0 u) (s : SelectedCoreControl x₀ u),
    let x := step x₀ u a b c s
    let v := canonicalSecondProposal x g (p.gap 1) k₂
    x.SplitRegular (p.remainderSlope 1) (p.reservedSlope 1) ∧
      ∃ hstep : ScheduledStep p x v,
        hstep.output.SplitRegular (p.remainderSlope 2) (p.reservedSlope 2) ∧
        v.bulkCost+v.feedbackCost=p.strength 2

theorem regular_cubic_second_scheduled_of_box_bounds (g h : ℝ) (gp : 0<g) (hp : 0<h) (le : h≤g) :
    ∃ j k₁ k₂ q : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ 0<q ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g →
      (∀ L S, law (secondBoxFailures J Δ h L 27 S) ≤ (ENNReal.ofReal (secondBoxHullRate 28))^S.card) →
      ∀ L, TwoScheduledRegularScales J Δ g h k₁ k₂ q L := by
  obtain ⟨j,k₁,k₂,hj,hk₁,hk₂,run⟩ := canonical_cubic_proposal_of_box_bounds g h gp hp le
  obtain ⟨j',q,hj',hq,reg⟩ := second_error_regular gp hp le
  refine ⟨min j (min j' (g/1056)),k₁,k₂,q,lt_min hj (lt_min hj' (by positivity)),hk₁,hk₂,hq,?_⟩
  intro J Δ sm boxes law₂ L
  let p := cubicInductionSchedule J g h k₁ k₂ q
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
  have cut : 1056*|J|≤g := by
    have sc := (sm.trans (min_le_right ..)).trans (min_le_right ..)
    linarith
  obtain ⟨er,_⟩ := reg J Δ ((sm.trans (min_le_right ..)).trans (min_le_left ..)) L H old paid
  obtain ⟨_,rejected⟩ := selected_second_response gp cut le (by norm_num : (0:ℝ)≤1) H old paid
  have cr : RemainderResponse H v.C 1 (secondReservedSlope J g) := by
    apply RemainderResponse.bySupport
    apply (secondReserved_response J Δ g 1 H old).append rejected
    simp [secondReservedSlope]
  have response : SplitResponseBudget x v (p.remainderSlope 2) (p.reservedSlope 2) :=
    ⟨⟨0,q*|J|^2,by simp [p,cubicInductionSchedule],RemainderResponse.const _ _ _ le_rfl,er⟩,cr,
      fun Z => measurable_secondProposal_masks J Δ g h 27 (fun f m => secondBoxCores f m 28=Z),
      secondProposal_layer_measurable J Δ g h 27 28 _ (secondBulkFrame_measurable J Δ g h)⟩
  have hstep : ScheduledStep p x v := ⟨a₂,b₂,c₂,s₂,response⟩
  refine ⟨u,a,b,c,s,rx.split,hstep,hstep.output_regular rx.history,?_⟩
  exact (zero_add _).trans (cubicSchedule_two J k₁ k₂).symm

theorem regular_cubic_second_scheduled (ν C : ℝ) (hν : 0<ν) :
    ∃ j k₁ k₂ q : ℝ, 0<j ∧ 0<k₁ ∧ 0<k₂ ∧ 0<q ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C →
      ∀ L, TwoScheduledRegularScales J Δ (firstGap ν C) (secondThreshold ν C) k₁ k₂ q L := by
  let g := firstGap ν C
  let h := secondThreshold ν C
  have gp : 0<g := firstGap_pos ..
  have hp : 0<h := lt_min gp (secondBoxGap_pos ν C (secondBoxHullRate_pos 28) 27)
  obtain ⟨j,k₁,k₂,q,hj,hk₁,hk₂,hq,run⟩ := regular_cubic_second_scheduled_of_box_bounds g h gp hp (min_le_left ..)
  refine ⟨j,k₁,k₂,q,hj,hk₁,hk₂,hq,?_⟩
  intro J Δ sm lla
  apply run J Δ sm (firstBoxBound_of_lla lla hν)
  intro L S
  exact (measure_mono (secondBoxFailures_mono J Δ (min_le_right .. : h≤_) L 27 S)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos 28) (secondBoxHullRate_le_one 28) L 27 S)

/-- A single legacy response bound can be recovered by taking the larger
of the two outgoing coefficients. The witness uses the same rotations. -/
theorem TwoScheduledRegularScales.toTwoRegularScales {J Δ g h k₁ k₂ q : ℝ} {L : ℕ}
    (hsc : TwoScheduledRegularScales J Δ g h k₁ k₂ q L) :
    TwoRegularScales J Δ g h k₁ k₂ (max q (4*Real.exp 23*quadraticRowSlope g)) L := by
  obtain ⟨u,a,b,c,s,rx,hstep,reg,size⟩ := hsc
  have hr : q*|J|^2 ≤ max q (4*Real.exp 23*quadraticRowSlope g)*|J|^2 :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  have hc : secondReservedSlope J g ≤ max q (4*Real.exp 23*quadraticRowSlope g)*|J|^2 :=
    mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)
  exact ⟨u,a,b,c,s,rx.weaken le_rfl le_rfl,hstep.elimination,hstep.repair,hstep.range,hstep.cores,
    hstep.response.weaken hr hc,reg.weaken hr hc,size.trans (cubicSchedule_two J k₁ k₂)⟩

end BoundedMBL
