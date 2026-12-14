import imbrie.ClearStep
import imbrie.InitialStepTests

/-! # A clear rotation with enlarged paid intervals -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.ClearTrial

variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}
variable {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] {v : ClearTrial x ι}

/-- Paid intervals may merge or grow. A passing window must miss the
resulting paid intervals, including the newly covered region. -/
structure PaidGrowth (v : ClearTrial x ι) where
  paid : ImbrieModel.Disorder → Hulls L
  geometry : ∀ ω, CoreGeometry (paid ω) 1
  covers : ∀ ω I, I ∈ x.paid ω → ∃ J ∈ paid ω, I ⊆ J
  hull_law : ∀ (i : Fin L) (m : ℕ),
    law P {ω | ∃ I ∈ paid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m
  clear_window : ∀ ω j, j ∈ v.pass ω → ∀ I ∈ paid ω, Disjoint (v.window ω j) I

namespace PaidGrowth

/-- Include each incoming paid interval and each nonzero rejected window in
a common mask, then take its maximal contiguous components. -/
def failedWindowsMask (v : ClearTrial x ι) (ω : ImbrieModel.Disorder) : Region L :=
  (x.paid ω).biUnion id ∪
    (Finset.univ.filter (fun j => j ∉ v.pass ω ∧ (v.source ω).term j ≠ 0)).biUnion (v.window ω)

def failedWindowsPaid (v : ClearTrial x ι) (ω : ImbrieModel.Disorder) : Hulls L :=
  contiguousComponents (failedWindowsMask v ω)

/-- Construct the enlarged geometry from the failures themselves. The two
inputs give its anchored law and the separation needed for clear rotation. -/
def ofFailedWindows (v : ClearTrial x ι)
    (hull_law : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ failedWindowsPaid v ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (separated : ∀ ω j, j ∈ v.pass ω → ∀ l, l ∉ v.pass ω →
      (v.source ω).term l ≠ 0 → Disjoint (v.window ω j) (v.window ω l)) : PaidGrowth v where
  paid := failedWindowsPaid v
  geometry := fun ω => contiguousComponents_geometry (failedWindowsMask v ω)
  covers ω I hI := collarInterval_contained
    (M := failedWindowsMask v ω)
    ⟨Finset.card_pos.mp (x.geometry ω |>.large I hI),
      fun _ hz => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨I,hI,hz⟩),
      (x.geometry ω).intervals I hI⟩
  hull_law := hull_law
  clear_window ω j hj I hI := by
    have inland := (mem_contiguousComponents.mp hI).1.2.1
    apply Finset.disjoint_left.mpr
    intro z zj zi
    rcases Finset.mem_union.mp (inland zi) with carried | added
    · obtain ⟨J,hJ,zJ⟩ := Finset.mem_biUnion.mp carried
      exact Finset.disjoint_left.mp (v.clear_window ω j hj J hJ) zj zJ
    · obtain ⟨l,hl,zl⟩ := Finset.mem_biUnion.mp added
      exact Finset.disjoint_left.mp (separated ω j hj l (Finset.mem_filter.mp hl).2.1
        (Finset.mem_filter.mp hl).2.2) zj zl

/-- Every nonzero rejected source whose window is a genuine interval and
contains its source support is covered by the constructed paid family. -/
theorem failedWindowsPaid_reserves (v : ClearTrial x ι) (ω : ImbrieModel.Disorder) (j : ι)
    (reject : j ∉ v.pass ω) (nz : (v.source ω).term j ≠ 0)
    (support : (v.source ω).region j ⊆ v.window ω j)
    (window : (v.window ω j).Nonempty)
    (interval : ∀ a ∈ v.window ω j, ∀ b ∈ v.window ω j, Finset.Icc a b ⊆ v.window ω j) :
    Internal (failedWindowsPaid v ω) (v.source ω) j := by
  have sub : v.window ω j ⊆ failedWindowsMask v ω := fun _ hz => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,reject,nz⟩,hz⟩)
  obtain ⟨I,hI,packed⟩ := collarInterval_contained ⟨window,sub,interval⟩
  exact ⟨I,hI,support.trans packed⟩

variable (growth : PaidGrowth v)

theorem keep (ω : ImbrieModel.Disorder) (i : Fin L)
    (h : Clear (growth.paid ω) i) : Clear (x.paid ω) i := by
  intro I hi inside
  obtain ⟨J,hj,sub⟩ := growth.covers ω I hi
  exact h J hj (sub inside)

/-- Every exterior radius clear for the enlarged hulls was already clear
for the incoming hulls. -/
theorem keep_clearAt (ω : ImbrieModel.Disorder) (i : Fin L) (r : ℕ)
    (h : ClearAt (growth.paid ω) i r) : ClearAt (x.paid ω) i r := by
  intro I hi near
  obtain ⟨J,hj,sub⟩ := growth.covers ω I hi
  obtain ⟨j,hjI,close⟩ := near
  have cards := Finset.card_le_card sub
  have near' : NearHull i J := ⟨j,sub hjI,ball_subset_ball (by simpa using cards) close⟩
  exact (Nat.mul_le_mul_left 4 cards).trans (h J hj near')

/-- Only rejected terms wholly covered by a paid interval leave the Lie bank. -/
def reservedRejected (ω : ImbrieModel.Disorder) :=
  ((v.source ω).select (· ∉ v.pass ω)).select (Internal (growth.paid ω) (v.source ω))

def kept (ω : ImbrieModel.Disorder) :=
  (((v.source ω).select (· ∉ v.pass ω)).select
    (fun j => ¬Internal (growth.paid ω) (v.source ω) j)).append (v.rest ω)

def lieBank (ω : ImbrieModel.Disorder) :=
  (v.accepted ω).append (growth.kept ω)

def pending (ω : ImbrieModel.Disorder) :=
  (x.pending ω).append (growth.reservedRejected ω)

theorem split :
    ∀ᵐ ω ∂law P, (x.remainder ω).total = (growth.reservedRejected ω).total + (growth.lieBank ω).total := by
  filter_upwards [v.split_accepted] with ω total
  have rejected := Interaction.select_complement ((v.source ω).select (· ∉ v.pass ω))
    (Internal (growth.paid ω) (v.source ω))
  rw [total]
  simp only [ClearTrial.kept, lieBank, kept, reservedRejected, Interaction.append_total]
  rw [rejected]
  abel

theorem reserved : ∀ᵐ ω ∂law P, ∀ j, (growth.pending ω).term j ≠ 0 →
    ∃ I ∈ growth.paid ω, (growth.pending ω).region j ⊆ I := by
  filter_upwards [x.reserved] with ω old
  intro j nz
  cases j with
  | inl j =>
    obtain ⟨I,hI,sub⟩ := old j nz
    obtain ⟨J,hJ,inPaid⟩ := x.covered ω I hI
    obtain ⟨K,hK,grew⟩ := growth.covers ω J hJ
    exact ⟨K,hK,sub.trans (inPaid.trans grew)⟩
  | inr j =>
    have yes : Internal (growth.paid ω) (v.source ω) j := by
      by_contra h
      exact nz (by simp [pending,reservedRejected,Interaction.append,Interaction.select,h])
    exact yes

/-- No bound on the norm of a newly reserved rejected term is needed.
Disjoint support makes it commute with the passing generator. -/
theorem commute_pending : ∀ᵐ ω ∂law P, Commute (v.generator ω).total (growth.pending ω).total := by
  filter_upwards [growth.reserved] with ω paidTerm
  rw [v.generator_total]
  apply Commute.sum_left
  intro j hj
  apply Commute.sum_right
  intro l _
  by_cases zero : (growth.pending ω).term l = 0
  · simp [zero]
  obtain ⟨I,hI,sub⟩ := paidTerm l zero
  exact commute_supported_disjoint (v.local_generator ω j hj) ((growth.pending ω).supported l)
    ((growth.clear_window ω j hj I hI).mono_right sub)

def energy (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  x.energy ω s + ClearDiagonalField.increment (v.generator ω) (growth.lieBank ω) (v.accepted ω) (L+1) s

def sweptBank (ω : ImbrieModel.Disorder) :=
  ClearSweep.remainder (v.generator ω) (growth.lieBank ω) (v.accepted ω) (growth.kept ω)

/-- Only the accepted source and unreserved retained terms enter the norm
estimates. The old pending terms and the newly paid rejects stay fixed. -/
structure LieBudget (μ a b h e : ℝ) : Prop where
  weight : p.κ (k+1)*t < μ
  output_nn : 0 ≤ p.κ (k+1)*t
  a_nn : 0 ≤ a
  b_nn : 0 ≤ b
  h_nn : 0 ≤ h
  small : 4*Real.exp 1*a/(μ-p.κ (k+1)*t) < 1
  fits : let q := 4*Real.exp 1*a/(μ-p.κ (k+1)*t)
    2*(e+2*((b+2*h)*q/(1-q))) ≤ p.strength (k+1)
  terms : ∀ᵐ ω ∂law P,
    (v.generator ω).Intervals ∧ (growth.lieBank ω).Intervals ∧ (v.accepted ω).Intervals ∧
    (growth.kept ω).Intervals ∧ (v.generator ω).Bounded μ a ∧ (growth.lieBank ω).Bounded μ b ∧
    (v.accepted ω).Bounded μ h ∧ (growth.kept ω).Bounded (p.κ (k+1)*t) e

/-- Construct the next attained class and its exact graded transition. Terms
whose individual supports fit in a paid interval are reserved in the output.
Those already reserved before the rotation do not enter the Lie correction. -/
theorem step_of_response {μ a b h e θ : ℝ} (budget : growth.LieBudget μ a b h e)
    (response : GapResponse o growth.paid growth.energy θ) (slope : θ ≤ p.slope (k+1))
    (meas : ∀ s : Config L, Measurable fun ω =>
      ClearDiagonalField.increment (v.generator ω) (growth.lieBank ω) (v.accepted ω) (L+1) s)
    (room : v.TailRoomOn growth.paid)
    (post : ∀ {τ : Type} [Fintype τ], (ImbrieModel.Disorder → Interaction L τ) → Prop)
    (postBank : post (exteriorBank growth.paid growth.sweptBank)) :
    ∃ y : ScaleClass P γ t p o L (k+1), y.energy = growth.energy ∧ y.paid = growth.paid ∧
      (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ post y.remainder ∧ Nonempty (ScaleStep x y) := by
  let q := 4*Real.exp 1*a/(μ-p.κ (k+1)*t)
  let cost := e+2*((b+2*h)*q/(1-q))
  have sweep : ∀ᵐ ω ∂law P,
      inEigenbasis (v.rotation ω * x.U ω) (boxHam γ ω o L) =
        diagonal (fun s => (growth.energy ω s : ℂ)) + (growth.pending ω).total + (growth.sweptBank ω).total ∧
      (growth.sweptBank ω).Intervals ∧ (growth.sweptBank ω).Bounded (p.κ (k+1)*t) cost := by
    filter_upwards [budget.terms,x.form,growth.split,v.cancel,growth.commute_pending]
      with ω terms old split cancel comm
    obtain ⟨ia,ir,iv,ik,ga,rb,vb,kb⟩ := terms
    have result := ClearSweep.sweep (v.generator ω) (growth.lieBank ω) (v.accepted ω) (growth.kept ω)
      (x.energy ω) (growth.pending ω).total (v.skew ω) comm (Interaction.append_total _ _) cancel
      ia ir iv ik budget.output_nn budget.weight budget.a_nn budget.b_nn budget.h_nn ga rb vb kb budget.small
    refine ⟨?_,result.2⟩
    have comp : inEigenbasis (v.rotation ω * x.U ω) (boxHam γ ω o L) =
        inEigenbasis (v.rotation ω) (inEigenbasis (x.U ω) (boxHam γ ω o L)) := by
      simp [inEigenbasis,star_mul,mul_assoc]
    rw [comp,old,split]
    have assoc : diagonal (fun s => (x.energy ω s : ℂ)) + (x.pending ω).total +
        ((growth.reservedRejected ω).total + (growth.lieBank ω).total) =
        diagonal (fun s => (x.energy ω s : ℂ)) + (growth.pending ω).total + (growth.lieBank ω).total := by
      rw [pending,Interaction.append_total]
      abel
    rw [assoc]
    exact result.1
  exact v.assemble_paid_step growth.paid growth.geometry growth.keep growth.hull_law growth.energy
    growth.pending growth.sweptBank budget.output_nn budget.fits sweep growth.reserved response slope
    (fun s => (x.measurable_energy s).add (meas s)) room post postBank

/-- The graded field schedule can pay for the increased diagonal response
using only the retained Lie bank and the enlarged clear set. -/
theorem scheduled_step (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ T : ℝ, ∀ {μ a b h e θ : ℝ},
      T ≤ t → 1 ≤ k → growth.LieBudget μ a b h e → GapResponse o x.paid x.energy θ →
      θ+Real.exp (-c*t*k) ≤ p.slope (k+1) →
      ClearDiagonalField.ClearInputs o growth.paid v.generator growth.lieBank v.accepted M
        (Real.exp (-2*c*t*k)) →
      ClearDiagonalField.MeasurableBank v.generator →
      ClearDiagonalField.MeasurableBank growth.lieBank →
      ClearDiagonalField.MeasurableBank v.accepted →
      v.TailRoomOn growth.paid →
      ∀ (post : ∀ {τ : Type} [Fintype τ], (ImbrieModel.Disorder → Interaction L τ) → Prop),
      post (exteriorBank growth.paid growth.sweptBank) →
      ∃ y : ScaleClass P γ t p o L (k+1), y.energy = growth.energy ∧ y.paid = growth.paid ∧
        GapResponse o y.paid y.energy (θ+Real.exp (-c*t*k)) ∧
        (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ post y.remainder ∧ Nonempty (ScaleStep x y) := by
  obtain ⟨T,est⟩ := ClearDiagonalField.scheduled_gapResponse M c hM hc
  refine ⟨T,?_⟩
  intro μ a b h e θ ht hk budget old slope inputs ma mr mv room post postBank
  have resp : GapResponse o growth.paid growth.energy (θ+Real.exp (-c*t*k)) :=
    est ht hk v.generator growth.lieBank v.accepted (L+1) old growth.keep inputs
  obtain ⟨y,energy,paid,frame,postY,step⟩ := growth.step_of_response budget resp slope
    (ma.increment mr mv (L+1)) room post postBank
  exact ⟨y,energy,paid,by simpa only [paid,energy] using resp,frame,postY,step⟩

end PaidGrowth
end ImbrieModel.Multiscale.ClearTrial
