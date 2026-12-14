import imbrie.I1RLDefs
import imbrie.QAGaugeShiftStep
import imbrie.QUNearDef

/-! # Tracking a family of bare atoms and their descendant tables

Each turn keeps unassigned atoms. At a chosen new table, all the
incoming shifts are added. The row signal stays constant if shifts
omitted there are invisible. Each cost is charged at most once.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW I1RLDefs QUNear
namespace QAGauge
variable {L : ℕ} {Z Z' : GState L}

structure Track (Z : GState L) where
  pick : Z.st.aIdx → Prop
  mark : Z.st.aIdx → Config L → ℝ

namespace Track

def piece (a : Track Z) (i : Z.st.aIdx) : Config L → ℝ := if a.pick i then a.mark i else 0

def signal (a : Track Z) (u v : Config L) : ℝ := ∑ i, (a.piece i u - a.piece i v)

def debit (a : Track Z) (E : LocIso (UL L) Z Z') (i : Z.st.aIdx) : ℝ :=
  if a.pick i then residual E i (a.mark i) else 0

theorem debit_nonneg (a : Track Z) (E : LocIso (UL L) Z Z') (i : Z.st.aIdx) :
    0 ≤ a.debit E i := by
  unfold debit residual
  split
  · exact norm_nonneg _
  · exact le_rfl

def total (a : Track Z) (E : LocIso (UL L) Z Z') : ℝ := ∑ i, a.debit E i

def pass {P : PX.Params} (π : I1WPass.Prim Z.st) (lng : Z.st.ord.idx → Prop)
    (a : Track Z) : Track (FC.cpassC P Z π lng) :=
  ⟨Sum.elim a.pick (fun _ => False),Sum.elim a.mark (fun _ => 0)⟩

def next (g : GData Z) (cn : g.tIdx → Bool) (b : g.tIdx → Prop)
    (a : Track Z) : Track (QUO2aRun.outR g cn) where
  pick := Sum.elim (fun i => a.pick i.1) b
  mark := Sum.elim (fun i => a.mark i.1) (fun τ => ∑ i ∈ assignedTo g τ, a.piece i)

theorem pass_signal {P : PX.Params} (π : I1WPass.Prim Z.st) (lng : Z.st.ord.idx → Prop)
    (a : Track Z) (u v : Config L) : (a.pass (P := P) π lng).signal u v = a.signal u v := by
  unfold signal
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun t => (a.pass (P := P) π lng).piece (.inr t) u -
    (a.pass (P := P) π lng).piece (.inr t) v) (fun _ _ => by simp [piece,pass]),add_zero]
  rfl

theorem sum_assigned (g : GData Z) (f : Z.st.aIdx → ℝ) [inst : Fintype {i // g.asgA i = none}] :
    (@Finset.univ _ inst).sum (fun j : {j // g.asgA j = none} => f j.1) +
      ∑ τ : g.tIdx, ∑ i ∈ assignedTo g τ, f i = ∑ i, f i := by
  rw [QUP4Mat.sum_fibres (ι := Z.st.aIdx) g.asgA f]
  congr 1
  · exact (Finset.sum_subtype (Finset.univ.filter fun i => g.asgA i = none)
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f).symm
  · exact Finset.sum_congr rfl fun t _ => by
      unfold assignedTo; rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem next_signal (g : GData Z) (cn : g.tIdx → Bool) (b : g.tIdx → Prop)
    (a : Track Z) (u v : Config L)
    (hd : ∀ τ, ¬ b τ → ∀ i ∈ assignedTo g τ, a.piece i u = a.piece i v) :
    (a.next g cn b).signal u v = a.signal u v := by
  unfold signal
  refine (Fintype.sum_sum_type _).trans ?_
  refine Eq.trans ?_ (sum_assigned g (fun i => a.piece i u - a.piece i v))
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun τ _ => ?_)
  by_cases h : b τ
  · simp [piece,next,h,Finset.sum_apply,Finset.sum_sub_distrib]
  · rw [Finset.sum_eq_zero (fun i hi => sub_eq_zero.2 (hd τ h i hi))]
    simp [piece,next,h]

end Track
end QAGauge
