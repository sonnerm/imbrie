import imbrie.ext.bounded_mbl.WindowStrength
import imbrie.ext.bounded_mbl.Elimination

/-! # Eliminating against a common short-range diagonal background -/

open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Keep a specified family of terms while retaining their original support labels. -/
def select (A : Interaction L κ) (p : κ → Prop) [DecidablePred p] : Interaction L κ where
  region := A.region
  term x := if p x then A.term x else 0
  supported x := by split_ifs <;> first | exact A.supported x | exact fun _ _ _ => Commute.zero_right _

def short (A : Interaction L κ) (d : ℕ) := A.select fun x => (A.region x).card < d
def long (A : Interaction L κ) (d : ℕ) := A.select fun x => d ≤ (A.region x).card

theorem split_total (A : Interaction L κ) (d : ℕ) : A.total = (A.short d).total+(A.long d).total := by
  rw [total,total,total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases lt : (A.region x).card < d <;> simp [short,long,select,lt,Nat.not_le.mpr,le_of_not_gt]

theorem split_energy (A : Interaction L κ) (d : ℕ) (s : Config L) :
    A.energy s = (A.short d).energy s+(A.long d).energy s := by
  simp only [energy,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases lt : (A.region x).card < d <;> simp [short,long,select,lt,Nat.not_le.mpr,le_of_not_gt]

theorem long_bounded {D : Interaction L κ} {M μ b : ℝ} (h : μ ≤ M) (bound : D.Bounded M b)
    (d : ℕ) : (D.long d).Bounded μ (Real.exp (-(M-μ)*d)*b) := by
  intro i
  refine le_trans ?_ (long_mass_le h bound i d)
  apply Finset.sum_le_sum
  intro x _
  by_cases hi : i ∈ D.region x <;> by_cases hd : d ≤ (D.region x).card <;>
    simp [long,select,weight,hi,hd]

/-- All short diagonal terms meeting the flip core are contained in its
collar. Every other short diagonal term cancels from the energy difference. -/
theorem short_local (D : Interaction L κ) (ints : D.Intervals) (i : Fin L) (r d : ℕ) :
    LocalEnergyDifferences (D.short d).energy (ball i r) (ball i (r+d)) := by
  classical
  let active (x : κ) := (D.region x).card < d ∧ D.term x ≠ 0
  let e (x : κ) (s : Config L) := (((D.short d).term x) s s).re
  let T (x : κ) := if active x then D.region x else ∅
  apply local_differences_of_sum _ e T (fun _ => rfl)
  · intro x s t agree
    by_cases on : active x
    · exact (D.short d).diagonal_entry_congr x s t (by simpa [T,on,short,select] using agree)
    by_cases sz : (D.region x).card < d
    · have zero : D.term x=0 := by by_contra nz; exact on ⟨sz,nz⟩
      simp [e,short,select,zero]
    · simp [e,short,select,sz]
  · intro x meet
    by_cases on : active x
    · simp only [T,on,ite_true] at meet ⊢
      by_contra leaves
      exact (Nat.not_le.mpr on.1) (crossing_size (ints x on.2) meet leaves)
    · simp [T,on]

/-- The energy removed by the cutoff only changes a transition through
terms meeting its flip core. A sitewise bound suffices at every volume. -/
theorem energy_difference_le {D : Interaction L κ} {b : ℝ} (bound : D.Bounded 0 b)
    {F : Finset (Fin L)} {s t : Config L} (agree : ∀ j ∉ F, s j=t j) :
    |D.energy s-D.energy t| ≤ 2*(F.card*b) := by
  rw [energy,energy,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (touch_sum bound F) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases dis : Disjoint F (D.region x)
  · have eq := D.diagonal_entry_congr x s t fun j hj => agree j (Finset.disjoint_left.mp dis.symm hj)
    simp [eq,dis]
  simp only [dis,ite_false,weight,zero_mul,Real.exp_zero,one_mul]
  have val (u : Config L) := (Complex.abs_re_le_norm ((D.term x) u u)).trans (entry_le_norm (D.term x) u u)
  exact (abs_sub ..).trans ((add_le_add (val s) (val t)).trans_eq (by ring))

theorem short_gap {D : Interaction L κ} {M B : ℝ} (hM : 0 ≤ M) (bound : D.Bounded M B)
    (d : ℕ) {F : Finset (Fin L)} {s t : Config L} (agree : ∀ j ∉ F, s j=t j) :
    |D.energy s-D.energy t|-2*(F.card*(Real.exp (-M*d)*B)) ≤ |(D.short d).energy s-(D.short d).energy t| := by
  have b := energy_difference_le ((long_bounded hM bound d)) agree
  rw [sub_zero] at b
  rw [split_energy D d s,split_energy D d t]
  have tri := abs_add_le ((D.short d).energy s-(D.short d).energy t) ((D.long d).energy s-(D.long d).energy t)
  rw [show (D.short d).energy s+(D.long d).energy s-((D.short d).energy t+(D.long d).energy t)
    = ((D.short d).energy s-(D.short d).energy t)+((D.long d).energy s-(D.long d).energy t) by ring]
  linarith

/-- An exactly local energy difference yields a generator which cancels
the entire off-diagonal input in the common short-range background. -/
theorem local_generator {F W : Finset (Fin L)} (e : Config L → ℝ)
    (localE : LocalEnergyDifferences e F W) {V : Op L} (ctrl : ControlledOn F W V)
    (herm : V.IsHermitian) (off : V.diag=0) {h : ℝ} (hh : 0 < h)
    (gap : ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j=t j) → h ≤ |e s-e t|) :
    let D := diagonal (fun s => (e s : ℂ))
    ∃ S : Op L, MFI.SupportedOn W S ∧ star S = -S ∧ ‖S‖ ≤ (2/h)*‖V‖ ∧ S*D-D*S = -V := by
  let label (s : Config L) := fun j : {j // j ∉ F} => s j
  have out {s t : Config L} (eq : label s=label t) (j : Fin L) (hj : j ∉ F) : s j=t j :=
    congrFun eq ⟨j,hj⟩
  have sector (s t : Config L) (ne : label s ≠ label t) : V s t=0 := by
    apply ctrl.flips
    by_contra! heq
    exact ne (funext fun j => heq _ j.2)
  have sep (s t : Config L) (ne : s ≠ t) (eq : label s=label t) := gap s t ne (out eq)
  have frozen : swGenerator e V = swGenerator (fun s => e (splice W s 0)) V := by
    ext s t
    by_cases eq : label s = label t
    · simp only [swGenerator,Matrix.of_apply,localE s t (out eq) 0]
    · simp [swGenerator,sector s t eq]
  exact ⟨_,frozen ▸ swGenerator_frozen_support W e ctrl.support,swGenerator_skew e herm,
    swGenerator_bound label e V sector hh sep,by simpa [off] using swGenerator_cancel label e V sector hh sep⟩

end BoundedMBL.Interaction
