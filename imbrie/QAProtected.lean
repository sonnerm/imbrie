import imbrie.QPGaugeAlg
import imbrie.QPGaugeRun
import imbrie.QUNvRes

/-! # Residual atom deviations after removing diagonal shifts in a protected set -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX.PW QPGauge

namespace QAProtected
variable {L : ℕ}

structure Shift (S : Finset (Fin L)) (D : Op L) : Prop where
  supp : MFI.SupportedOn S D
  diag : D.IsDiag
  herm : D.IsHermitian

variable {S : Finset (Fin L)} {D D' : Op L}

theorem Shift.zero : Shift S 0 :=
  ⟨IntervalAverage.supportedOn_zero _, (by intro i j hij; rfl), Matrix.isHermitian_zero⟩

theorem Shift.add (h : Shift S D) (h' : Shift S D') : Shift S (D + D') :=
  ⟨fun i hi P => (h.supp i hi P).add_right (h'.supp i hi P),
    (by intro i j hne; rw [Matrix.add_apply, h.diag hne, h'.diag hne, add_zero]), h.herm.add h'.herm⟩

theorem Shift.sum {ι : Type*} (s : Finset ι) {f : ι → Op L} (h : ∀ i, Shift S (f i)) :
    Shift S (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Shift.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Shift.fibre {ι κ : Type} [Fintype ι] (asg : ι → Option κ) (τ : κ)
    {f : ι → Op L} (h : ∀ i, Shift S (f i)) {d : ∀ i, Decidable (asg i = some τ)} :
    Shift S (∑ i, @ite (Op L) (asg i = some τ) (d i) (f i) 0) := by
  refine Shift.sum _ fun i => ?_
  by_cases hi : asg i = some τ
  · rw [QUNear.ite_pos' hi]; exact h i
  · rw [QUNear.ite_neg' hi]; exact Shift.zero

theorem sum_asg_op {ι τ : Type} [Fintype ι] [Fintype τ] (asg : ι → Option τ) (f : ι → Op L)
    {inst : Fintype {i // asg i = none}} {d : ∀ t i, Decidable (asg i = some t)} :
    (@Finset.univ _ inst).sum (fun j : {i // asg i = none} => f j.1) +
        ∑ t, ∑ i, @ite (Op L) (asg i = some t) (d t i) (f i) 0 = ∑ i, f i := by
  rw [QUP4Mat.sum_fibres asg f]
  congr 1
  · exact (Finset.sum_subtype (Finset.univ.filter fun i => asg i = none)
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f).symm
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : asg i = some t
    · exact (QUNear.ite_pos' h).trans (QUNear.ite_pos' h).symm
    · exact (QUNear.ite_neg' h).trans (QUNear.ite_neg' h).symm

def Covers (S : Finset (Fin L)) (D : Op L) (A : ℝ) {Z Z' : GState L}
    (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') : Prop :=
  ∃ (c : Z.st.aIdx → Op L) (η : Z.st.aIdx → ℝ), (∀ j, Shift S (c j)) ∧ ∑ j, c j = D ∧
    (∀ (j : Z.st.aIdx) (Ψ : Phase (Config L)),
      ‖cj Ψ.U (Z'.st.atom (QUNear.eaU E j)).op - (Z.st.atom j).op - c j‖ ≤ η j) ∧
    ∑ j, η j ≤ A

theorem Covers.reference {Z Z' : GState L} {E : I1RLDefs.LocIso (QUNear.UL L) Z Z'}
    {A : ℝ} (h : Covers S D A E) :
    ‖Z'.st.D - Z.st.D - D‖ ≤ A := by
  obtain ⟨c, η, _, rfl, hc, hs⟩ := h
  refine (QUNv.D_near_total E (ηa := η) (sa := c) fun j => ?_).trans hs
  simpa only [Phase.one_U, cj_one_left] using hc j Phase.one

end QAProtected
