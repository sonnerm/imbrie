import imbrie.QAGaugeMark
import imbrie.QFEcSplit

/-! # A seminorm for the affected sector of a row

Pinch only on the exterior spins. Within this block norm it is enough
to compare two operators up to a real diagonal term which is constant
in each block. An exterior Hermitian perturbation then costs exactly
zero, even if it is not diagonal in the original frame.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel
namespace QAGauge.Track
variable {L : ℕ} {G Q : Finset (Fin L)} {A A' : Op L} {f : Config L → ℝ} {d : ℝ}

def BlockCost (G : Finset (Fin L)) (A A' : Op L) (f : Config L → ℝ) (d : ℝ) : Prop :=
  ∃ g : Config L → ℝ, Reads Gᶜ g ∧ ‖I1FTens.pinch Gᶜ A' - I1FTens.pinch Gᶜ A - shiftOp (f + g)‖ ≤ d

theorem pinch_shift (V : Finset (Fin L)) (f : Config L → ℝ) :
    I1FTens.pinch V (shiftOp f) = shiftOp f := by
  ext x y
  by_cases h : x = y
  · subst y
    exact ite_eq_left (fun _ _ => rfl)
  · simp [I1FTens.pinch_apply,shiftOp,diagonal_apply_ne _ h]

theorem BlockCost.of_full (h : ‖A' - A - shiftOp f‖ ≤ d) : BlockCost G A A' f d := by
  refine ⟨0,Reads.zero _,?_⟩
  rw [add_zero,← I1FTens.pinch_sub,← pinch_shift Gᶜ f,← I1FTens.pinch_sub]
  exact (QFEcSplit.norm_pinch_le _ _).trans h

theorem BlockCost.zero (h : ‖A' - A‖ ≤ d) : BlockCost G A A' 0 d :=
  of_full (by rw [shiftOp_zero,sub_zero]; exact h)

theorem BlockCost.nonneg (h : BlockCost G A A' f d) : 0 ≤ d := by
  obtain ⟨_,_,hh⟩ := h
  exact (norm_nonneg _).trans hh

theorem BlockCost.mono {e : ℝ} (h : BlockCost G A A' f d) (hd : d ≤ e) :
    BlockCost G A A' f e := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,h.trans hd⟩

theorem BlockCost.add {B B' : Op L} {f' : Config L → ℝ} {d' : ℝ}
    (h : BlockCost G A A' f d) (h' : BlockCost G B B' f' d') :
    BlockCost G (A + B) (A' + B') (f + f') (d + d') := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨g',hg',h'⟩ := h'
  refine ⟨g + g',fun u v huv => congrArg₂ (· + ·) (hg u v huv) (hg' u v huv),?_⟩
  have he : shiftOp (f + f' + (g + g')) = shiftOp (f+g) + shiftOp (f'+g') := by
    ext x y
    by_cases hx : x = y
    · subst y
      simp [shiftOp]
      ring
    · simp [shiftOp,diagonal_apply_ne _ hx]
  rw [I1FTens.pinch_add,I1FTens.pinch_add,he,add_sub_add_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h h')

theorem BlockCost.sum {ι : Type*} {s : Finset ι} {B B' : ι → Op L} {m : ι → Config L → ℝ} {p : ι → ℝ}
    (h : ∀ i ∈ s, BlockCost G (B i) (B' i) (m i) (p i)) :
    BlockCost G (∑ i ∈ s, B i) (∑ i ∈ s, B' i) (∑ i ∈ s, m i) (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem BlockCost.exterior (hS : MFI.SupportedOn Gᶜ (A' - A))
    (hH : (A' - A).IsHermitian) : BlockCost G A A' 0 0 := by
  let g := fun u => ((A' - A) u u).re
  refine ⟨g,fun u v huv => congrArg Complex.re (CrowdedRun.diagonal_reads hS u v huv),?_⟩
  rw [zero_add,← I1FTens.pinch_sub]
  refine (norm_le_zero_iff).2 (sub_eq_zero.2 ?_)
  ext u v
  by_cases he : u = v
  · subst v
    rw [I1FTens.pinch_apply,ite_eq_left (fun _ _ => rfl),shiftOp,diagonal_apply_eq]
    have hh := Matrix.IsHermitian.apply hH u u
    exact Complex.ext rfl (by
      have hi := congrArg Complex.im hh
      change -((A' - A) u u).im = ((A' - A) u u).im at hi
      rw [Complex.ofReal_im]
      linarith)
  · rw [shiftOp,diagonal_apply_ne _ he,I1FTens.pinch_apply]
    split
    next huv =>
      by_contra hn
      refine he (funext fun i => ?_)
      by_cases hi : i ∈ Gᶜ
      · exact huv i hi
      · exact Classical.byContradiction (fun h => hn (I1FTens.Loc.entry_zero hS hi h))
    · rfl

theorem pinch_slice (hq : Q ⊆ G) (A : Op L) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (I1FTens.pinch Gᶜ A) e = BHFibers.slice Q A e := by
  ext u v
  simp only [BHFibers.slice,submatrix_apply,I1FTens.pinch_apply]
  refine ite_eq_left ?_
  intro i hi
  have hn : i ∉ Q := fun h => Finset.mem_compl.1 hi (hq h)
  simp [BHFibers.labels,Equiv.piEquivPiSubtypeProd,hn]

theorem pinch_canon (hq : Q ⊆ G) (A : Op L) :
    QUO2aRun.canonTab Q (I1FTens.pinch Gᶜ A) = QUO2aRun.canonTab Q A := by
  unfold QUO2aRun.canonTab
  simp only [pinch_slice hq]

theorem BlockCost.canon (h : BlockCost G A A' f d) (hq : Q ⊆ G)
    (hf : MFI.SupportedOn Qᶜ (shiftOp f))
    (hA : ∀ e, (BHFibers.slice Q A e).IsHermitian) (hA' : ∀ e, (BHFibers.slice Q A' e).IsHermitian) :
    BlockCost G (QUO2aRun.canonTab Q A) (QUO2aRun.canonTab Q A') f d := by
  obtain ⟨g,hg,h⟩ := h
  have hr : MFI.SupportedOn Qᶜ (shiftOp (f+g)) := by
    have he : shiftOp (f+g) = shiftOp f + shiftOp g := by
      ext u v
      by_cases hu : u = v <;> simp [shiftOp,hu]
    rw [he]
    exact IntervalAverage.SupportedOn.add' hf (hg.mono (Finset.compl_subset_compl.2 hq)).supported
  refine ⟨g,hg,?_⟩
  have hh := (canon_shift_le hr
    (show ∀ e, (BHFibers.slice Q (I1FTens.pinch Gᶜ A) e).IsHermitian from fun e => by
      rw [pinch_slice hq]; exact hA e)
    (show ∀ e, (BHFibers.slice Q (I1FTens.pinch Gᶜ A') e).IsHermitian from fun e => by
      rw [pinch_slice hq]; exact hA' e)).trans h
  rw [pinch_canon hq,pinch_canon hq] at hh
  rw [← I1FTens.pinch_sub,← pinch_shift Gᶜ (f+g),← I1FTens.pinch_sub]
  exact (QFEcSplit.norm_pinch_le _ _).trans hh

end QAGauge.Track
