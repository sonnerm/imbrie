import imbrie.QAEncoderFlatShape
import imbrie.QAEncoderLocate
import imbrie.QPBXTermsC

/-! # A mask on the entire current physical booking

Every rotation on the physical tree is under a post-rotation note.
That note supplies the booking without consulting any chosen labels.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPBXTC

namespace QAEncoder.Flat
open Launch
variable {L : ℕ} {cut : QPBXM.Note L → Bool} {a b : CLEx L}

theorem Same.quiet (h : Same cut a b) : Quiet a ↔ Quiet b := by
  induction h with
  | blank | shell => rfl
  | unary _ _ _ _ ih => simp only [Quiet,ih]
  | word _ _ _ _ ih hk => simp only [Quiet,ih,hk]

theorem Same.unique (h : Same cut a b) (hq : Quiet a) : a = b := by
  induction h with
  | blank => rfl
  | unary _ _ _ _ ih => rw [ih hq.2.2]
  | word _ _ _ _ ih hk =>
    rw [ih hq.2.1,funext fun i => hk i (hq.2.2 i).2]
  | shell => exact False.elim hq

theorem Same.trim (h : Same cut a b) : Same cut (slim a) (slim b) := by
  induction h with
  | blank he => exact .blank he
  | @unary k z z' a b hp hd hz h ih =>
    cases k with
    | note d =>
      by_cases he : Quiet a
      · rw [← h.unique he, flat_note _ _ _ he]
        exact .blank (fun _ _ => rfl)
      · rw [live_note _ _ _ he,live_note _ _ _ (mt h.quiet.mpr he)]
        exact .unary hp hd hz ih
    | _ => exact .unary hp hd hz ih
  | word hz hs _ _ ih hh => exact .word hz hs ih hh
  | shell hz hw hs _ _ ih hh => exact .shell hz hw hs ih hh

theorem Same.inj (h : Same cut a b) (he : slim a = slim b) : a = b := by
  induction h with
  | blank => rfl
  | @unary k z z' a b hp hd hz h ih =>
    by_cases hq : Quiet a
    · rw [h.unique hq]
    have un {s : CLEx L} (hh : ¬ Quiet s) : slim (.un k ∅ z z' s) = .un k ∅ z z' (slim s) :=
      (cases_node k _ z z' s).resolve_right (fun hc => hh hc.2.2.1)
    rw [un hq, un (mt h.quiet.mpr hq)] at he
    rw [ih (CLEx.un.inj he).2.2.2.2]
  | word _ _ _ _ ih hh =>
    simp only [slim,CLEx.word.injEq,heq_eq_eq,true_and] at he
    rw [ih he.1,funext fun i => hh i (congrFun he.2 i)]
  | shell _ _ _ _ _ ih hh =>
    simp only [slim,CLEx.shell.injEq,heq_eq_eq,true_and] at he
    rw [he.1,he.2.1,ih he.2.2.1,funext fun i => hh i (congrFun he.2.2.2 i)]

theorem Same.forget (h : Same cut a b) : a.lforgetC = b.lforgetC := by
  induction h with
  | blank => rfl
  | @unary k _ _ _ _ _ _ _ _ ih => cases k <;> simp only [CLEx.lforgetC,ih]
  | word _ _ _ _ ih hh => simp only [CLEx.lforgetC,ih,hh]
  | shell _ _ _ _ _ ih hh => simp only [CLEx.lforgetC,ih,hh]

def extent (a : CLEx L) (p : Path) : Finset (Fin L) :=
  match atC a p with
  | some (.un (.note m) ..) => m.ext
  | _ => ∅

def cells (a : CLEx L) : QPCodex.CellRule.Cells L := fun p => extent a p.dropLast

theorem Same.extent_eq (h : Same cut a b) (p : Path) : extent a p = extent b p := by
  induction h generalizing p with
  | blank => rfl
  | @unary k _ _ _ _ _ _ _ _ ih =>
    rcases p with _ | ⟨_ | _,p⟩
    · cases k <;> rfl
    · exact ih p
    · rfl
  | @word _ _ _ _ _ n _ _ _ _ _ _ _ _ ih hh =>
    rcases p with _ | ⟨_ | i,p⟩
    · rfl
    · exact ih p
    · by_cases hi : i < n
      · simpa only [extent,atC,dite_eq_left hi] using hh ⟨i,hi⟩ p
      · simp only [extent,atC,dite_eq_right hi]
  | @shell _ _ _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ _ ih hh =>
    rcases p with _ | ⟨_ | i,p⟩
    · rfl
    · rcases p with _ | ⟨_ | _,p⟩
      · rfl
      · exact ih p
      · rfl
    · by_cases hi : i < n
      · simpa only [extent,atC,dite_eq_left hi] using hh ⟨i,hi⟩ p
      · simp only [extent,atC,dite_eq_right hi]

theorem Same.cells_eq (h : Same cut a b) : cells a = cells b := funext fun p => h.extent_eq p.dropLast

theorem current {τ : CLEx L} {p : Path} {d : QPBXM.Note L} {S z z'}
    (hp : atC τ p = some (.un (.note d) S z z' a)) : cells τ (p ++ [0]) = d.ext := by
  simp only [cells,List.dropLast_concat,extent,hp]

end QAEncoder.Flat
