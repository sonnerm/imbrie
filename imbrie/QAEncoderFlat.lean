import imbrie.QAEncoderSlots
import imbrie.QAEncoderMonomial
import imbrie.QPBXFlowWO
import imbrie.QPBXTermsC

/-! # Packing records without shells

An exposed note with no labelled shell beneath it can be transmitted
as a single opaque value. This leaves all choices of labels and all
shell rows unchanged. The original physical expression is retained
in the expansion. Only its encoding uses the packed expression.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QPBXTC CLEx QPBXFlow

namespace QAEncoder.Flat
open Thread
variable {L : ℕ}

def Plain : QPBXT.UKind L → Prop
  | .shell .. => False
  | _ => True

def Quiet : CLEx L → Prop
  | .opq _ => True
  | .un k S _ _ a => Plain k ∧ S = ∅ ∧ Quiet a
  | .word _ S₀ _ _ a _ S _ _ as => S₀ = ∅ ∧ Quiet a ∧ ∀ i, S i = ∅ ∧ Quiet (as i)
  | .shell .. => False

def pack (a : CLEx L) : CLEx L := .opq (.tex (.leaf .start a.lEvalC))

def node (k : QPBXT.UKind L) (S : Finset (Fin L)) (z z' : Config L) (a b : CLEx L) : CLEx L :=
  match k with
  | .note _ => if S = ∅ ∧ Quiet a then pack a else .un k S z z' b
  | _ => .un k S z z' b

def slim : CLEx L → CLEx L
  | .opq e => .opq e
  | .un k S z z' a => node k S z z' a (slim a)
  | .word c S₀ z₀ z₀' a n S z z' as =>
    .word c S₀ z₀ z₀' (slim a) n S z z' (fun i => slim (as i))
  | .shell σ c κ S₀ z₀ z₀' a n nums S z z' as =>
    .shell σ c κ S₀ z₀ z₀' (slim a) n nums S z z' (fun i => slim (as i))

variable {a : CLEx L} {S : Finset (Fin L)} {z z' : Config L} {k : QPBXT.UKind L}

theorem cases_node (k : QPBXT.UKind L) (S : Finset (Fin L)) (z z' : Config L) (a : CLEx L) :
    slim (.un k S z z' a) = .un k S z z' (slim a) ∨
      (∃ d, k = .note d) ∧ S = ∅ ∧ Quiet a ∧ slim (.un k S z z' a) = pack a := by
  cases k <;> try exact Or.inl rfl
  rename_i d
  by_cases h : S = ∅ ∧ Quiet a
  · exact Or.inr ⟨⟨d,rfl⟩,h.1,h.2,ite_eq_left h⟩
  · exact Or.inl (ite_eq_right h)

theorem flat_note (d : QPBXM.Note L) (z z' : Config L) (h : Quiet a) :
    slim (.un (.note d) ∅ z z' a) = pack a := ite_eq_left ⟨rfl,h⟩

theorem live_note (d : QPBXM.Note L) (z z' : Config L) (h : ¬ Quiet a) :
    slim (.un (.note d) ∅ z z' a) = .un (.note d) ∅ z z' (slim a) := ite_eq_right (fun ht => h ht.2)

theorem quiet_empty : ∀ {a : CLEx L}, Quiet a → QPBXEncF.usubF a.toL = ∅
  | .opq _, _ => rfl
  | .un .., h => by
    rw [toL,QPBXEncF.usubF,h.2.1,QPBXBitsGeo.img_empty,empty_union,quiet_empty h.2.2]
  | .word .., h => by
    simp only [toL,QPBXEncF.usubF,h.1,QPBXBitsGeo.img_empty,empty_union,quiet_empty h.2.1,
      fun i => (h.2.2 i).1,fun i => quiet_empty (h.2.2 i).2]
    ext x; simp
  | .shell .., h => False.elim h

theorem tracked : ∀ a : CLEx L, QPBXEncF.usubF (slim a).toL = QPBXEncF.usubF a.toL
  | .opq _ => rfl
  | .un k S z z' a => by
    rcases cases_node k S z z' a with h | ⟨_,rfl,hq,h⟩
    · rw [h,toL,QPBXEncF.usubF,toL,QPBXEncF.usubF,tracked a]
    · rw [h,toL,QPBXEncF.usubF,QPBXBitsGeo.img_empty,empty_union,quiet_empty hq]
      rfl
  | .word .. | .shell .. => by simp only [slim,toL,QPBXEncF.usubF,tracked]

theorem value : ∀ a : CLEx L, (slim a).lEvalC = a.lEvalC
  | .opq _ => rfl
  | .un k S z z' a => by
    rcases cases_node k S z z' a with h | ⟨⟨d,rfl⟩,rfl,_,h⟩
    · rw [h,lEvalC,lEvalC,value a]
    · rw [h,lEvalC,Monomial.empty]
      rfl
  | .word .. | .shell .. => by simp only [slim,lEvalC,value]

theorem connector : ∀ {a : CLEx L}, Connector a → Connector (slim a)
  | .opq _, _ => trivial
  | .un (.note d) S z z' a, _ => by
    rcases cases_node (.note d) S z z' a with h | ⟨_,_,_,h⟩ <;> rw [h] <;> trivial
  | .un .pinch .., h | .un .offd .., h | .un (.shell ..) .., h | .un (.conj _) .., h
  | .word .., h | .shell .., h => False.elim h

theorem colleague {a : CLEx L} (h : Colleague a) : Colleague (slim a) := by
  cases a <;> trivial

theorem slots : ∀ {a : CLEx L}, Slots a → Slots (slim a)
  | .opq _, _ => trivial
  | .un k S z z' a, h => by
    rcases cases_node k S z z' a with he | ⟨_,_,_,he⟩
    · rw [he]; exact ⟨h.1,slots h.2⟩
    · rw [he]; trivial
  | .word .., h => ⟨h.1,slots h.2.1,fun i => ⟨(h.2.2 i).1,colleague (h.2.2 i).2.1,slots (h.2.2 i).2.2⟩⟩
  | .shell .., h => ⟨h.1,slots h.2.1,fun i => ⟨(h.2.2 i).1,connector (h.2.2 i).2.1,slots (h.2.2 i).2.2⟩⟩

theorem sound : ∀ {a : CLEx L}, CLOK a → CLOK (slim a)
  | .opq _, _ => trivial
  | .un k S z z' a, h => by
    rcases cases_node k S z z' a with he | ⟨_,_,_,he⟩
    · rw [he]; exact ⟨h.1,sound h.2⟩
    · rw [he]; trivial
  | .word .., h => ⟨sound h.1,fun i => sound (h.2 i)⟩
  | .shell .., h => ⟨h.1,sound h.2.1,fun i => sound (h.2.2 i)⟩

theorem operations : ∀ a : CLEx L, opsB (slim a).toL ≤ opsB a.toL
  | .opq _ => le_rfl
  | .un k S z z' a => by
    rcases cases_node k S z z' a with h | ⟨_,_,_,h⟩
    · rw [h,toL,toL,opsB,opsB]
      exact Nat.add_le_add_left (operations a) _
    · rw [h]; exact Nat.zero_le _
  | .word _ _ _ _ a _ _ _ _ as => by
    simp only [slim,toL,opsB]
    exact Nat.add_le_add (Nat.add_le_add_left (operations a) _)
      (sum_le_sum fun i _ => Nat.add_le_add_left (operations (as i)) _)
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as => by
    simp only [slim,toL,opsB]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left (operations a) _) _)
      (sum_le_sum fun i _ => Nat.add_le_add_left (operations (as i)) _)

end QAEncoder.Flat
