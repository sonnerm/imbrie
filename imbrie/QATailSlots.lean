import imbrie.QATailSpine
import imbrie.QRL6V2C
import imbrie.QPBXTermsC
import imbrie.QFClsTrS

/-! # Different generator slots have disjoint leaves, including descendant shells -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QRL6V2C QPBXTC

namespace QATail

open CLEx QFClsTrS
variable {L : ℕ} {τ : CLEx L} {fs : List (Frame L)}
variable {t : QUBxTree.AT} {p : List ℕ}

def slot (p : List ℕ) (r : ℕ) := p ++ 1 :: List.replicate r 2

theorem slot_unique {a b i j : ℕ} {l r : List ℕ} (hi : i ≤ 1) (hj : j ≤ 1)
    (he : List.replicate a 2 ++ i :: l = List.replicate b 2 ++ j :: r) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
        List.cons.injEq] at he
      omega
  | succ a ih =>
    cases b with
    | zero =>
      simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
        List.cons.injEq] at he
      omega
    | succ b =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at he
      exact congrArg Nat.succ (ih he)

theorem slot_leaf {q l : List ℕ} (hl : l ∈ nodeLv t q) :
    ∃ i ≤ 1, ∃ r, l = q ++ i :: r := by
  rcases Finset.mem_union.mp hl with hl | hl
  · obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hl).2
    exact ⟨0,by decide,r,by simpa using hr.symm⟩
  · obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hl).2
    exact ⟨1,le_rfl,r,by simpa using hr.symm⟩

def Starts (s : List ℕ) : Prop := s = [] ∨ ∃ i ≤ 1, ∃ l, s = i :: l

theorem starts_shell {σ : QPBXT.SInfo L} {a : ℝ} {κ : Config L → Config L → ℝ}
    {s : CEx L} {n : ℕ} {nums : Fin n → NumD L} {as : Fin n → CEx L}
    (h : lforgetC (plugAll fs τ) = .shell σ a κ s n nums as) : Starts (steps fs) := by
  cases fs with
  | nil => exact .inl rfl
  | cons f fs =>
    have eq : steps (f :: fs) = offset f ++ steps fs := by simp [steps]
    rw [eq]
    cases f with
    | un k =>
      cases k <;> simp only [plugAll, Frame.plug, lforgetC, reduceCtorEq] at h
      exact .inr ⟨0,by decide,_,rfl⟩
    | wseed | wgen => simp only [plugAll, Frame.plug, lforgetC, reduceCtorEq] at h
    | sprin => exact .inr ⟨0,by decide,_,rfl⟩
    | sconn => exact .inr ⟨1,le_rfl,_,rfl⟩

theorem slots_disjoint {a b : ℕ} {s : List ℕ} (hne : a ≠ b) (hs : Starts s) :
    Disjoint (nodeLv t (slot p a ++ s)) (nodeLv t (slot p b)) := by
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨i,hi,x,hx⟩ := slot_leaf hl
  obtain ⟨j,hj,y,hy⟩ := slot_leaf hr
  have he := hx.symm.trans hy
  simp only [slot,List.append_assoc,List.cons_append,List.append_cancel_left_eq,
    List.cons.injEq,true_and] at he
  rcases hs with rfl | ⟨d,hd,r,rfl⟩
  · exact hne (slot_unique hi hj he)
  · exact hne (slot_unique hd hj he)

theorem seed_disjoint {b : ℕ} {s : List ℕ} :
    Disjoint (nodeLv t (p ++ 0 :: s)) (nodeLv t (slot p b)) := by
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨i,hi,x,hx⟩ := slot_leaf hl
  obtain ⟨j,hj,y,hy⟩ := slot_leaf hr
  have he := hx.symm.trans hy
  simp [slot] at he

end QATail
