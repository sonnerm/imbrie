import imbrie.QAEncoderAddresses

/-! Connector addresses also identify the full labelled expression, before
the conversion to the encoder's shadow expression. The extra zero at a
principal accounts for the shell's carrier node. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Launch
variable {L : ℕ}

def atC : QPBXTC.CLEx L → Path → Option (QPBXTC.CLEx L)
  | a, [] => some a
  | .un _ _ _ _ a, 0 :: p => atC a p
  | .word _ _ _ _ a _ _ _ _ _, 0 :: p => atC a p
  | .word _ _ _ _ _ m _ _ _ as, (k+1) :: p =>
    if h : k < m then atC (as ⟨k,h⟩) p else none
  | .shell _ _ _ _ _ _ a _ _ _ _ _ _, 0 :: 0 :: p => atC a p
  | .shell _ _ _ _ _ _ _ m _ _ _ _ as, (k+1) :: p =>
    if h : k < m then atC (as ⟨k,h⟩) p else none
  | .opq _, _ :: _ | .un .., (_+1) :: _ | .shell .., [0]
  | .shell .., 0 :: (_+1) :: _ => none

theorem atC_nil (a : QPBXTC.CLEx L) : atC a [] = some a := by cases a <;> rfl

theorem atC_append {b : QPBXTC.CLEx L} : ∀ (p : Path) (a : QPBXTC.CLEx L) (q : Path), atC a p = some b →
    atC a (p ++ q) = atC b q
  | [], a, q, h => by rw [atC_nil] at h; cases h; rfl
  | _ :: _, .opq _, _, h | (_+1) :: _, .un .., _, h
  | [0], .shell .., _, h | 0 :: (_+1) :: _, .shell .., _, h => by simp only [atC,reduceCtorEq] at h
  | 0 :: p, .un _ _ _ _ a, q, h
  | 0 :: p, .word _ _ _ _ a _ _ _ _ _, q, h
  | 0 :: 0 :: p, .shell _ _ _ _ _ _ a _ _ _ _ _ _, q, h => atC_append p a q h
  | (k+1) :: p, .word _ _ _ _ _ m _ _ _ as, q, h
  | (k+1) :: p, .shell _ _ _ _ _ _ _ m _ _ _ _ as, q, h => by
    dsimp only [List.cons_append, atC] at h ⊢
    split at h
    · rename_i hk
      rw [dite_eq_left hk]
      exact atC_append p (as ⟨k,hk⟩) q h
    · cases h

theorem shadow {b : QPBXTC.CLEx L} : ∀ (p : Path) (a : QPBXTC.CLEx L), atC a p = some b →
    QPBXEncG.atP a.toL p = some b.toL
  | [], a, h => by rw [atC_nil] at h; cases h; exact QPBXEncG.atP_nil _
  | _ :: _, .opq _, h | (_+1) :: _, .un .., h
  | [0], .shell .., h | 0 :: (_+1) :: _, .shell .., h => by simp only [atC,reduceCtorEq] at h
  | 0 :: p, .un _ _ _ _ a, h
  | 0 :: p, .word _ _ _ _ a _ _ _ _ _, h
  | 0 :: 0 :: p, .shell _ _ _ _ _ _ a _ _ _ _ _ _, h => shadow p a h
  | (k+1) :: p, .word _ _ _ _ _ m _ _ _ as, h
  | (k+1) :: p, .shell _ _ _ _ _ _ _ m _ _ _ _ as, h => by
    dsimp only [atC, QPBXTC.CLEx.toL, QPBXEncG.atP] at h ⊢
    split at h
    · rename_i hk
      rw [dite_eq_left hk]
      exact shadow p (as ⟨k,hk⟩) h
    · cases h

private theorem first {p q s : Path} {k l : ℕ}
    (h : p ++ k :: s <+: q) (h' : p ++ [l] <+: q) : k = l := by
  have he : p ++ [k] <+: q := (show p ++ [k] <+: p ++ k :: s from
    ⟨s, by simp [List.append_assoc]⟩).trans h
  simpa using (List.prefix_of_prefix_length_le he h' (by simp)).eq_of_length (by simp)

theorem below_address {b : QPBXTC.CLEx L} {q : Path} :
    ∀ (a : QPBXTC.CLEx L) (pos p : Path), atC a p = some b → q ∈ addresses a pos →
      pos ++ p <+: q → pos ++ p ≠ q → q ∈ addresses b (pos ++ p)
  | a, _, [], h, hq, _, _ => by rw [atC_nil] at h; cases h; simpa using hq
  | .opq _, _, _ :: _, h, _, _, _ | .un .., _, (_+1) :: _, h, _, _, _
  | .shell .., _, [0], h, _, _, _ | .shell .., _, 0 :: (_+1) :: _, h, _, _, _ => by simp only [atC,reduceCtorEq] at h
  | .un _ _ _ _ a, pos, 0 :: p, h, hq, he, hn => by
    have hh : (pos ++ [0]) ++ p = pos ++ 0::p := by rw [List.append_assoc]; rfl
    rw [← hh] at he hn ⊢
    exact below_address a _ p h hq he hn
  | .word _ _ _ _ a _ _ _ _ _, pos, 0 :: p, h, hq, he, hn => by
    rw [addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · have hh : (pos ++ [0]) ++ p = pos ++ 0::p := by rw [List.append_assoc]; rfl
      rw [← hh] at he hn ⊢
      exact below_address a _ p h hq he hn
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      obtain ⟨_,hk⟩ := descends _ _ _ hi
      have := first he ((List.prefix_append _ _).trans hk)
      omega
  | .word _ _ _ _ _ m _ _ _ as, pos, (k+1) :: p, h, hq, he, hn => by
    rw [addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨_,hk⟩ := descends _ _ _ hq
      have := first he ((List.prefix_append _ _).trans hk)
      omega
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      obtain ⟨_,hk⟩ := descends _ _ _ hi
      have hki := Nat.succ.inj (first he ((List.prefix_append _ _).trans hk))
      subst k
      dsimp only [atC] at h; rw [dite_eq_left i.isLt] at h
      have hh : (pos ++ [i.val+1]) ++ p = pos ++ (i.val+1)::p := by rw [List.append_assoc]; rfl
      rw [← hh] at he hn ⊢
      exact below_address (as i) _ p h hi he hn
  | .shell _ _ _ _ _ _ a _ _ _ _ _ _, pos, 0 :: 0 :: p, h, hq, he, hn => by
    rw [addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · have hh : (pos ++ [0,0]) ++ p = pos ++ 0::0::p := by rw [List.append_assoc]; rfl
      rw [← hh] at he hn ⊢
      exact below_address a _ p h hq he hn
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      have hp : pos ++ [i.val+1] <+: q := by
        rcases mem_insert.mp hi with rfl | hi
        · exact List.prefix_refl _
        · obtain ⟨_,hk⟩ := descends _ _ _ hi
          exact (List.prefix_append _ _).trans hk
      have := first he hp
      omega
  | .shell _ _ _ _ _ _ _ m _ _ _ _ as, pos, (k+1) :: p, h, hq, he, hn => by
    rw [addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨_,hk⟩ := descends _ _ _ hq
      have hh : pos ++ [0] <+: pos ++ [0,0] := ⟨[0],by simp [List.append_assoc]⟩
      have := first he (hh.trans ((List.prefix_append _ _).trans hk))
      omega
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      rcases mem_insert.mp hi with rfl | hi
      · have hle := he.length_le
        exact (hn (he.eq_of_length (by simp at hle ⊢; omega))).elim
      · obtain ⟨_,hk⟩ := descends _ _ _ hi
        have hki := Nat.succ.inj (first he ((List.prefix_append _ _).trans hk))
        subst k
        dsimp only [atC] at h; rw [dite_eq_left i.isLt] at h
        have hh : (pos ++ [i.val+1]) ++ p = pos ++ (i.val+1)::p := by rw [List.append_assoc]; rfl
        rw [← hh] at he hn ⊢
        exact below_address (as i) _ p h hi he hn

end QAEncoder.Launch
