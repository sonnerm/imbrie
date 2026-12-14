import imbrie.QATailTagged
import imbrie.QFClsTrS
import imbrie.QPBXTermsC
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QRL6

/-! # The generator and connector positions reached by a frame -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open QUBxTree QUY1Tree QPBXTC

namespace QATail

open QFClsTrS Seed
variable {L : ℕ} {R : Seed.Rel L} {t : AT}

def Aligned (R : Seed.Rel L) (t : AT) (e : CEx L) : Prop :=
  TF R t e ∨ ∃ l, TFG R t (e :: l)

theorem generator {l : List (CEx L)} (h : TFG R t l) (k : Fin l.length) :
    ∃ y, sub t (List.replicate k.val 2) = some y ∧ Aligned R y (l.get k) := by
  induction l generalizing t with
  | nil => exact k.elim0
  | cons a l ih =>
    cases k with
    | mk n hn =>
      cases n with
      | zero => exact ⟨t,rfl,.inr ⟨_,h⟩⟩
      | succ n =>
        cases h with
        | cons _ _ hr =>
          rw [List.replicate_succ]
          exact ih hr ⟨n, Nat.lt_of_succ_lt_succ hn⟩

theorem connector {l : List (CEx L)} (h : TFC R t l) (k : Fin l.length) :
    ∃ y, sub t (List.replicate k.val 1 ++ [0]) = some y ∧ TF R y (l.get k) := by
  induction l generalizing t with
  | nil => exact k.elim0
  | cons a l ih =>
    cases h with
    | cons ha hr =>
      cases k with
      | mk n hn =>
        cases n with
        | zero => exact ⟨_,rfl,ha⟩
        | succ n =>
          rw [List.replicate_succ]
          exact ih hr ⟨n, Nat.lt_of_succ_lt_succ hn⟩

theorem generator_at {n : ℕ} {as : Fin n → CEx L} (h : TFG R t (List.ofFn as)) (k : Fin n) :
    ∃ y, sub t (List.replicate k.val 2) = some y ∧ Aligned R y (as k) := by
  simpa using generator h ⟨k.val, by simp⟩

theorem connector_at {n : ℕ} {as : Fin n → CEx L} (h : TFC R t (List.ofFn as)) (k : Fin n) :
    ∃ y, sub t (List.replicate k.val 1 ++ [0]) = some y ∧ TF R y (as k) := by
  simpa using connector h ⟨k.val, by simp⟩

def offset : Frame L → List ℕ
  | .un k _ _ _ => QRL6.ukOff k
  | .wseed .. => [0]
  | .wgen _ _ _ _ _ _ _ _ _ _ k => 1 :: List.replicate k.val 2
  | .sprin .. => [0]
  | .sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k => 1 :: (List.replicate k.val 1 ++ [0])

def steps (fs : List (Frame L)) := (fs.map offset).flatten

def Live (t : AT) : Prop := ∃ n y, child t n = some y

theorem leaf_dead {k : LK} {m d : ℕ} {iv : Finset ℕ} : ¬ Live (.leaf k m d iv) := by
  rintro ⟨n,u,hu⟩
  cases n <;> simp [child] at hu

end QATail
