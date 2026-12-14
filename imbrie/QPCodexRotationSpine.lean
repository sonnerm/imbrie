import imbrie.QPCodexRotationMask
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRuleClock
import imbrie.QPCodexCellRule

/-! # Rotation clocks above the last word of a carried record

An ordinary or pending record acquires one enclosing conjugation per strong
step. Reading these steps backwards from the record clock reaches its most
recent weak-pass word, or an opaque expression with no exposed history.
Cuts can hide part of this sequence. The root shell has opaque connectors. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXT
open QPBXTC QPCodex.CellRule QPCodex.RotationMask

namespace QPCodex.RotationSpine

variable {L : ℕ}

/-- Follow the record through its unary operations. Each conjugation crosses
one strong step backwards. Return the clock of the first word, or zero at
an opaque end. A general internal shell is also a branching point. -/
def formationClock (b : ℕ) : CEx L → ℕ
  | .tex _ | .res .. | .leaf .. => 0
  | .pinch e | .offd e | .note _ e => formationClock b e
  | .conj _ e => formationClock (b - 1) e
  | .word .. | .shell .. => b

theorem formationClock_le (b : ℕ) : ∀ (e : CEx L), formationClock b e ≤ b
  | .tex _ | .res .. | .leaf .. => Nat.zero_le _
  | .pinch e | .offd e | .note _ e => formationClock_le b e
  | .conj _ e => (formationClock_le (b - 1) e).trans (Nat.sub_le ..)
  | .word .. | .shell .. => le_rfl

/-- All occurrences of a clock lie at one position. The clock may be absent. -/
def SinglePosition (clk : Clocks) (s : ℕ) : Prop :=
  ∃ q, ∀ p, clk p = some s → p = q

private theorem single_of_absent {clk : Clocks} {s : ℕ}
    (h : ∀ p, clk p ≠ some s) : SinglePosition clk s :=
  ⟨[], fun p hp => (h p hp).elim⟩

private theorem single_child {clk : Clocks} {s : ℕ}
    (h0 : clk [] ≠ some s) (hpos : ∀ k p, clk ((k + 1) :: p) ≠ some s)
    (hc : SinglePosition (fun p => clk (0 :: p)) s) : SinglePosition clk s := by
  obtain ⟨q, hq⟩ := hc
  refine ⟨0 :: q, ?_⟩
  rintro (_ | ⟨_ | k, p⟩) hp
  · exact (h0 hp).elim
  · exact congrArg (0 :: ·) (hq p hp)
  · exact (hpos k p hp).elim

/-- At or after the first branching clock, the trace has at most one position
at the queried time. The trace may skip steps along a unary chain. -/
theorem singlePosition_of_formation {T : ℕ → Op L} (cut : Note L → Bool) {b : ℕ}
    (B : ℕ) (hb : b ≤ B) (s : ℕ) :
    ∀ (e : CEx L) (tr : RotationTrace T b e), formationClock B e ≤ s →
      SinglePosition (clockAt cut e tr) s
  | .leaf .., _, _ | .res .., _, _ | .tex .., _, _ =>
      single_of_absent fun _ => by simp [clockAt]
  | .word .., tr, hs | .shell .., tr, hs =>
      single_of_absent fun p hp => (Nat.not_lt_of_ge (hb.trans hs)) (clockAt_lt cut _ tr p s hp)
  | .pinch e, tr, hs | .offd e, tr, hs =>
      single_child (nofun) (fun _ _ => nofun)
        (singlePosition_of_formation cut B hb s e tr hs)
  | .note m e, tr, hs => by
      by_cases hc : cut m
      · exact single_of_absent fun _ => by simp [clockAt, hc]
      · simp only [clockAt, hc, Bool.false_eq_true, ↓reduceIte]
        exact single_child (nofun) (fun _ _ => nofun)
          (singlePosition_of_formation cut B hb s e tr hs)
  | .conj V e, ⟨t, ht, tr⟩, hs => by
      by_cases he : t = s
      · subst s
        refine ⟨[], ?_⟩
        rintro (_ | ⟨_ | k, p⟩) hp
        · rfl
        · exact (Nat.lt_irrefl t (clockAt_lt cut e tr p t hp)).elim
        · cases hp
      · refine single_child ?_ ?_ ?_
        · exact fun h => he (Option.some.inj h)
        · exact fun _ _ h => by cases h
        · exact singlePosition_of_formation cut (B - 1) (by have := ht.down.1; omega) s e tr hs

section Count

variable (clk : Clocks) (cells : Cells L) (U : Finset ℤ) (s : ℕ) (x : Fin L)
local notation "count" => maskCount clk cells U s x

private theorem count_zero (a : LEx L) (p : List ℕ)
    (h : ∀ r, clk (p ++ r) ≠ some s) : count a p = 0 := by
  induction a generalizing p with
  | opq => rfl
  | un k S z z' a ih =>
    have hp : clk p ≠ some s := by simpa using h []
    have hc := ih (p ++ [0]) (fun r => by simpa using h (0 :: r))
    change _ + count a (p ++ [0]) = 0
    rw [hc, Nat.add_zero]
    cases k <;> simp [hp]
  | word c S z z' a m Ss zs zs' as ih ihs =>
    change count a (p ++ [0]) + ∑ k, count (as k) (p ++ [k.val + 1]) = 0
    rw [ih _ (fun r => by simpa using h (0 :: r))]
    simp only [Nat.zero_add]
    exact Finset.sum_eq_zero fun k _ => ihs k _ (fun r => by simpa using h ((k.val + 1) :: r))

private theorem count_one_path (a : LEx L) (p q : List ℕ)
    (h : ∀ r, clk (p ++ r) = some s → r = q) : count a p ≤ 1 := by
  induction a generalizing p q with
  | opq => exact Nat.zero_le _
  | un k S z z' a ih =>
    change _ + count a (p ++ [0]) ≤ 1
    cases q with
    | nil =>
      rw [count_zero clk cells U s x a _ (fun r hr => by
        have := h (0 :: r) (by simpa using hr)
        cases this), Nat.add_zero]
      cases k <;> simp
      split <;> decide
    | cons i q =>
      have hp : clk p ≠ some s := fun hp => by
        have := h [] (by simpa using hp)
        cases this
      have hc := ih (p ++ [0]) q fun r hr => (List.cons.inj (h (0 :: r) (by simpa using hr))).2
      cases k <;> simpa [hp] using hc
  | word c S z z' a m Ss zs zs' as ih ihs =>
    change count a (p ++ [0]) + ∑ k, count (as k) (p ++ [k.val + 1]) ≤ 1
    cases q with
    | nil =>
      have hz (i : ℕ) (e : LEx L) : count e (p ++ [i]) = 0 :=
        count_zero clk cells U s x e _ fun r hr => by
          have := h (i :: r) (by simpa using hr)
          cases this
      simp [hz]
    | cons i q =>
      have hz {k : ℕ} (hk : k ≠ i) (e : LEx L) : count e (p ++ [k]) = 0 :=
        count_zero clk cells U s x e _ fun r hr =>
          hk (List.cons.inj (h (k :: r) (by simpa using hr))).1
      cases i with
      | zero =>
        have hc := ih (p ++ [0]) q fun r hr => (List.cons.inj (h (0 :: r) (by simpa using hr))).2
        simpa [hz (Nat.succ_ne_zero _)] using hc
      | succ i =>
        rw [hz (Nat.zero_ne_add_one i), Nat.zero_add]
        by_cases hi : i < m
        · let k : Fin m := ⟨i, hi⟩
          rw [Finset.sum_eq_single k]
          · exact ihs k (p ++ [i+1]) q fun r hr => (List.cons.inj (h ((i+1) :: r) (by simpa using hr))).2
          · intro l _ hl
            exact hz (fun he => hl (Fin.ext (Nat.succ.inj he))) _
          · simp
        · rw [Finset.sum_eq_zero (fun k _ => hz (by have := k.isLt; omega) (as k))]
          decide

/-- The mask fold counts every tree occurrence at its address. If the
physical schedule admits only one address, its full mask contributes at
most once, for arbitrary cells, global sites and labelled shadow. -/
theorem maskCount_le_one_of_singlePosition (h : SinglePosition clk s) (a : LEx L) :
    count a [] ≤ 1 := by
  obtain ⟨q, hq⟩ := h
  exact count_one_path clk cells U s x a [] q hq

end Count
end QPCodex.RotationSpine
