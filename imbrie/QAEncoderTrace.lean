import imbrie.QR3QWReset

/-! # Window accounting by a list of slot reads and changes

The ideal machine follows a physical configuration. A change event keeps
its actual charge, omitted charge, and port cost separately. The only
variable cost is incurred when a slot reads a discrepancy. At that time
the discrepancy is erased on its entire window. This gives an exact sum
of hull lengths, including gaps between different sources of error.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Trace

abbrev Label := ℤ → Bool

inductive Event where
  | read (W T : Finset ℤ)
  | move (A D : Finset ℤ) (bits : ℕ)

abbrev Tape := List Event

def run : Tape → Label → ℕ × Label
  | [], r => (0, r)
  | .read W T :: t, r =>
    let ch := QPBXT.chargeOf r W T
    let a := run t (QPBXT.flipSet r ch)
    (QPBXFlow.hullLen ch + a.1, a.2)
  | .move A _ bits :: t, r =>
    let a := run t (QPBXT.flipSet r A)
    (bits + a.1, a.2)

theorem run_append (s t : Tape) (r : Label) :
    run (s ++ t) r = ((run s r).1 + (run t (run s r).2).1, (run t (run s r).2).2) := by
  induction s generalizing r with
  | nil => simp [run]
  | cons h s ih => cases h <;> simp only [List.cons_append, run, ih, Nat.add_assoc]

/-- The path follows each move in full, and already agrees with every read. -/
def Clean : Tape → Label → Label → Prop
  | [], r, s => r = s
  | .read W T :: t, r, s => QPBXT.chargeOf r W T = ∅ ∧ Clean t r s
  | .move A D _ :: t, r, s => Clean t (QPBXT.flipSet (QPBXT.flipSet r A) D) s

theorem Clean.append {s t : Tape} {r p q : Label} (hs : Clean s r p) (ht : Clean t p q) :
    Clean (s ++ t) r q := by
  induction s generalizing r with
  | nil => exact (show r = p from hs).symm ▸ ht
  | cons h s ih =>
    cases h with
    | read => exact ⟨hs.1, ih hs.2⟩
    | move => exact ih hs

def base : Tape → ℕ
  | [] => 0
  | .read _ _ :: t => base t
  | .move _ _ w :: t => w + base t

theorem base_append (s t : Tape) : base (s ++ t) = base s + base t := by
  induction s with
  | nil => simp [base]
  | cons h s ih => cases h <;> simp only [List.cons_append, base, ih, Nat.add_assoc]

def residual : Tape → Finset ℤ → ℕ × Finset ℤ
  | [], E => (0, E)
  | .read W _ :: t, E =>
    let a := residual t (E \ W)
    (QPBXFlow.hullLen (E ∩ W) + a.1, a.2)
  | .move _ D _ :: t, E => residual t (symmDiff E D)

private theorem move_discrepancy (r : Label) (E A D : Finset ℤ) :
    QPBXT.flipSet (QPBXT.flipSet r E) A =
      QPBXT.flipSet (QPBXT.flipSet (QPBXT.flipSet r A) D) (symmDiff E D) := by
  funext x
  by_cases he : x ∈ E <;> by_cases hd : x ∈ D <;> by_cases ha : x ∈ A <;>
    simp [QPBXT.flipSet, mem_symmDiff, he, hd, ha]

/-- All slot costs are exactly the hulls of the discrepancies at their reads. -/
theorem account {t : Tape} {r q : Label} (h : Clean t r q) (E : Finset ℤ) :
    run t (QPBXT.flipSet r E) = (base t + (residual t E).1, QPBXT.flipSet q (residual t E).2) := by
  induction t generalizing r E with
  | nil =>
    rw [show r = q from h]
    rfl
  | cons e t ih =>
    cases e with
    | read W T =>
      have hc : QPBXT.chargeOf r W T = ∅ := And.left h
      have hx := QR3P.stale_after_read r E W T
      rw [hc, QPBXEncFChk.flipSet_empty] at hx
      have hy := QR3P.chargeOf_stale r E W T
      rw [hc] at hy
      have he : symmDiff (∅ : Finset ℤ) (E ∩ W) = E ∩ W := by ext; simp [mem_symmDiff]
      rw [he] at hy
      rw [hy] at hx
      simp only [run, hx, ih (And.right h), hy, residual, base, Nat.add_left_comm]
    | move A D w =>
      have h' : Clean t (QPBXT.flipSet (QPBXT.flipSet r A) D) q := h
      simp only [run, move_discrepancy r E A D, ih h', residual, base, Nat.add_assoc]

end QAEncoder.Trace
