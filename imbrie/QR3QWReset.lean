import imbrie.QPBXEncFChk

/-! # What a slot reads from an incoming difference of labels

The guide and its orientation are fixed. A slot compares the incoming label with its
target on its window. Reading a site erases the difference there. The change in window
bits depends on the hull of the entire mismatch set at that read.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPT2Code QPBXT QPBXEncF QPBXFlow

namespace QR3P

private theorem mem_charge (r : ℤ → Bool) (W T : Finset ℤ) (x : ℤ) :
    x ∈ chargeOf r W T ↔ x ∈ W ∧ r x ≠ decide (x ∈ T) := Finset.mem_filter

/-- Toggling stale sites changes precisely the mismatches at stale sites in the slot. -/
theorem chargeOf_stale (r : ℤ → Bool) (D W T : Finset ℤ) :
    chargeOf (flipSet r D) W T = symmDiff (chargeOf r W T) (D ∩ W) := by
  ext x
  simp only [Finset.mem_symmDiff, mem_charge, Finset.mem_inter, flipSet]
  by_cases hx : x ∈ W <;> by_cases hd : x ∈ D <;> by_cases ht : x ∈ T <;>
    cases hr : r x <;> simp [hx, hd, ht]

/-- The same read on two labels removes exactly the sites in its window from their difference. -/
theorem stale_after_read (r : ℤ → Bool) (D W T : Finset ℤ) :
    flipSet (flipSet r D) (chargeOf (flipSet r D) W T) =
      flipSet (flipSet r (chargeOf r W T)) (D \ W) := by
  funext x
  simp only [flipSet, mem_charge, Finset.mem_sdiff]
  by_cases hx : x ∈ W <;> by_cases hd : x ∈ D <;> by_cases ht : x ∈ T <;>
    cases hr : r x <;> simp [hx, hd, ht]

/-- If the entire discrepancy is in the entry window, both passes have the same tail
after their first port. Their output labels also agree, even for an arbitrary child. -/
theorem slotF_stale_entry (o : Bool) (c : ℤ) (r : ℤ → Bool) {D W : Finset ℤ}
    (hD : D ⊆ W) (T T' : Finset ℤ)
    (child : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    let A := if o then T' else T
    let base := slotF o c r W T T' child rows
    let changed := slotF o c (flipSet r D) W T T' child rows
    let entry := portOf c (symmDiff (chargeOf r W A) D)
    changed = (entry :: base.1.tail, entry :: base.2.1.tail, base.2.2) := by
  dsimp only
  have hr := stale_after_read r D W (if o then T' else T)
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hD, QPBXEncFChk.flipSet_empty] at hr
  simp only [slotF, hr, List.tail_cons]
  rw [chargeOf_stale, Finset.inter_eq_left.mpr hD]

/-- Exact change of the complete first-pass window cost when the slot absorbs the discrepancy. -/
theorem slotF_stale_window (o : Bool) (c : ℤ) (r : ℤ → Bool) {D W : Finset ℤ}
    (hD : D ⊆ W) (T T' : Finset ℤ)
    (child : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    let B := chargeOf r W (if o then T' else T)
    winL (slotF o c (flipSet r D) W T T' child rows).1 + hullLen B =
      winL (slotF o c r W T T' child rows).1 + hullLen (symmDiff B D) := by
  dsimp only
  rw [slotF_stale_entry o c r hD]
  simp only [slotF, List.tail_cons, winL_cons, winF_portOf]
  omega

end QR3P
