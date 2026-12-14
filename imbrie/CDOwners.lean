import imbrie.PJPacking

/-! Owner keys, their boxes, and the packet-level packing bound. -/

namespace ImbrieModel.CD
open Finset

abbrev Key := ℕ × ℤ × ℤ

def scale (e : Key) : ℕ := e.1
def lo (e : Key) : ℤ := e.2.1
def hi (e : Key) : ℤ := e.2.2
def box (e : Key) : Finset ℤ := Icc (lo e) (hi e)

variable {Cp : Type*} [DecidableEq Cp] (wt : Cp → ℕ)

/-- A packet with one fresh leaf and separated terminal anchors has the
packing budget. The terminal span `R` is the width of the owner's halo. -/
theorem packet_packing (term : Finset Cp) (f : Cp) (tag : Cp → ℕ) (anchor : Cp → ℝ)
    (A p left R G top : ℝ) (jmax : {c // c ∈ term})
    (hA : 0 < A) (hp : 1 < p) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hm : ∀ c ∈ term, 1 ≤ tag c)
    (hsep : ∀ c ∈ term, ∀ d ∈ term, c ≠ d →
      A * ((min (tag c) (tag d) : ℕ) : ℝ) ^ p < |anchor c - anchor d|)
    (hx : ∀ c ∈ term, left ≤ anchor c ∧ anchor c ≤ left + R)
    (hmax : ∀ c ∈ term, tag c ≤ tag jmax.1)
    (htop : (tag jmax.1 : ℝ) ≤ top)
    (hw : ∀ c ∈ term, (wt c : ℝ) ≤ G * tag c) :
    ((wt f : ℝ) + ∑ c ∈ term, (wt c : ℝ)) ≤
      wt f + G * (top + p / (p - 1) * R / A) := by
  classical
  have packed := PJPacking.sum_tags_le_sharp (fun c : {c // c ∈ term} => anchor c.1)
    (fun c => tag c.1) (a := left) jmax hA hp hR
    (fun c => hm c.1 c.2)
    (by intro c d h; exact hsep c.1 c.2 d.1 d.2 (fun eq => h (Subtype.ext eq)))
    (fun c => hx c.1 c.2) (fun c => hmax c.1 c.2)
  have split : ∑ c ∈ term, (tag c : ℝ) = (tag jmax.1 : ℝ) +
      ∑ c ∈ (univ : Finset {c // c ∈ term}).erase jmax, (tag c.1 : ℝ) := by
    rw [← Finset.sum_attach term, ← Finset.add_sum_erase _ _ (mem_attach term jmax)]
    rfl
  have hw' : ∑ c ∈ term, (wt c : ℝ) ≤ G * ∑ c ∈ term, (tag c : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum hw
  have ht : ∑ c ∈ term, (tag c : ℝ) ≤ top + p / (p - 1) * R / A := by
    rw [split]
    linarith
  have hh := hw'.trans (mul_le_mul_of_nonneg_left ht hG)
  linarith

end ImbrieModel.CD
