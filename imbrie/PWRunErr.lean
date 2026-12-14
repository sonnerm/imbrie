import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Real.Lemmas

/-! # PW · Tail sum helper (`RunErr.sum_le_tail`)

Provides `sum_le_tail`: a finite set of indices `≥ a` sums a nonnegative summable function to at
most the shifted tail `∑' j, f (j + a)`. -/

noncomputable section
open scoped Classical
open Finset

namespace PX.PW.RunErr

/-- A finite set of grades `≥ a` sums a nonnegative summable `f` to at most the tail. -/
theorem sum_le_tail {f : ℕ → ℝ} (hf0 : ∀ p, 0 ≤ f p) (hf : Summable f) (a : ℕ) (G : Finset ℕ)
    (hG : ∀ p ∈ G, a ≤ p) : ∑ p ∈ G, f p ≤ ∑' j : ℕ, f (j + a) := by
  have hinj : Set.InjOn (fun p => p - a) G := by
    intro x hx y hy h
    have := hG x hx; have := hG y hy
    simp only at h; omega
  calc ∑ p ∈ G, f p = ∑ p ∈ G, f ((p - a) + a) :=
        sum_congr rfl fun p hp => by rw [Nat.sub_add_cancel (hG p hp)]
    _ = ∑ j ∈ G.image (fun p => p - a), f (j + a) := by rw [sum_image hinj]
    _ ≤ ∑' j : ℕ, f (j + a) :=
        ((summable_nat_add_iff a).2 hf).sum_le_tsum _ fun j _ => hf0 _

end PX.PW.RunErr
