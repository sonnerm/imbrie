import imbrie.RUDefs

/-! # RU · `FrameExp` of a frame product

* `frameExp_of_frameProduct`: a product of exponentials of skew interval interactions bounded at
  rate `λ` by `ℓ j` has `FrameExp` with `ℓ₀ = Σ_{j<n} ℓ j` (`frameProduct_expansion`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset NormedSpace

namespace PX.RU

open MBL Matrix

/-! ## `FrameExp` -/

theorem frameExp_of_frameProduct {L : ℕ} {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → BoundedMBL.Interaction L (κ j)) (V : ℕ → unitaryGroup (Config L) ℂ)
    (ℓ : ℕ → ℝ) (m : ℕ) {lam : ℝ}
    (ints : ∀ j < m, (A j).Intervals) (hℓ : ∀ j < m, 0 ≤ ℓ j)
    (bounds : ∀ j < m, (A j).Bounded lam (ℓ j))
    (frame : ∀ j < m, (V j : Op L) = exp (A j).total)
    (skew : ∀ j < m, star (A j).total = -(A j).total) :
    FrameExp (BoundedMBL.frameProduct V m) lam (∑ j ∈ Finset.range m, ℓ j) :=
  ⟨sum_nonneg fun j hj => hℓ j (mem_range.1 hj), fun _ _ _ _ h1 h2 hx =>
    BoundedMBL.frameProduct_expansion A V ℓ m hx ints hℓ (fun j hj => (bounds j hj).weaken h2)
      frame skew h1⟩

end PX.RU
