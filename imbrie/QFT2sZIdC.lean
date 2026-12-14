import imbrie.QULkBox
import imbrie.QULdF3

/-! # QFT2sZIdC · Part C: the class zone box `KmC … 0 4000` lies inside the point box `KmBg … 833 0`

Log: `QF_T2S_ZID_log.md`. New file. Monotonicity of the depths `dK`, `dKm` and of `pF` in the pass increment
(`dK_mono`, `dKm_mono`, `pF_mono`); `inner` is antitone in the depth, so the class box `KmC … 0 4000` is the SMALLER one
against the point box `KmBg … 833 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace QFT2sZIdC

theorem dK_mono (r0 : ℕ) (p p' g gd : ℕ → ℕ) (h : ∀ k, p k ≤ p' k) :
    ∀ k, QULk.dK r0 p g gd k ≤ QULk.dK r0 p' g gd k
  | 0 => le_rfl
  | k + 1 => by
    have h1 := dK_mono r0 p p' g gd h k
    have h2 := h k
    show max (QULk.dK r0 p g gd k) (gd k) + p k + 2 * g k ≤ max (QULk.dK r0 p' g gd k) (gd k) + p' k + 2 * g k
    have h3 : max (QULk.dK r0 p g gd k) (gd k) ≤ max (QULk.dK r0 p' g gd k) (gd k) := max_le_max h1 le_rfl
    omega

theorem dKm_mono (r0 : ℕ) (p p' g gd : ℕ → ℕ) (h : ∀ k, p k ≤ p' k) (k : ℕ) :
    QULk.dKm r0 p g gd k ≤ QULk.dKm r0 p' g gd k := by
  have h1 := dK_mono r0 p p' g gd h k
  have h2 := h k
  have h3 : max (QULk.dK r0 p g gd k) (gd k) ≤ max (QULk.dK r0 p' g gd k) (gd k) := max_le_max h1 le_rfl
  show max (QULk.dK r0 p g gd k) (gd k) + p k ≤ max (QULk.dK r0 p' g gd k) (gd k) + p' k
  omega

theorem pF_mono {cp cp' : ℕ} (h : cp ≤ cp') (k : ℕ) : QULd.pF cp k ≤ QULd.pF cp' k :=
  Nat.mul_le_mul_right _ h

end QFT2sZIdC
