import imbrie.QPFRowRad

/-! # Joint pair agreement off the pivot set -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPFRowRad

namespace QAPair

theorem joint_off {κ ι : Type} [Fintype κ] {D : Set (κ → ℝ)}
    {b : κ → Option ι} {x y : κ → ℝ} (h : JointP D b x y) :
    ∀ k, k ∉ QPDR.piv b → x k = y k := by
  obtain ⟨_,_,u,_,rfl⟩ := h
  intro k hk
  cases he : b k with
  | some i => exact (hk (by simp [QPDR.piv, he])).elim
  | none => simp [SLRows.dilB, he]

end QAPair
