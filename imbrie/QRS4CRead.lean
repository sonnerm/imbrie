import imbrie.I1RLDefs
import imbrie.QUCoreStep
import imbrie.QUNearDef

/-! # QRS4CRead · W2: read moves from the norm invariant, and blindness -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW

namespace QRS4C
open QUCore I1RLDefs QUNear

/-- The read moves by at most twice the operator-norm move. -/
theorem dd_sub_le {L : ℕ} (A A' : Op L) (u v : Config L) :
    |dd A' u v - dd A u v| ≤ 2 * ‖A' - A‖ := by
  have h1 : dd A' u v - dd A u v = ((A' - A) u u).re - ((A' - A) v v).re := by
    simp only [dd, Matrix.sub_apply, Complex.sub_re]; ring
  rw [h1]
  have hu : |((A' - A) u u).re| ≤ ‖A' - A‖ :=
    (Complex.abs_re_le_norm _).trans (QUP4Mat.norm_entry_le _ u u)
  have hv : |((A' - A) v v).re| ≤ ‖A' - A‖ :=
    (Complex.abs_re_le_norm _).trans (QUP4Mat.norm_entry_le _ v v)
  calc _ ≤ |((A' - A) u u).re| + |((A' - A) v v).re| := abs_sub _ _
    _ ≤ _ := by linarith

theorem readMove_of_inv {L : ℕ} {Y Y' : GState L} (e : LocIso (UL L) Y Y') {κ : Type*} (S : Finset κ)
    (ua : κ → Y.st.aIdx → ℝ) (dv : κ → ℝ) (u v : Config L)
    (hI1 : ∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, ua c j * dv c) :
    ∀ j, |dd (Y'.st.atom (eaU e j)).op u v - dd (Y.st.atom j).op u v| ≤ ∑ c ∈ S, 2 * ua c j * dv c := by
  intro j
  refine (dd_sub_le _ _ u v).trans ?_
  have := mul_le_mul_of_nonneg_left (hI1 j) (by norm_num : (0:ℝ) ≤ 2)
  rw [Finset.mul_sum] at this
  simpa [mul_assoc] using this

theorem readMove_blind {L : ℕ} {Y Y' : GState L} (e : LocIso (UL L) Y Y') (u v : Config L)
    (j : Y.st.aIdx) (h : dd (Y.st.atom j).op u v = 0) (h' : dd (Y'.st.atom (eaU e j)).op u v = 0) :
    |dd (Y'.st.atom (eaU e j)).op u v - dd (Y.st.atom j).op u v| ≤ 0 := by
  rw [h, h']; simp

end QRS4C
