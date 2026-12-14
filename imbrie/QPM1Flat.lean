import imbrie.QPRLT1

/-! # QPM1Flat · entry norm bound and field-line update helper (package M1)

* `norm_entry_le` — an entry of a matrix is bounded by its `L²` operator norm.
* `field_ofBox_update` — along the field line of `k₀ = (y, h)` of a row, the field of the local
  sample at `y` is the line parameter.
-/

set_option autoImplicit false

noncomputable section
open scoped Matrix.Norms.L2Operator
open ImbrieModel

namespace QPM1

/-! ## The diagonal-entry functional -/

section Entry
variable {n : Type} [Fintype n] [DecidableEq n]

/-- An entry of a matrix is bounded by its `L²` operator norm. -/
theorem norm_entry_le (A : Matrix n n ℂ) (u v : n) : ‖A u v‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single v 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le
    ((EuclideanSpace.equiv n ℂ).symm (A.mulVec (EuclideanSpace.single v (1 : ℂ)).ofLp)) u
  refine le_of_eq_of_le ?_ this
  congr 1
  simp

end Entry

/-! ## The field line of a row -/

/-- Along the line of the field coordinate `k₀ = (y, h)` of a row, the field of the local sample
at `y` is the line parameter. -/
theorem field_ofBox_update (e : CD.Key) (z : QPT1Price.coords e → ℝ) (k₀ : QPT1Price.coords e)
    (hk : k₀.1.2 = 0) (t : ℝ) :
    ImbrieModel.field (QPRLT1.ofBox e (Function.update z k₀ t)) k₀.1.1 = t := by
  obtain ⟨⟨y, a⟩, hk₀⟩ := k₀
  dsimp only at hk ⊢
  subst hk
  have hy : y ∈ CD.box e := (Finset.mem_product.mp hk₀).1
  simp only [QPRLT1.ofBox, QPT2Cat.ofSample, ImbrieModel.field, hy, ↓reduceDIte]
  exact Function.update_self ⟨(y, 0), hk₀⟩ t z

end QPM1
