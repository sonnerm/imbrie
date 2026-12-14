import imbrie.I1TAdmOp
import imbrie.I1FTens

/-!
# I1WTSupp: working-frame locality from physical locality — worker T8, stage W-4/W-5

Source: T5's frame split `I1TAdmOp.frame_split` (from (F-a)). Log: `imbrie/I1WT_log.md` §6.

* `unphys_loc`, `loc_of_phys`: with (F-a), an operator local on a union of cells in physical values is
  local there in the working frame (the converse of T5's `physLoc_of`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WTSupp

open MBL PX I1FTens

variable {L : ℕ}

/-! ## Working-frame locality from physical locality -/

/-- The converse of `I1UBirth.phys_loc`: if the frame splits as `W₁W₂` over `X`, an operator local on `X`
stays local on `X` when conjugated back to the working frame. -/
theorem unphys_loc {X : Finset (Fin L)} {M V W₁ W₂ : Op L} (hM : Loc X M) (hV : V = W₁ * W₂)
    (hU₂ : I1UGate.IsU W₂) (hW₁ : Loc X W₁) (hW₂ : Loc Xᶜ W₂) : Loc X (V * M * star V) := by
  subst hV
  have hc : Commute W₂ M := hW₂.commute hM disjoint_compl_left
  have e : W₁ * W₂ * M * star (W₁ * W₂) = W₁ * M * star W₁ := by
    calc W₁ * W₂ * M * star (W₁ * W₂) = W₁ * (W₂ * M) * (star W₂ * star W₁) := by
          rw [star_mul]
          simp only [mul_assoc]
      _ = W₁ * (M * W₂) * (star W₂ * star W₁) := by rw [hc.eq]
      _ = W₁ * M * (W₂ * star W₂) * star W₁ := by simp only [mul_assoc]
      _ = W₁ * M * star W₁ := by rw [hU₂.2, mul_one]
  rw [e]
  exact (hW₁.mul hM).mul (I1UGate.loc_star hW₁)

/-- **With (F-a), physical locality on the cells of a booking gives working-frame locality there.** -/
theorem loc_of_phys (X : State L) (hA : I1VFrame.FA X) (bk : Finset (Fin X.part.n)) {A : Op L}
    (h : Loc (X.part.phys bk) (I1OpPhys.phys X A)) : Loc (X.part.phys bk) A := by
  obtain ⟨W₁, W₂, hV, hU, h1, h2⟩ := I1TAdmOp.frame_split X hA bk
  have h2' : (X.S : Op L) * star (X.S : Op L) = 1 := I1VFrame.S_mul_star X
  have e : A = (X.S : Op L) * I1OpPhys.phys X A * star (X.S : Op L) := by
    show A = (X.S : Op L) * (star (X.S : Op L) * A * (X.S : Op L)) * star (X.S : Op L)
    simp only [mul_assoc]
    rw [h2', mul_one, ← mul_assoc, h2', one_mul]
  rw [e]
  exact unphys_loc h hV hU h1 h2

end I1WTSupp
