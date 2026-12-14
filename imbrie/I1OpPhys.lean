import imbrie.PXState

/-!
# I1OpPhys: physical values `S^* F S` and the conjugation identity

Source: `imbrie/formal_run.md` §3.1 Lemma F (ii) ("the physical value of a record that exists
before a commit is unchanged by the commit: `(T_BS)^*(T_BFT_B^*)(T_BS) = S^*FS`").

* `phys`: the physical value `S^* F S` of an operator `F` in the frame `S` of a state `X`.
* `conj_phys`: the algebra of Lemma F (ii): `(T S)^* (T F T^*) (T S) = S^* F S` when `T^* T = 1`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1OpPhys

open MBL

variable {L : ℕ}

/-- The physical value `S^* F S` of an operator in the frame `S` of a state. -/
def phys (X : PX.State L) (F : Op L) : Op L := star (X.S : Op L) * F * (X.S : Op L)

/-- The algebra of Lemma F (ii). -/
theorem conj_phys (S T F : Op L) (hT : star T * T = 1) :
    star (T * S) * (T * F * star T) * (T * S) = star S * F * S := by
  rw [star_mul]
  calc star S * star T * (T * F * star T) * (T * S) =
        star S * (star T * T) * F * (star T * T) * S := by
        simp only [mul_assoc]
    _ = star S * F * S := by
        rw [hT]
        simp only [mul_one]

end I1OpPhys
