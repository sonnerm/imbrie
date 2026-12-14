import imbrie.QATestsReach
import imbrie.FCPass
import imbrie.SBStart

/-! # Trimmed hard visits and ordinary word seed bookings -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.SB
open Birth.Geometry (Ival)

variable {L : ℕ} {μ : ℤ → Bool}

/-- Trim any overhang beyond the volume, keeping exactly the same
physical buffer and its hard visits. -/
theorem trim_visit {V : Ival} (ha : ∃ a : Fin L, (a.val : ℤ) = V.lo)
    (hm : ∀ x : Fin L, V.lo ≤ x.val → (x.val : ℤ) ≤ V.hi → μ x.val = true) :
    ∃ U, HardVisit L μ U ∧ U.len ≤ V.len ∧ buf (L := L) U = buf V := by
  obtain ⟨a,ha⟩ := ha
  let U : Ival := ⟨V.lo, min V.span (L - 1 - a.val)⟩
  have ul : U.lo = V.lo := rfl
  have uh : U.hi = V.lo + min V.span (L - 1 - a.val) := rfl
  have vh : V.hi = V.lo + V.span := rfl
  refine ⟨U, ⟨by omega, by omega, ?_⟩, ?_, ?_⟩
  · intro y h₀ h₁
    let x : Fin L := ⟨y.toNat, by omega⟩
    have he : (x.val : ℤ) = y := by dsimp only [x]; omega
    rw [zero_add, ← he]
    exact hm x (by omega) (by omega)
  · exact Nat.add_le_add_right (min_le_left _ _) _
  · ext x
    rw [SB.w_mem_buf, SB.w_mem_buf]
    omega

/-- A residue or long seed is never an ordinary word. -/
theorem ordinary_seed_book {P : PX.Params} {X : State L} {π : I1WPass.Prim X}
    {lng : X.ord.idx → Prop} (w : FC.OWord P X π lng) :
    FC.sBook P X π lng w.1.2.1.1 = (X.ord.entry w.1.2.1.1.1.1).book := by
  obtain ⟨⟨m,⟨⟨⟨⟨i,κ⟩,hv⟩,a⟩,hr⟩⟩,hk⟩ := w
  cases κ <;> first | rfl | cases hk

end QATests
