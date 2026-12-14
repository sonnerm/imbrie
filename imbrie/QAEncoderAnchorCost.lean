import imbrie.QAEncoderAnchorWalk

/-! Coarse bound on a spine displacement inside a finite ambient set. -/

set_option autoImplicit false

namespace QAEncoder.Anchors

theorem small_walk {d : ℕ} (a : Fin d → ℤ) {H : Finset ℤ} (ha : ∀ i, a i ∈ H) :
    ∀ is : List (Fin d), ∀ c ∈ H, QREBAnc.spineDisp a is c ≤ is.length * Digits.size H
  | [], _, _ => by simp [QREBAnc.spineDisp]
  | i :: is, c, hc => by
    have hh := gap (ha i) hc
    have hi := small_walk a ha is (a i) (ha i)
    rw [QREBAnc.spineDisp,List.length_cons,Nat.succ_mul]
    omega

end QAEncoder.Anchors
