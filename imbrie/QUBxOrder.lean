import imbrie.QPT2CatCode

/-! # QUBxOrder · bit-length bound for `QPT2Cat.nbits`

Round QA against upstream (2026-12-07), package **QUBx**. Log: `imbrie/QU_Bx_log.md` §4.

Proves `lt_pow_of_nbits_le`: if `QPT2Cat.nbits m ≤ k` then `m < 2 ^ k`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QPT2Cat

namespace QUBxOrder

theorem lt_pow_of_nbits_le : ∀ (m k : ℕ), nbits m ≤ k → m < 2 ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk
    cases m with
    | zero => exact Nat.two_pow_pos k
    | succ m =>
      rw [nbits] at hk
      cases k with
      | zero => omega
      | succ k =>
        have := ih ((m + 1) / 2) (by omega) k (by omega)
        rw [pow_succ]
        omega

end QUBxOrder
