import imbrie.QRM7

/-! # QRM7W10S · M7 W10: the frozen sub-statements of the route after repair (R)

Log: `QR_M7_CORESR_log.md` §4; route `QR_M7_W10_log.md` §4. New file; no existing file edited. Frozen
2026-12-09 (night) by the CORESR round. Each is proved in its own file:

* `W10BinCountStmt` (pure): the per-component, per-dyadic-bin grid count with the point ply `18` and the
  projected length `⌈g/4⌉` (`ProjLenR` at `C = 4`). Proof file `QRM7W10A.lean`.
* `W10PackSumStmt` (pure): the dyadic packing sum. If `#{u : 2^m ≤ M u} · A · 2^{(13/10) m} ≤ R` for all `m`,
  then `Σ M (log₂ M + 1) ≤ 80 R / A` and `Σ M^{6/5} ≤ 40 R / A`. Proof file `QRM7W10B.lean`.
* `PiLipStmt`: `piS` through the root cell map is 1-Lipschitz on `[0, L)`. Proof file `QRM7W10C.lean`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRM7

/-- **W10, pure bin count** (frozen). Copies `V` with grades `g > 144`, each charged to a component `c v ∈ U`;
its projected point `p v` lies in the component's projected window `[P0 u, P0 u + W u]`; around `p v` the
copy's projected hull contains an interval of length `⌈g v / 4⌉`; at most `18` copies of one dyadic bin
have hulls through any projected point; `g v ≤ X (c v)`. Then the total grade is at most
`Σ_u (144 W_u log₂ X_u + 216 X_u)`. -/
def W10BinCountStmt : Prop :=
  ∀ (α β : Type) (V : Finset α) (U : Finset β) (g : α → ℕ) (c : α → β) (p : α → ℕ)
    (hull : α → ℕ → Prop) (P0 W X : β → ℕ),
    (∀ v ∈ V, c v ∈ U) →
    (∀ v ∈ V, P0 (c v) ≤ p v ∧ p v ≤ P0 (c v) + W (c v)) →
    (∀ v ∈ V, ∃ a a' : ℕ, a ≤ p v ∧ p v ≤ a' ∧ (g v + 3) / 4 ≤ a' - a ∧ ∀ u, a ≤ u → u ≤ a' → hull v u) →
    (∀ u b : ℕ, (V.filter fun v => Nat.log 2 (g v) = b ∧ hull v u).card ≤ 18) →
    (∀ v ∈ V, 144 < g v ∧ g v ≤ X (c v)) →
    ∑ v ∈ V, g v ≤ ∑ u ∈ U, (144 * W u * Nat.log 2 (X u) + 216 * X u)

/-- **W10, pure packing sum** (frozen). Components `U` with maxima `M u ≥ 1` packed at power `13/10`. -/
def W10PackSumStmt : Prop :=
  ∀ (β : Type) (U : Finset β) (M : β → ℕ) (R A : ℝ), 0 < A →
    (∀ u ∈ U, 1 ≤ M u) →
    (∀ m : ℕ, ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * (A * (2 : ℝ) ^ ((13 / 10 : ℝ) * m)) ≤ R) →
    (∑ u ∈ U, (M u : ℝ) * ((Nat.log 2 (M u) : ℝ) + 1) ≤ 80 * R / A) ∧
      ∑ u ∈ U, (M u : ℝ) ^ (6 / 5 : ℝ) ≤ 40 * R / A

/-- **`piS` is 1-Lipschitz on `[0, L)`** (frozen). -/
def PiLipStmt : Prop :=
  ∀ (L : ℕ) (X : State L) (O : Finset ℕ) (x x' : ℤ), 0 ≤ x → x ≤ x' → x' < (L : ℤ) →
    piS (QUY1Tree.rootCell X) O x' ≤ piS (QUY1Tree.rootCell X) O x + (x' - x).toNat

end QRM7
