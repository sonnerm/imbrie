import imbrie.QPBXTCCls
import imbrie.QPRun
import imbrie.QXFinal3

/-! # QRM7W6 · M7 W6 (partial): the index-fixed caps and the preb arithmetic

Round of 2026-12-09 (third M7 round). Log: `QR_M7_log.md` §15. New file.

* `w6_cap_F3g`: at F3g, `a_{b.k+2} ≤ 2·tg b` (`hi_ratio` with `q₊ = 19/10`). A preb node of clock `≤ b.k` has
  grade `< a_{clock+2} ≤ a_{b.k+2} ≤ 2·tg b ≤ 2 M_P` (L6a bracket, `QRL6A`).
* `w6_capsum`: `Σ_P min(n, 2M_P) ≤ 2 Σ_P min(n, M_P)`.
* `w6_row`: the preb total `2 ends · 72 · 2·(1 + ε) n + 6W n` with `ε ≤ 1/100`, `W = 3/20` is `≤ 484 n`
  (`budPrebR_of_sum`'s `T`), so W6 closes from the per-end charging (W4) with room `≈ 193 n`.
The per-end charging itself (copies through an end of `P` cost `≤ 72·cap`) waits for W4 (L6c v2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QXFinal3

namespace QRM7

open PX.FH QPBXTCCls

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **The index-fixed cap at F3g**: `a_{b.k+2} ≤ 2·tg b` (`tg b = a_{b.k+1}`). -/
theorem w6_cap_F3g (b : BirthRec) :
    ((F3g Crec P q).par.a (b.k + 2) : ℝ) ≤ 2 * (tgF (F3g Crec P q) γ b : ℝ) := by
  have h := (F3g Crec P q).par.hi_ratio (b.k + 1)
  have hq : (F3g Crec P q).par.qp = 19 / 10 := rfl
  rw [hq] at h
  have e : tgF (F3g Crec P q) γ b = (F3g Crec P q).par.a (b.k + 1) := rfl
  rw [e]
  have h0 : (0 : ℝ) ≤ ((F3g Crec P q).par.a (b.k + 1) : ℝ) := Nat.cast_nonneg _
  linarith

end F3g

/-- Doubling the caps at most doubles the truncated sum. -/
theorem w6_capsum (Pc : Finset ℕ) (M : ℕ → ℕ) (n : ℕ) :
    ∑ P ∈ Pc, (min n (2 * M P) : ℝ) ≤ 2 * ∑ P ∈ Pc, (min n (M P) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  rcases le_total (n : ℝ) (M P) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith [(Nat.cast_nonneg (M P) : (0 : ℝ) ≤ M P)])]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [min_eq_right h]
    exact min_le_right _ _

/-- **The preb arithmetic**: two ends, `72` per end per unit cap, doubled caps, core sum `(1+ε)n`, stops `6W n`. -/
theorem w6_row {ε W : ℝ} (hε : ε ≤ 1 / 100) (hW : W ≤ 3 / 20) : 2 * 72 * (2 * (1 + ε)) + 6 * W ≤ 484 := by
  nlinarith

end QRM7
