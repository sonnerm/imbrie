import imbrie.QPDRA2
import imbrie.QUT1Ref

/-! # QUDRPair · M3 and M4 in DRA2's pairwise form (`QPDRA2.DRT1HypPair`)

Round QA against upstream, prefix `QUDR` (goal 13). Log: `QU_DR_log.md`.

DRA2 (`QPDRA2`, log `QP_DRA2_log.md`) shows `DRT1HypPair ↔ DRT1HypAe`: the fields `Ft`, `ext` (M3),
`lip` (M2), `der` are equivalent to one pairwise bound of `Fr'' − Λ` on `Dr''` itself.

* `pair_congr`: the pairwise bound only reads the row function on `D`;
* **`freeRowPair_of_Fe`**: DRA2's free-label row for `Fr''` from the bound for `Fe` and `ext`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Set ImbrieModel

namespace QUDRPair

/-- **The pairwise bound reads the row function only on `D`.** -/
theorem pair_congr {κ : Type*} {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g g' : (κ → ℝ) → ℝ} (h : ∀ x ∈ D, g x = g' x) (hp : QPDRA2.PairLip A S β D g') :
    QPDRA2.PairLip A S β D g := by
  intro x hx y hy hr
  rw [h x hx, h y hy]
  exact hp x hx y hy hr

variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ}
variable {par' : I1FRun.Params} {L : ℕ}

/-- **A free-label pairwise row for `Fr''` from the bound for `Fe`** and `ext`. -/
def freeRowPair_of_Fe {r : QPRLK.RowKey''}
    (ext : ∀ x ∈ QPRLK.Dr'' F par' γ L e n r,
      QPRLK.Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x)
    (k₀ : QPT1Price.coords e) (a : ℝ) (a_abs : |a| = 2)
    (pair : QPDRA2.PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {k₀} (fun _ => 2 / 5)
      (QPRLK.Dr'' F par' γ L e n r)
      (fun x => QUT1Ref.Fe F par' γ L e r.1 x - a * x k₀)) :
    QPDRA2.FreeRowPair F γ e r.1 (QPRLK.Dr'' F par' γ L e n r) (QPRLK.Fr'' F par' γ L e n r) :=
  ⟨k₀, a, a_abs, pair_congr (fun x hx => by rw [ext x hx]) pair⟩

end QUDRPair
