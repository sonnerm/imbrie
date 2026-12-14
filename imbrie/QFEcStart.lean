import imbrie.QFEcFrz
import imbrie.QRS4CInv
import imbrie.I1RLDefs
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEcStart · the structural part of `QFEcFrz.Start` at the all-frozen pair of a generic formal row

Round four, track `engcore`, task `ec5-start` (probe). New file; nothing existing is edited.

* (a) `startStYm_no_table`, `fstartY_no_table`, `start_no_table`: no atom of the canonical start is a table.
* (b) `two_rA_zero`, `two_rB_zero`: the start state of the all-frozen two-run is the canonical start.
* (c) `inv_ledger_irrel`, `start_ledger_irrel`: at a state without table atoms the invariant does not read
  the ledger, so `Start` does not depend on the ledger.
* (d) `start_iso`: the two starts correspond (by `PX.LR.locRel_fstartY`).
* (e) `start_diag`: `Start` at `y = x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcStart

open MBL ImbrieModel PX PX.PW I1RLDefs QUNear QUO2aRun QUO2a QRS4C QFEcFrz

variable {L : ℕ}

/-! ## (a) no table at the start -/

/-- No atom of the canonical start `startStYm` is a table: the kinds are `bare` (the `inl` family)
and `pos` (the `inr` family, `kindR … (.inr i)`). -/
theorem startStYm_no_table (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) (j : (PX.FC.startStYm P n μ ω o L plus).aIdx) :
    ¬ ((PX.FC.startStYm P n μ ω o L plus).atom j).IsTable := by
  rintro ⟨K, r, hk⟩
  rcases j with (b | b) | i
  · cases (show AtomKind.bare _ = AtomKind.table K r from hk)
  · cases (show AtomKind.bare _ = AtomKind.table K r from hk)
  · cases (show AtomKind.pos _ _ _ _ = AtomKind.table K r from hk)

/-- The same for `fstartY`, the canonical formal start with a free mask. -/
theorem fstartY_no_table (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) (j : (PX.FC.fstartY P n μ ω o L plus).st.aIdx) :
    ¬ ((PX.FC.fstartY P n μ ω o L plus).st.atom j).IsTable :=
  startStYm_no_table P n μ ω o L plus j

/-- **(a)** No atom of the start of a formal row is a table. -/
theorem start_no_table (ρ : QPFRow.FormalRow) (y : ρ.κ → ℝ) (j : (QPFRow.start ρ y).st.aIdx) :
    ¬ ((QPFRow.start ρ y).st.atom j).IsTable :=
  fstartY_no_table _ _ _ _ _ _ _ j

/-! ## (b) the start of the two-run -/

theorem two_rA_zero (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) :
    ((two ρ cn p x y).rA 0).Y = QPFRow.start ρ x := rfl

theorem two_rB_zero (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) :
    ((two ρ cn p x y).rB 0).Y = QPFRow.start ρ y := rfl

/-! ## (c) the ledger is irrelevant at a state without table atoms -/

theorem aBd_ledger_irrel {W ε us : ℝ} {κ : Type} {φ : κ → Fin L → ℝ} {Y : GState L}
    (hY : ∀ j, ¬ (Y.st.atom j).IsTable) (tb tb' : κ → Y.st.aIdx → ℝ) (c : κ) (j : Y.st.aIdx) :
    aBd W ε us φ Y tb c j = aBd W ε us φ Y tb' c j := by
  rw [aBd_ntab (hY j), aBd_ntab (hY j)]

/-- **(c)** At a state with no table atom the invariant does not read the ledger. -/
theorem inv_ledger_irrel {W ε us : ℝ} {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (σ : Sec) {Y Y' : GState L} (hY : ∀ j, ¬ (Y.st.atom j).IsTable) (tb tb' : κ → Y.st.aIdx → ℝ)
    (e : LocIso (UL L) Y Y') :
    Inv W ε us S φ dv σ tb e ↔ Inv W ε us S φ dv σ tb' e := by
  constructor
  · rintro ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨ua, uo, up, h1, h2, h3, h4, h5, h6,
      fun c hc j => (h7 c hc j).trans (le_of_eq (aBd_ledger_irrel hY tb tb' c j)), h8, h9, h10, h11, h12⟩
  · rintro ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨ua, uo, up, h1, h2, h3, h4, h5, h6,
      fun c hc j => (h7 c hc j).trans (le_of_eq (aBd_ledger_irrel hY tb' tb c j)), h8, h9, h10, h11, h12⟩

/-- **(c), corollary.** `Start` at the all-frozen pair of a generic row does not depend on the ledger. -/
theorem start_ledger_irrel (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ)
    (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin ρ.L → ℝ) (dv : κ → ℝ) (σ0 : Sec)
    (Λ Λ' : TLedg (two ρ cn p x y) κ) :
    Start (two ρ cn p x y) W ε us S φ dv σ0 Λ ↔ Start (two ρ cn p x y) W ε us S φ dv σ0 Λ' := by
  have hY : ∀ j, ¬ (((two ρ cn p x y).rA 0).Y.st.atom j).IsTable := fun j => start_no_table ρ x j
  constructor
  · rintro ⟨e0, h⟩
    exact ⟨e0, (inv_ledger_irrel S φ dv σ0 hY _ _ e0).1 h⟩
  · rintro ⟨e0, h⟩
    exact ⟨e0, (inv_ledger_irrel S φ dv σ0 hY _ _ e0).2 h⟩

/-! ## (d) the two starts correspond -/

/-- **(d)** The two starts of the all-frozen pair of a generic row are `LocIso`-related, by LR1
(`PX.LR.locRel_fstartY`): `SB.K` of the two parameter sets agree (both are `ρ.F.Pr ρ.γ (ρ.emb _)`) and the
masks are the same function `ρ.mask`; both are `rfl` at a generic row. -/
theorem start_iso (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) :
    Nonempty (LocIso (UL ρ.L) ((two ρ cn p x y).rA 0).Y ((two ρ cn p x y).rB 0).Y) :=
  PX.LR.locRel_fstartY (P := (QPFRow.W ρ x).P) (P' := (QPFRow.W ρ y).P) rfl (fun _ => rfl) (UL ρ.L)

/-! ## (e) the diagonal -/

/-- **(e)** At `y = x` the start condition holds at every ledger, with the identity correspondence. -/
theorem start_diag (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x : ρ.κ → ℝ)
    {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type} (S : Finset κ) (φ : κ → Fin ρ.L → ℝ)
    (dv : κ → ℝ) {σ0 : Sec} (ha : 0 ≤ σ0.a) (ho : 0 ≤ σ0.o) (hp : 0 ≤ σ0.p)
    (Λ : TLedg (two ρ cn p x x) κ) :
    Start (two ρ cn p x x) W ε us S φ dv σ0 Λ :=
  ⟨LocIso.refl (UL ρ.L) ((two ρ cn p x x).rA 0).Y,
    inv_refl hW hε S φ dv ha ho hp _ _ (fun c j h => absurd h (start_no_table ρ x j))⟩

end QFEcStart
