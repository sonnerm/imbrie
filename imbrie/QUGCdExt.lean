import imbrie.QUGCdRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QUDRExt

/-! # QUGCdExt · (H1) also gives the extension `Fr'' = Fe` on `Dr''` (the support route of `QUExt`)

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §2.

`QUDRExt.ext_of_localAdm` needs `QUDRExt.LocalAdm` at every point of `Dr''`; `QUGCdCollar.not_localAdm`
shows it is false at EVERY input of a row of QULa's shape. The support route only needs `AtomSupp` of
the local state at the row's clock (`QUDRExt.ext_of_supp`), which (H1) carries:

* `atomSupp_of_H1`: `QUGCdStmt.H1Stmt` gives `AtomSupp` of the local state (`QUT1Ref.stL`) at every
  point of `Dr''` of a witnessed row;
* **`ext_of_H1`**: `QUGCdStmt.H1Stmt` gives `Fr'' = Fe` on `Dr''` (the field `ext` of the late-clock
  rows, `QPDRL.ExtLateStmt`'s content), with no admissibility of the local run;
* `ext_of_locRun`: the same from the named run-level hypotheses `QUGCdRun.LocRunHyp` at the rule `F.D L`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdExt

open ImbrieModel QPRun QPT1Price QPRLK

variable {L : ℕ} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **(H1) gives `AtomSupp` of the local state at the row's clock** (rule `F.D L`). -/
theorem atomSupp_of_H1 (h : QUGCdStmt.H1Stmt F par' γ) {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) : QUT1Ref.AtomSupp (QUT1Ref.stL F par' γ L e r.1 x) :=
  ((h L e n r hne x hx (F.D L)).1 (jOf F.par e) le_rfl).atomSupp

/-- **(H1) gives the extension `Fr'' = Fe` on `Dr''`** (no admissibility of the local run). -/
theorem ext_of_H1 (h : QUGCdStmt.H1Stmt F par' γ) {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x :=
  QUDRExt.ext_of_supp hne fun _ hx => atomSupp_of_H1 h hne hx

/-- **The extension from the named run-level hypotheses** of the local runs at the rule `F.D L`. -/
theorem ext_of_locRun {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (h : ∀ x ∈ Dr'' F par' γ L e n r, QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x :=
  QUDRExt.ext_of_supp hne fun x hx =>
    ((QUGCdRun.h1_local (h x hx)).1 (jOf F.par e) le_rfl).atomSupp

end QUGCdExt
