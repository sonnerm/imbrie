import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5VPass
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aRun
import imbrie.QUZfDefs

/-! # QRS5VStmt · the frozen statements of the S5V work order, as `Prop`s (type-checked)

Round of 2026-12-09, item S5V. Work order `imbrie/QRS5V_workorder.md`; log `imbrie/QR_S5V_log.md`.
Each `…Stmt` is the statement a worker proves (`theorem … : …Stmt …`); nothing here is assumed anywhere. The
former `PassLStmt` (W3), `HgOwnStmt` (W4) and `HgFrzStmt` (W5) were removed as unused (now in the attic). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix ImbrieModel PX PX.PW PX.RS

namespace QRS5V

open QUO2aRun QPRun QPT1Def QPT1Price QPRLT1 QPRLK
open QUGCbStmt QUGCeZone QUZ

variable {L : ℕ}

/-- **FROZEN leaf (W3).** The selected records of the local run at a clock `k < jOf` span fewer
than `3 a_{k+2}` cells of the final partition. (Edited from `3 a_{k+1}`: that form is false, see `QRS5R`;
this is `QRS5R.RecSpanL2`.) -/
def RecSpanL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, ∀ i ∈ Weak.sel (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r (F.D L) y k).Y.st,
    SpanLt (partF F par' γ L e r y)
      ((runLD F par' γ L e r (F.D L) y k).Y.st.part.phys
        ((runLD F par' γ L e r (F.D L) y k).Y.st.ord.entry i).book) (3 * aR F γ e y (k + 2))

/-- **W1.** `reg` of any provider whose rotations are controlled on their `B` (tables mode `false`). -/
def RegProvStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    ∀ R : Prov L, (∀ k (c : PP.Iv × PP.Iv × PP.Iv) (Z : GState L),
      ∃ U : BHFibers.Outside (clip L c.2.1) → unitaryGroup (BHFibers.Inside (clip L c.2.1)) ℂ,
        R k c Z = BHFibers.controlled (clip L c.2.1) U) →
    ∀ k < jOf F.par e, RegF (runR F par' γ L e r.1 R (fun _ _ => false) y k)

end QRS5V
