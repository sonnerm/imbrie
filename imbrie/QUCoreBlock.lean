import imbrie.QUCoreRow
import imbrie.RSDefs
import imbrie.QPRLT1
import imbrie.QPT1Price
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.BHFibers
import imbrie.I1OpRun
import imbrie.I1OpStep

/-! # QUCoreBlock · the M4 block of a core row from the birth of the local run (P8), with the box clause
and the link to the eigenvalue difference of `QCRem`

Round of 2026-12-07 night, worker `QUCore` (`UP_BRIEF2.md`). Log: `QU_CORE_log.md`.

* `lamD_own`: `lamD` at the run's own provider and tables is the eigenvalue difference of the actual birth
  matrix (`QCRem.lamR_own`).

The M4 block from the birth run (`coreM4_of_birthRun`, `coreM4_lamD`), `labels_ctxOut_zero` and
`core_not_ring_last` were removed unused in the restructure of 2026-12-11; see
`imbrie_attic/_removed_decls/QUCoreBlock.lean`.
-/

set_option autoImplicit false

noncomputable section
open ImbrieModel PX PX.RS QPRun

namespace QUCore
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun

section Own
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **`lamD` at the run's own provider and tables is the eigenvalue difference of the actual birth
matrix** (`QCRem.lamR_own`), at the context and inside labels of the row's two labels. -/
theorem lamD_own (x : coords e → ℝ) (k : ℕ) (τ₀ : TIx L (birthsAt (decH r.1) k)) :
    lamD F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k τ₀ =
      I1WRun.lam (birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r k x)
            ((birthsAt (decH r.1) k).get τ₀.1).1 ((birthsAt (decH r.1) k).get τ₀.1).2.1)
          (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1)
          (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
          (I1FEmb.rs (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2 \
            RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1) (labL r.2.2.1))
          (BHFibers.labels (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1) (labL r.2.2.1)).1 -
        I1WRun.lam (birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r k x)
            ((birthsAt (decH r.1) k).get τ₀.1).1 ((birthsAt (decH r.1) k).get τ₀.1).2.1)
          (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1)
          (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
          (I1FEmb.rs (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2 \
            RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1) (labL r.2.2.1))
          (BHFibers.labels (RS.clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1) (labL r.2.2.2)).1 := by
  unfold lamD
  rw [QCRem.lamR_own, QCRem.lamR_own]
  rfl

end Own

end QUCore
