import imbrie.QULkBox
import imbrie.QULiFam

/-! # QULiK · interface to QULk's families (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

* `famOK_QULk`: QULk's families (`QULkBox`: `KT`, `KmT` with the gate depth `gd`) satisfy `FamOK`, so
  `ivmid_fam`, `t1RunsPos_of`, `t1RunsPos_F3_fam` apply to them unchanged. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

/-- **QULk's families satisfy `FamOK`** (every `r0`, `p`, gate depth `gd`). -/
theorem famOK_QULk (F : QPRun.RuleFam) (r0 : ℕ) (p gd : ℕ → ℕ) :
    FamOK F (QULk.KT r0 p (QUGSep.gk F.par) gd) (QULk.KmT r0 p (QUGSep.gk F.par) gd) :=
  ⟨fun L e j k => QULk.KmT_sub_clip r0 p _ gd L e j k,
    fun L e j k => QULk.KmT_sub_KT r0 p _ gd L e j k,
    fun L e j k => QULk.KT_succ_sub_KmT r0 p _ gd L e j k,
    fun L e j k => QULk.margin r0 p _ gd L e j k,
    fun L e j _ hx => QULk.KT_mem r0 p _ gd L e j hx⟩

end QULi
