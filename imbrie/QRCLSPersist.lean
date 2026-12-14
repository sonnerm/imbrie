import imbrie.QRCLS
import imbrie.QUSwWit
import imbrie.QULjSel
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price

/-! # QRCLSPersist · the register of the witness's run (`runT_kF`)

Round of 2026-12-09. Log: `QR_CL_log.md`, section "Strip: AtomPersist / RecPromote".

The atom-persistence and record-promotion chain (`AtomPersist`, `RecPromote`, the floors, `atomPersist_F3`,
`recPromote_F3`, ...) had no user and is in `imbrie_attic/_removed_decls/QRCLSPersist.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLS

open ImbrieModel PX PX.GF QPRun QPT1Def QPT1Price QPRLT1

section Step
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {μ : ℤ → Bool}
  {H : I1Hist.Hist}

variable {e : CD.Key} {r : RowKey} {j : ℕ}

theorem runT_kF (hW : RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    (runT F par' γ L ω μ H s).Y.st.k = s + 1 ∧
      (runT F par' γ L ω μ H s).F = I1Geom.fReg (WT F par' γ ω).par H s :=
  kF_wRunC (par := par') (W := WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0) rfl rfl
    (I1Hist.Ordered.sorted (GF.adm_of_admC hW.2.1).2) s

end Step

end QRCLS
