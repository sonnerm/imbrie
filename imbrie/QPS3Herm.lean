import imbrie.QPFRowGenEnd
import imbrie.QPGhERun
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef

/-! # QPS3Herm · S3, residual `HermStartG`: the Hermitian start holds at every formal row, unconditionally

Roadmap item S3 (`QA_ROADMAP.md`), log `imbrie/QP_S3_log.md`.

`QPFRowGen.HermStartG ρ` (Dan's `hstart`) asks `I1WHerm.HermSt (start ρ y).st` at every `y ∈ ρ.dom`. The start of
every formal row is the canonical start `FC.fstartY … ρ.mask …`, whose operator state is `FC.startStYm`; its
Hermiticity at EVERY mask is `QUSup.herm_startStYm` (W12). Hence:

* **`hermStartG`**: `HermStartG ρ` for EVERY formal row `ρ` (no hypothesis; the domain is not used);
* **`hermStartG_rowI`**, **`hermStartG_rowII`**: the two instances (Dan's Type I row, our Type II row);
* **`hstart_typeI`**: Dan's `hstart` exactly as `QUO2b.endStmt_P6`/`QPFRowGen.endStmt_P6_G` state it (every
  family `F`, every `L e n r`, every `y`);
* **`runFG_zero`**, **`hermSt_runFG_zero`**: under option (e) the runs are filtered copies `QPGhE.runFG`
  (`QPFRowRing.wRunF`); the filter acts after the pass of each clock, so clock `0` of the filtered copy IS
  clock `0` of the unfiltered copy (`rfl`), for every filter, provider and table mode, and its state is the
  Hermitian start.
-/

set_option autoImplicit false

noncomputable section
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QPFRow
open QPRLT1 QPRLK QPT1Def QPT2Cat

namespace QPS3

/-- **The start of every formal row is Hermitian, at every input** (W12 at the row's mask). -/
theorem herm_start (ρ : FormalRow) (y : ρ.κ → ℝ) : I1WHerm.HermSt (start ρ y).st :=
  QUSup.herm_startStYm (W ρ y).P (ρ.F.n ρ.γ) ρ.mask (ρ.emb y) 0 ρ.L (ρ.F.plus ρ.L)

/-- **`HermStartG` holds at every formal row** (no hypothesis). -/
theorem hermStartG (ρ : FormalRow) : QPFRowGen.HermStartG ρ := fun y _ => herm_start ρ y

/-- **Type I instance** (Dan's row `rowI`). -/
theorem hermStartG_rowI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : QPFRowGen.HermStartG (rowI F par' γ L e n r) :=
  hermStartG _

/-- **Type II instance** (our row `rowII`). -/
theorem hermStartG_rowII (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) : QPFRowGen.HermStartG (rowII T F γ L e c h) :=
  hermStartG _

/-- **Dan's `hstart`, in the exact form of `QUO2b.endStmt_P6` / `QPFRowGen.endStmt_P6_G`**, at every
family (in particular at `F3 P q*`). -/
theorem hstart_typeI (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) :
    ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' F par' γ L e n r, I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1)
        (ofBox e y) 0 L (F.plus L)).st :=
  fun L e n r y _ => herm_start (rowI F par' γ L e n r) y

/-! ## Option (e): the filtered copies start where the unfiltered ones do -/

/-- **Clock `0` of the filtered copy is clock `0` of the copy**, for every filter, provider and table mode
(the filter acts after the pass of each clock). -/
theorem runFG_zero (ρ : FormalRow) (fl : QPGhE.FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) :
    QPGhE.runFG ρ fl R cn y 0 = runG ρ R cn y 0 := rfl

/-- The state at clock `0` of any filtered copy is the row's start. -/
theorem runFG_zero_st (ρ : FormalRow) (fl : QPGhE.FltG ρ) (R : Prov ρ.L) (cn : TabMode)
    (y : ρ.κ → ℝ) : (QPGhE.runFG ρ fl R cn y 0).Y.st = (start ρ y).st := rfl

/-- **The filtered copies start Hermitian**, at every input, filter, provider and table mode. -/
theorem hermSt_runFG_zero (ρ : FormalRow) (fl : QPGhE.FltG ρ) (R : Prov ρ.L) (cn : TabMode)
    (y : ρ.κ → ℝ) : I1WHerm.HermSt (QPGhE.runFG ρ fl R cn y 0).Y.st :=
  herm_start ρ y

end QPS3
