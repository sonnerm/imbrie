import imbrie.FCPass
import imbrie.FCStart
import imbrie.I1WTRun

/-!
# FCRun · the one completed run `𝔚`: `wRunC` (FC round, decisions 1–3)

Design: `FC_design.md` §3. `I1WTRun.wRunT` (T8: FR's split, labels fixed) with the three deviations of
`i1z_summary.md` §4.2 item 8 that are definitional removed:

* **(f3)** (FR l.335): the completed pass is `FC.cpassC` at the completed primitives `compPrimT` with
  the refusal predicate `I1JPass.IsLongF` (physically long, or crowded with a shell failing the length
  screen; no norm is read in deciding refusal). `wRunT`'s pass refuses by the norm test on `compPrimT`'s
  shells (`I1WPass.IsLong`).
* **the start's weights**: `wRunPC` starts from the canonical start `fstartY` (the paper's roster,
  syntactic weights, a free mask), not from `I1OpStart.fstart` (`SB.Keep`, norm-tight weights).
* **starts with cores**: `wRunPC` starts with the empty formal register `reg0`, so `wStart`'s gate
  `(1, 0)` for start cores is never read on it.

Everything else is `wRunT`'s: the carrier `I1WRun.WSt`, the parameters `WPar`, `I1FRun.Params`, the
births `I1OpStep.opStep`, the gates `setGates`, the start map `wStart`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC

open MBL ImbrieModel PX.PW PX.RS I1WTRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **The completed weak pass with (f3)**: the completed primitives (split `splitT`, shells `shellS`)
and the refusal of the formal run, `IsLongF` (no norm test). -/
def wPassC (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L) : GState L :=
  cpassC W.P x.Y (compPrimT par W.P x.F x.gt x.Y.st) (I1JPass.IsLongF W.P x.Y.st)

/-- **One clock of the completed run**: the completed pass with (f3), then the births `bs` committed by
`I1OpStep.opStep`, each with its gate read on the state after the pass. -/
def wStepC (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : I1WRun.WSt L) : I1WRun.WSt L :=
  ⟨(I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F bs).1,
    (I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F bs).2,
    I1WRun.setGates W ω o (wPassC par W x) x.gt bs⟩

/-- **The completed formal run `𝔚`** from the start `(Y0, F0)` along an arbitrary history. -/
def wRunC (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) : ℕ → I1WRun.WSt L
  | 0 => I1WRun.wStart Y0 F0
  | j + 1 => wStepC par W D ω o (I1OpRun.birthsAt H j) (wRunC par W D ω o Y0 F0 H j)

/-- **The canonical completed run `𝔚_{H,μ}`**: from the canonical start `fstartY` at the free mask `μ`
(paper's roster, syntactic weights), the empty formal register, along an arbitrary history. -/
def wRunPC (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) (H : I1Hist.Hist) : ℕ → I1WRun.WSt L :=
  wRunC par W D ω o (fstartY W.P n μ ω o L plus) I1Geom.reg0 H

theorem wRunC_zero (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) :
    wRunC par W D ω o Y0 F0 H 0 = I1WRun.wStart Y0 F0 := rfl

theorem wRunC_succ (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) :
    wRunC par W D ω o Y0 F0 H (j + 1) =
      wStepC par W D ω o (I1OpRun.birthsAt H j) (wRunC par W D ω o Y0 F0 H j) :=
  rfl

end PX.FC
