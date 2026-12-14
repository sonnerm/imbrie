import imbrie.I1H5Frame
import imbrie.I1WRun

/-!
# I1H5Run: the frame invariant and (H5) along `𝔚` (T1's `wRun`) for an arbitrary history
(worker T9, H-1 along the run, H-3 general history)

Sources: `I1H5Frame` (`FrameInv`, `frameInv_step_of`, `ctx_of_frameInv`). Log: `imbrie/I1H5_log.md`.

* `frameInv_wRun`, **`ctx_wRun`**: the invariant at every clock `≤ N` and (H5) at every birth of every
  clock `< N`, from the invariant at the start and `FStep` (T5's `ClockH`, (F-a), (BL), (S1),
  cell = guard) at the clocks `< N`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1H5Run

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1H5Frame

variable {L : ℕ}

/-! ## Along `wRun` from per-clock step hypotheses -/

section Along
variable (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
  (H : I1Hist.Hist)

/-- **The invariant along `𝔚`** (T1's run), every clock `≤ N`. -/
theorem frameInv_wRun (h0 : FrameInv Y0.st (I1OpStep.cc F0)) (N : ℕ)
    (hst : ∀ j < N, FStep W.P (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k)
      (wPass W (wRun W D ω o Y0 F0 H j)) (wRun W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) :
    ∀ j ≤ N, FrameInv (wRun W D ω o Y0 F0 H j).Y.st (wRun W D ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih => exact fun hj => frameInv_step_of D (ih (by omega)) (hst j (by omega))

/-- **(H5) along `𝔚`** (T1's run): at every birth of every clock `< N`. -/
theorem ctx_wRun (h0 : FrameInv Y0.st (I1OpStep.cc F0)) (N : ℕ)
    (hst : ∀ j < N, FStep W.P (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k)
      (wPass W (wRun W D ω o Y0 F0 H j)) (wRun W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) :
    ∀ j < N, ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt H j),
      I1UGate.CtxSplit ((wPass W (wRun W D ω o Y0 F0 H j)).st.S : Op L) (clip L (I1OpStep.tB τ))
        (clip L (I1VCompose.tS τ)) :=
  fun j hj τ => ctx_of_frameInv (X := (wPass W (wRun W D ω o Y0 F0 H j)).st)
    (frameInv_wRun W D ω o Y0 F0 H h0 N hst j hj.le) (hst j hj).clock τ

end Along

end I1H5Run
