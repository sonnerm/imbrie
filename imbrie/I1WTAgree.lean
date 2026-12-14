import imbrie.I1WTRun

/-!
# I1WTAgree: agreement of the corrected run with `I1WRun.wRun` under `SplitAgree` — worker T8, stage W-2

Source: FR §6.1. The corrected run `I1WTRun.wRunT` and T1's run `I1WRun.wRun`. Log: `imbrie/I1WT_log.md` §3.

* **`wRunT_eq_upto`**: wherever T5's split agreement `I1TCover.SplitAgree` holds at the clocks `< N`
  of T1's run, the corrected run IS T1's run up to `N` (`splitT_eq_smear`, `compPrimT_eq`,
  `wPassT_eq`, `wStepT_eq`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WTAgree

open MBL ImbrieModel PX.PW PX.RS I1WTRun

variable {L : ℕ}

/-! ## Under the split agreement the corrected split is T1's `smear` -/

/-- **Under T5's split agreement the corrected split is `smear`** (FR's composite and JR (iii)'s
product weights agree there). -/
theorem splitT_eq_smear {par : I1FRun.Params} {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (h : I1TCover.SplitAgree par Y F gt) (W : Op L) :
    splitT par Y.st F gt W = I1WPrim.smear (I1WPrim.coreUnits F gt) W := by
  have h2 : (Y.st.S : Op L) * star (Y.st.S : Op L) = 1 := I1VFrame.S_mul_star Y.st
  unfold splitT
  rw [h W]
  have e : I1OpPhys.phys Y.st (I1WPrim.smear (I1WPrim.coreUnits F gt) W) =
      star (Y.st.S : Op L) * I1WPrim.smear (I1WPrim.coreUnits F gt) W * (Y.st.S : Op L) := rfl
  rw [e]
  simp only [mul_assoc]
  rw [h2, mul_one, ← mul_assoc, h2, one_mul]

theorem compPrimT_eq {par : I1FRun.Params} (P : PX.Params) {Y : GState L} {F : PP.Reg}
    {gt : PP.Iv → ℝ × ℝ} (h : I1TCover.SplitAgree par Y F gt) :
    compPrimT par P F gt Y.st = I1WPrim.compPrim P (I1WPrim.coreUnits F gt) Y.st :=
  I1WPrim.prim_ext (funext fun _ => splitT_eq_smear h _) rfl

theorem wPassT_eq {par : I1FRun.Params} (W : I1WRun.WPar) {x : I1WRun.WSt L}
    (h : I1TCover.SplitAgree par x.Y x.F x.gt) :
    wPassT par W x = I1WRun.wPass W x := by
  unfold wPassT I1WRun.wPass
  rw [compPrimT_eq W.P h]

theorem wStepT_eq {par : I1FRun.Params} (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) {x : I1WRun.WSt L}
    (h : I1TCover.SplitAgree par x.Y x.F x.gt) :
    wStepT par W D ω o bs x = I1WRun.wStep W D ω o bs x := by
  unfold wStepT I1WRun.wStep
  rw [wPassT_eq W h]

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The corrected run is T1's run wherever the split agreement holds**: if T5's `SplitAgree` holds
at every clock `< N` of `wRun`, then `wRunT = wRun` at every clock `≤ N`. -/
theorem wRunT_eq_upto (N : ℕ)
    (h : ∀ j < N, I1TCover.SplitAgree par (I1WRun.wRun W D ω o Y0 F0 H j).Y
      (I1WRun.wRun W D ω o Y0 F0 H j).F (I1WRun.wRun W D ω o Y0 F0 H j).gt) :
    ∀ j ≤ N, wRunT par W D ω o Y0 F0 H j = I1WRun.wRun W D ω o Y0 F0 H j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [wRunT_succ, I1WRun.wRun_succ, ih (by omega)]
    exact wStepT_eq W D ω o _ (h j (by omega))

end Run

end I1WTAgree
