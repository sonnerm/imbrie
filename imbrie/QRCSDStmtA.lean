import imbrie.QRCSDParA

/-! **CD_s^Rel over legal local histories (re-freeze, Michael 2026-12-10).**

`QRCSD.CDHyp` compares local and witness births clock by clock as sets; a run-parity theorem
would need the register facts of the actual local history (`QRJobL.RunLegal`). Per Job L
(`QR_JOBL_log.md`) and Michael's decision, the legality structure is taken directly as a hypothesis of CD_s^Rel
(it also covers the class run). `RunLegal` cannot sit inside `CDHyp` (import order), so the amended statement is a
sibling: `CDRelAStmt` = `CDRelStmt` with the extra hypothesis `RunLegal … H' t` on the local run; it is the target
from now on.

**Budget re-freeze (Step 0, `QR_STEP0_log.md` §1; Michael 2026-12-10).** The start state has clock index 1, so the
pass of clock `s` selects grades in `[aT (s+1), aT (s+2))`; the clock-`t` budget is therefore `(F.P γ).a (t + 2)`
(129 at t = 1), not `a (t + 1)` (72 at t = 1, under which the statement is false at t = 1: the atoms promoted at
the pass of clock t are not covered). `QRCSD.CDRelStmt` in `QRCSDStmt.lean` keeps the old, too small
budget: do not use it.
 -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX.PW QPRun QPT1Def
open QRJobL

/-- Legality of the local history of CD_s^Rel up to clock `t` (the local run's parameters). -/
abbrev LocLegal (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (t : ℕ) : Prop :=
  RunLegal (WT F par' γ ω') (F.n γ) μ' ω' 0 (F.plus L) H' t

/-- **CD_s^Rel over legal local histories (FROZEN, re-freeze of `CDRelStmt`; budget `a (t + 2)`).** -/
def CDRelAStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ),
    PendZR fl → 1 ≤ t → t ≤ j → p ≤ t → CDHyp s F par' γ L e ω μ H j ω' μ' H' fl t →
    LocLegal F par' γ L ω' μ' H' t →
    CDCore s e (LRunY F par' γ L ω' μ' H' fl p) (WRunY F par' γ L ω μ H) t (WRun F par' γ L ω μ H t)
      (fun x => ∀ k ≤ t, FreeAt (LRun F par' γ L ω' μ' H' fl k) x) (fun g => g < (F.P γ).a (t + 2))

end QRCSD
