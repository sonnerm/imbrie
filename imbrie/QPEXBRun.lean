import imbrie.FCA1Rule
import imbrie.FCF1Run
import imbrie.I1OpRun
import imbrie.I1WRun

/-! # QPEXBRun · package EXB, part 2 (run level): the completed run is `opRunF` where the
completed primitives are the rule's

Round QA, package **EXB**; log `QP_EXB_log.md`.

* `wPassC_eq_gpassF`: at a state where `compPrimT = rulePrim` (`PrimAt`), `wPassC = gpassF`;
* `wRunC_eq_formalRunF`: along `PrimAt` (clocks `< N`), `wRunC` **is** the `gpassF` formal run
  (state and register), no `NoRef` needed (unlike `FCG1Canon.wRunC_eq_one'`);
* `opRunF_strip_succ`: `opRunF` from `stripW Y0` and from `Y0` agree from clock `1` on;
* `primAt_of_one`: `PrimAt` from the split agreement and gates one (`compPrimT_eq`,
  `compPrim_allOne`); `primAt_rule`: **non-vacuity**, `PrimAt` holds at every clock `≤ N` of `wRunC`
  along the rule's own history from the canonical start (FC's `HypY` bundle, no refusal).

Unused `opRunF_strip_st`, `wRunC_st_eq_opRunF`, `PrimAlong`, and `runT_st_eq_fRun` were archived
to `imbrie_attic/_removed_decls/QPEXBRun.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QPEXB
open PX.FC I1OpRun I1WRun

variable {L : ℕ}

/-! ## One pass -/

/-- **The completed primitives are the rule's** at a state of the completed run. -/
def PrimAt (par : I1FRun.Params) (W : WPar) (x : WSt L) : Prop :=
  I1WTRun.compPrimT par W.P x.F x.gt x.Y.st = I1WPass.rulePrim W.P x.Y.st

theorem wPassC_eq_gpassF {par : I1FRun.Params} {W : WPar} {x : WSt L} (h : PrimAt par W x) :
    wPassC par W x = I1JPass.gpassF W.P x.Y := by
  unfold wPassC PrimAt at *
  rw [h, cpassC_rulePrim]
  rfl

/-- `PrimAt` from the split agreement and gates one. -/
theorem primAt_of_one {par : I1FRun.Params} {W : WPar} {x : WSt L}
    (hs : I1TCover.SplitAgree par x.Y x.F x.gt) (h1 : I1WAgree.AllOneSt x) : PrimAt par W x := by
  unfold PrimAt
  rw [I1WTAgree.compPrimT_eq _ hs, I1WPrim.compPrim_allOne _ h1]

/-! ## The run -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`wRunC` is the `gpassF` formal run** at every clock `≤ N`, where the completed primitives
are the rule's at the clocks `< N`. -/
theorem wRunC_eq_formalRunF (N : ℕ) (h : ∀ j < N, PrimAt par W (wRunC par W D ω o Y0 F0 H j)) :
    ∀ j ≤ N, (wRunC par W D ω o Y0 F0 H j).Y =
        (formalRun W.P W.par D (I1JPass.gpassF W.P) Y0 F0 H j).1 ∧
      (wRunC par W D ω o Y0 F0 H j).F = (formalRun W.P W.par D (I1JPass.gpassF W.P) Y0 F0 H j).2 := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hp := wPassC_eq_gpassF (h j (by omega))
    rw [wRunC_succ, formalRun_succ]
    unfold wStepC fStep
    rw [hp, h1, h2]
    exact ⟨rfl, rfl⟩

end Run

/-- `opRunF` from `stripW Y0` and from `Y0` agree from clock `1` on. -/
theorem opRunF_strip_succ (P : PX.Params) (D : Diag L) (a : ℕ → ℕ) (Y0 : GState L) (x0 : FH.CC)
    (H : I1Hist.Hist) (j : ℕ) :
    I1JPass.opRunF P D a (FH.stripW Y0) x0 H (j + 1) = I1JPass.opRunF P D a Y0 x0 H (j + 1) := by
  induction j with
  | zero =>
    rw [I1JPass.opRunF_succ, I1JPass.opRunF_succ, I1JPass.opRunF_zero, I1JPass.opRunF_zero]
    exact opStepF_strip P D _ _ Y0
  | succ j ih =>
    rw [I1JPass.opRunF_succ, ih, ← I1JPass.opRunF_succ]

/-! ## Non-vacuity: `PrimAt` along the rule's history -/

section NV
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Birth.Stage.Numerics} {C : ℝ}
  {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
  (h : PX.FC.HypY P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ)
  (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

/-- **Non-vacuity of `PrimAt`**: along the rule's own history from the canonical start (FC's
bundle `HypY`, no record refused before `N`), the completed primitives are the rule's at every clock
`≤ N` of `wRunC`. -/
theorem primAt_rule (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    ∀ j ≤ N, PrimAt par' (I1MRule.rW bp P par ω o ϑ)
      (wRunC par' (I1MRule.rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0
        (hA bp P par n ω o plus D N) j) := by
  intro j hj
  rw [wRunC_eq_runA bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj]
  exact primAt_of_one (split_A bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j hj)
    (ident_A bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).2.2

end NV

end QPEXB
