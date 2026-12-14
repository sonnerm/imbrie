import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QCRouteC
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvBudRun

/-! # QUNvRoute · the interfaces to the route-C statements

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

* `tall_common`, **`bud_step_common`**: a clock at which the two runs use THE SAME rotations (a ring birth
  with a common unitary; `QCRouteC.conj_sub_common`) injects nothing: the budget of every carried record is
  kept (`δT = 0`);
* `RN_eq_R`, **`residualTwoRun_of_resB`**: the reviewer's named creation bound `QCRouteC.ResidualTwoRun`
  FROM the per-item pass bound `QUNv.res_near` (same parameter record on both sides), whenever the explicit
  bound `resB` is at most `W ε^{(u − κ − κ_B) p_g} d`;
* `res_of_residualTwoRun`: conversely `ResidualTwoRun` is the hypothesis `res` of `QUNvItem.Hyp` with
  `ηR g = W ε^{(u − κ − κ_B) p_g} d`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QUNv

open MBL Matrix PX PX.PW I1RLDefs I1QNat I1OpStep QULocNF QUNear

variable {L : ℕ}

/-- With the same rotations the two products of the cell rotations are equal. -/
theorem tall_common {Z Z' : GState L} {P P' : Params} (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) :
    ‖((QUO2aRun.stepDataT P' Z' R' bs t).Tall : Op L) -
        ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ 0 := by
  refine (tall_sub_le2 (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t).trans ?_
  simp

/-- The residual of the normal form is the residual of the pass. -/
theorem RN_eq_R (P : Params) (X : State L) (lng : X.ord.idx → Prop) (π : I1WPass.Prim X)
    (i : X.ord.idx) : RN P X lng π i = PX.FC.R P X π lng i := rfl

section Res
variable {Y Y' : GState L} {P : Params} (c : PCtx P P Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st) {B : Bds P Y}

/-- **`QCRouteC.ResidualTwoRun` from the per-item bound of the residual.** -/
theorem residualTwoRun_of_resB
    (hord : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ B.ηo i)
    (hsplit : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i)
    (hs : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x) (hm : ∀ x, ‖ah π x‖ ≤ B.Ms x)
    {ND ηD : ℝ} (hND : ‖Y'.st.D‖ ≤ ND) (hηD : ‖Y'.st.D - Y.st.D‖ ≤ ηD) (i : Y.st.ord.idx)
    (hi : i ∈ Weak.sel P Y.st) {W ε u κ κB d : ℝ}
    (hle : B.resB ND ηD i ≤ W * ε ^ ((u - κ - κB) * ((Y.st.ord.entry i).grade : ℝ)) * d) :
    QCRouteC.ResidualTwoRun P Y Y' π π' (lF P Y) (lF P Y') i (eoU c.e i) W ε u κ κB d := by
  unfold QCRouteC.ResidualTwoRun
  rw [norm_sub_rev, ← RN_eq_R, ← RN_eq_R]
  exact (res_near c π π' hord hsplit hs hm hND hηD i hi).trans hle

omit c in
/-- `QCRouteC.ResidualTwoRun` is the residual hypothesis of the pass. -/
theorem res_of_residualTwoRun {i : Y.st.ord.idx} {i' : Y'.st.ord.idx} {W ε u κ κB d : ℝ}
    (h : QCRouteC.ResidualTwoRun P Y Y' π π' (lF P Y) (lF P Y') i i' W ε u κ κB d) :
    ‖RN P Y'.st (lF P Y') π' i' - RN P Y.st (lF P Y) π i‖ ≤
      W * ε ^ ((u - κ - κB) * ((Y.st.ord.entry i).grade : ℝ)) * d := by
  rw [norm_sub_rev, RN_eq_R, RN_eq_R]
  exact h

end Res

/-- **A clock with common rotations injects nothing**: the budget step with `δT = 0`. -/
theorem bud_step_common {Z Z' : GState L} {P P' : Params} {hm : SameMeta P P'}
    {e : LocIso (UL L) Z Z'} {hne : ∀ q, (Z.ori q).I.Nonempty} {hne' : ∀ q, (Z'.ori q).I.Nonempty}
    {R' : PP.Reg} {bs : List QUO2aRun.Trip} {t : Fin bs.length → unitaryGroup (Config L) ℂ}
    {cn : TIx L bs → Bool} {G A ρo ρp Ip Tn : ℝ} (hρo : 0 ≤ ρo)
    (M : StepMod (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t cn G ρp 0 Ip Tn)
    (hb : Bud G A ρo ρp e) :
    Bud G (A + Ip + Tn) (ρo + ρp) ρp (stepIsoU hm e hne hne' R' bs t t cn) := by
  have h := bud_step (hm := hm) (hne := hne) (hne' := hne') hρo M hb
  rw [mul_zero, add_zero, add_zero] at h
  exact h

end QUNv
