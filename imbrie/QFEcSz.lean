import imbrie.QUNvItem

/-! # QFEcSz · size fields of `QFEcMod.Mod`: the cap gives `‖Â_x‖ ≤ M_t` for noncrowded records

QA workflow, round five, track `engcore`, task `ec5-sz` (probe). New file; no existing file edited.

* `ah_le_tM`: for a noncrowded record `x.1.1` with `0 ≤ tM`, the capped shell `QUNv.ah π x` has norm at most
  `Weak.tM` (the cap `I1WPass.cap` tests `Weak.Crowded P Y.st x.1.1`, the same arguments).
* `tM_le_abs`: `Weak.tM ≤ |tWeight| Γ^{tGrade}` for `0 ≤ Γ`.
* `maj_of_cap`: the shape of `ModAt.shM` / `PassMod.maj` with `Ms := |twN| Γ^tgN`.

Not proved here: the size fields `szO szD szP szR`, `PassMod.ordN pendN splitN resN`, nor `maj` at crowded records
(there the cap is `1`; see the log for the admission clause).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFEcSz

open MBL Matrix ImbrieModel PX PX.PW QULocNF QUNv

variable {L : ℕ}

theorem norm_ahat_le {P : Params} {X : State L} (π : I1WPass.Prim X) (i : X.ord.idx)
    (t : ShellIx X.aIdx) (hnc : ¬ Weak.Crowded P X i) (hM : 0 ≤ Weak.tM P X i t) :
    ‖I1WPass.Ahat P X π i t‖ ≤ Weak.tM P X i t := by
  unfold I1WPass.Ahat I1WPass.cap
  simp only [hnc, ↓reduceIte]
  by_cases h0 : ‖π.A i t‖ = 0
  · simp only [h0, ↓reduceIte, norm_smul]
    simp [hM]
  · simp only [h0, ↓reduceIte, norm_smul]
    have hpos : 0 < ‖π.A i t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hc : 0 ≤ min 1 (Weak.tM P X i t / ‖π.A i t‖) :=
      le_min zero_le_one (div_nonneg hM hpos.le)
    have hn : ‖(((min 1 (Weak.tM P X i t / ‖π.A i t‖) : ℝ)) : ℂ)‖
        = min 1 (Weak.tM P X i t / ‖π.A i t‖) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [hn]
    calc min 1 (Weak.tM P X i t / ‖π.A i t‖) * ‖π.A i t‖
        ≤ (Weak.tM P X i t / ‖π.A i t‖) * ‖π.A i t‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = Weak.tM P X i t := by field_simp

/-- **(a)** The capped shell of a noncrowded record is below its majorant `M_t`. -/
theorem ah_le_tM {L : ℕ} {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st)
    (x : AccN P Y.st (lF P Y)) (hnc : ¬ Weak.Crowded P Y.st x.1.1)
    (hM : 0 ≤ Weak.tM P Y.st x.1.1 x.1.2) :
    ‖QUNv.ah π x‖ ≤ Weak.tM P Y.st x.1.1 x.1.2 :=
  norm_ahat_le π x.1.1 x.1.2 hnc hM

/-- **(b)** `M_t ≤ |α_t| Γ^{p_t}` (equality when `α_t ≥ 0`). -/
theorem tM_le_abs (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) (hΓ : 0 ≤ P.Γ) :
    Weak.tM P X i t ≤ |Weak.tWeight P X i t| * P.Γ ^ Weak.tGrade P X i t := by
  unfold Weak.tM Params.M
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hΓ _)

/-- **(b)** the shape of `ModAt.shM` / `PassMod.maj` with `Ms := |twN| Γ^tgN`. -/
theorem maj_of_cap {L : ℕ} {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st)
    (x : AccN P Y.st (lF P Y)) (hnc : ¬ Weak.Crowded P Y.st x.1.1)
    (hM : 0 ≤ Weak.tM P Y.st x.1.1 x.1.2) (hΓ : 0 ≤ P.Γ) :
    ‖QUNv.ah π x‖ ≤ |QULocNF.twN P Y.st (lF P Y) x| * P.Γ ^ QULocNF.tgN P Y.st (lF P Y) x :=
  (ah_le_tM π x hnc hM).trans (tM_le_abs P Y.st x.1.1 x.1.2 hΓ)

/-! ## (d) The one place where `J6` is available along a completed run -/

section RunJ6
open PX.RS PX.RP I1YDefs I1OpStep I1OpRun I1WRun I1WAgree I1TCover I1WTRun I1TStep I1TPass I1MRule
  I1MRuleCtl I1MRuleCore PX.FC

/-- **`J6` along `wRunC` at the rule's own provider and canonical history** (the only run of the engine's
family for which a proved invariant exists): from `FC.wRunC_eq_runA` (the completed run is T1's run, the rule's
run stripped, with every gate one, when no record is refused along the rule's run) and `FC.inv_xA`
(`GInv`, hence `WellFormed`, hence `J6`, along the rule's run from the canonical start). The hypotheses are
those of `FC.wRunC_eq_runA`: in particular the HISTORY is the rule's own (`FC.hA`), the start is
`FC.y0A`, and the rotation is the rule's `D` (`sRot`), NOT a generic provider. -/
theorem j6_wRunC {L : ℕ} (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Birth.Stage.Numerics}
    {C : ℝ} {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
    (h : HypY P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (xA bp P par n ω o plus D i).1.st) :
    ∀ j ≤ N, J6 (RT.withRq bp P ω o)
      (wRunC par' (rW bp P par ω o ϑ) D ω o (y0A bp P n ω o plus) I1Geom.reg0
        (hA bp P par n ω o plus D N) j).Y.st := by
  intro j hj
  rw [wRunC_eq_runA (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj,
    (ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).1]
  exact (inv_xA bp P par n ω o plus D θ0 K h hSm hK j).1.wf.j6

end RunJ6

end QFEcSz
