import imbrie.QUExtFar
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUExtSupp · `AtomSupp` along a completed run from per-clock SUPPORT conditions, without `AdmC`
(worker QUExt)

Round of 2026-12-07 20:00, item 2, row `QUExt`. Log: `QU_EXT_log.md`.

Upstream carries `AtomSupp` along `wRunC` only under `AdmC` (GF SP2, `QUDRSupp.atomSupp_wRunC`,
`QULe.suppF_run`), and `AdmC` of the local history fails at every point of some rows
(`QUExtAdm.not_admC_local`: clause (A2), a statement about BOOKINGS). What the support induction
actually reads at each clock are support-level conditions: the completed primitives are `PrimOK`, and
T3's (BL), (BS) and the coarsening hold at the commits of the clock. This file runs the induction from
exactly those, for ANY completed run, and specialises it to the local run:

* `StepSupp par W D ω o Y0 F0 H k` (the conditions of clock `k`), `SuppInv` (`SInv`, W12, `TabSupp`),
  `suppInv_pass`, `suppInv_succ`, **`atomSupp_of_steps`** (`AtomSupp` at every clock `≤ N` from the start's
  `GF.StartS` and `StepSupp` at the clocks `< N`);
* local run: `LocalSteps`, `atomSupp_stL_of_steps`, **`startS_local_hard`** (the support start of the local
  run at a hard-collar point of `Dr`, by GF at the sample's own mask: only `StartS` is needed, not `StartM`,
  `StartH`);
* `LocalStepsStmt`, `StartSoftStmt` (`StartS` at the free mask, asked only at soft-collar points of
  `Dr''`), **`farOffStmt_of_steps`**, **`ext_F3_of_steps`** (every `q`, `γ` in range). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUExt

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1 QPRLK

/-! ## 1. The support induction from step conditions, for any completed run -/

section Run
variable {L : ℕ} (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The register after the commits of clock `k` of `wRunC`. -/
abbrev regC (k : ℕ) : PP.Reg :=
  cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) (wRunC par W D ω o Y0 F0 H k).F
    (birthsAt H k))

/-- **The support conditions of clock `k`** of a completed run (no admissibility): the completed
primitives are `PrimOK` (split supported and diagonal, shells supported and commuting), and T3's (BL),
(BS) and the coarsening hold at the commits of clock `k`. -/
structure StepSupp (k : ℕ) : Prop where
  prim : I1MSupp.PrimOK (wRunC par W D ω o Y0 F0 H k).Y.st
    (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt
      (wRunC par W D ω o Y0 F0 H k).Y.st)
  loc : I1VFrame.BirthLoc W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k))
    (regC par W D ω o Y0 F0 H k) (birthsAt H k)
  sep : I1VFrame.BirthSep W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k))
    (regC par W D ω o Y0 F0 H k) (birthsAt H k)
  co : I1VCompose.Coarsen (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (regC par W D ω o Y0 F0 H k)

/-- The invariant carried by the induction: T7's `SInv`, W12, `QUDRSupp.TabSupp`. -/
structure SuppInv (X : State L) : Prop where
  s : I1MPass.SInv X
  herm : I1WHerm.HermSt X
  tab : QUDRSupp.TabSupp X

variable {par W D ω o Y0 F0 H}

/-- The completed pass keeps `SuppInv` when its primitives are `PrimOK`. -/
theorem suppInv_pass {x : WSt L} (h : SuppInv x.Y.st)
    (hπ : I1MSupp.PrimOK x.Y.st (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st)) :
    SuppInv (wPassC par W x).st :=
  ⟨GF.SP2.sinv_cpassC W.P x.Y _ _ hπ h.s,
    GF.SP2.herm_cpassC W.P x.Y _ _ h.herm
      (fun i => I1WTRun.splitT_herm par x.Y.st x.F x.gt (h.herm.ord i)),
    QUDRSupp.tabSupp_cpassC W.P x.Y _ _ h.tab⟩

/-- One clock: pass, then the birth step. -/
theorem suppInv_succ {k : ℕ} (h : SuppInv (wRunC par W D ω o Y0 F0 H k).Y.st)
    (hs : StepSupp par W D ω o Y0 F0 H k) : SuppInv (wRunC par W D ω o Y0 F0 H (k + 1)).Y.st := by
  have hZ := suppInv_pass h hs.prim
  exact ⟨I1MStep.sinv_step W.P D _ _ (birthsAt H k) hZ.s hZ.herm hs.loc hs.sep hs.co,
    I1WHerm.herm_out _ hZ.herm,
    QUDRSupp.tabSupp_step W.P D _ _ (birthsAt H k) hZ.tab hs.loc hs.sep⟩

/-- **`AtomSupp` at every clock `≤ N`** of a completed run from the start's `GF.StartS` and the support
conditions of the clocks `< N`: no `AdmC`, no history clause. -/
theorem atomSupp_of_steps (h0 : GF.StartS Y0) (N : ℕ)
    (hst : ∀ k < N, StepSupp par W D ω o Y0 F0 H k) :
    ∀ k ≤ N, QUT1Ref.AtomSupp (wRunC par W D ω o Y0 F0 H k).Y.st := by
  have hinv : ∀ k ≤ N, SuppInv (wRunC par W D ω o Y0 F0 H k).Y.st := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨h0.s, h0.herm, fun j hj => absurd hj (h0.notab j)⟩
    | succ k ih =>
      intro hk
      exact suppInv_succ (ih (by omega)) (hst k (by omega))
  exact fun k hk => QUDRSupp.atomSupp_of (hinv k hk).s (hinv k hk).tab

end Run

/-! ## 2. The local run -/

section Local
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The canonical start of the local run (at the free mask `maskL e r`). -/
abbrev startL (x : coords e → ℝ) : GState L :=
  fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)

/-- **The support conditions of the local run at `x`**, at every clock before the row's clock. -/
def LocalSteps (x : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, StepSupp par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
    (startL F γ L e r x) I1Geom.reg0 (decH r.1) k

variable {F par' γ L e r}

/-- `AtomSupp` of the local state at the row's clock from the support start and `LocalSteps`. -/
theorem atomSupp_stL_of_steps {x : coords e → ℝ} (h0 : GF.StartS (startL F γ L e r x))
    (h : LocalSteps F par' γ L e r x) : QUT1Ref.AtomSupp (QUT1Ref.stL F par' γ L e r x) :=
  atomSupp_of_steps h0 (jOf F.par e) h (jOf F.par e) le_rfl

/-- **The support start of the local run at a hard-collar point of `Dr`** (the local mask is then the
sample's own mask, `QUDRExt.mask_iff_collar`; `GF.startS_fstartY`). -/
theorem startS_local_hard {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {x : coords e → ℝ}
    (hx : x ∈ Dr F par' γ L e r) (hτ : (F.n γ).τ0 ≤ 1)
    (hc : (F.n γ).τ0 ≤ |transverse (ofBox e x) (CD.lo e)|) : GF.StartS (startL F γ L e r x) := by
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL (QUDRSupp.unitBox_ofBox hx)
  have hm := (QUDRExt.mask_iff_collar hx hτ).2 hc
  show GF.StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
  rw [← hm]
  exact GF.startS_fstartY hY 0 L (F.plus L)

end Local

/-! ## 3. The statements, and `ext` -/

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The support conditions of the local run at every point of `Dr''`** of every witnessed new row of a
later clock, at every clock before the row's clock. -/
def LocalStepsStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, LocalSteps F par' γ L e r.1 x

/-- **The support start of the local run at the soft-collar points of `Dr''`** (the `StartS` part of
`QUJetExt.StartSoftCollar`; elsewhere `startS_local_hard`). -/
def StartSoftStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, |transverse (ofBox e x) (CD.lo e)| < (F.n γ).τ0 →
      GF.StartS (startL F γ L e r.1 x)

variable {F par' γ}

/-- **`FarOffStmt` from the local run's support conditions** and the support start at soft-collar
points. -/
theorem farOffStmt_of_steps {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hτ : (F.n γ).τ0 ≤ 1)
    (hs : LocalStepsStmt F par' γ) (hss : StartSoftStmt F par' γ) : FarOffStmt F par' γ := by
  intro L e n r hne h0 x hx
  have h0' : GF.StartS (startL F γ L e r.1 x) := by
    by_cases hc : (F.n γ).τ0 ≤ |transverse (ofBox e x) (CD.lo e)|
    · exact startS_local_hard hL hx.1 hτ hc
    · exact hss L e n r hne h0 x hx (not_le.1 hc)
  exact farOff_of_atomSupp (atomSupp_stL_of_steps h0' (hs L e n r hne h0 x hx)) r.2

/-- **`ext` at `F3 P q`** (every `q`, `γ` in range) from the local run's support conditions on `Dr''`
and the support start at its soft-collar points. -/
theorem ext_F3_of_steps {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hs : LocalStepsStmt (QXFinal3.F3 P q) q.par1 γ)
    (hss : StartSoftStmt (QXFinal3.F3 P q) q.par1 γ) :
    QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  extLate_of_farOff (farOffStmt_of_steps (QUDRFin.legal_F3 P q hγ)
    ((QPConstEx.τT_le _).trans (by norm_num)) hs hss)

end Stmts

end QUExt
