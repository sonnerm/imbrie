import imbrie.QFTyIR3
import imbrie.QPD4Wit
import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.QUSurLoc
import imbrie.QXFinal3

/-! # QFTyIR3b · Type I, round 3 (lead): the local run on the row domain from the strip (targets of W-D)

Log: `imbrie/QF_TYI_log_r3.md`. New file; nothing existing is edited.

The strip of a row (`QFTyIR3.StripAt` at one canonical witness with a principal) speaks about the local run of the
row at EVERY point `y` with `PtDLt … y t` and the clause below `t`, not only at the witness sample. Every point of
`Dr''` has `PtDLt` at every clock (unit blocks, the mask clause, `BirthTestsIn`). So the clock induction of
the former `QFT2sAuditR2.opLocUpToQ_of_SQ` (removed as unused, in the attic) run at a point of `Dr''` should give the operator clause of the local run at every
clock there (`OpOnDrC`), hence (H1)'s run-level hypotheses (`LocRunOnDrC`, by `QUSur.locRunHyp_F3_of_opIng`), hence:
* M3 `Fr'' = Fe` on `Dr''` (`extC_of_locRun`, by `QUGCdExt.ext_of_locRun`): the input `ext` of the free rows
  (`QRS4F.freeRowRad_S4F`) and `hF` of the core rows (`QFTyICore.coreRowRad_F3g_own`) (`hF_of_extC`,
  `extFree_of_extC`);
* (TC) (`QRRA.tabCanon_of_locRun`) and the `hop` input of the gauge (`QPD7.gaugeStmt_routeA_F3_opIng`) — not wired
  here.

Targets of worker D: `OpOnDrOfStripStmt`, `LocRunOfOpStmt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIR3b

open ImbrieModel QPT1Price QPRLK QXFinal3 QPD4

variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The operator clause of the local run at every clock `≤ jOf`, at every point of `Dr''` of every canonical row**
(at `F3g Crec P qStar`, `par' = qStar.par1`). -/
def OpOnDrC (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ t ≤ jOf (F3g Crec P QUConst.qStar).par e,
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ((F3g Crec P QUConst.qStar).D L) y t

/-- **(H1)'s run-level hypotheses of the local run at every point of `Dr''` of every canonical row.** -/
def LocRunOnDrC (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUGCdRun.LocRunHyp (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ((F3g Crec P QUConst.qStar).D L) y

/-- **M3 on `Dr''` at every canonical row**: the row function is the principal-free value `Fe`. -/
def ExtC (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ x ∈ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x =
        QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x

/-- **(D) TARGET 1.** Type I's strip need gives the operator clause at every clock on `Dr''`. Expected proof: at a
canonical row, a point `ω` of `rowBaseC''` gives a `RowWit` at `(hR, SB.mask)` with a principal
(`QFTyIR3.CanonPrinW`), so `StripAt` there; at `y ∈ Dr''`, `PtDLt … y t` for every `t`; then the strong induction of
the former `QFT2sAuditR2.opLocUpToQ_of_SQ` / `opInLoc_at_SQ` (removed as unused, in the attic) at the point `y` (zone form `QFTyIZone.zoneLt`, edge reads
`QRCLP.edgeReadsAt_low`, clock 0 by `QRCC0.opInLoc0_F3g_of_chain`). -/
def OpOnDrOfStripStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P → OpOnDrC Crec P

/-- **(D) TARGET 2.** The run-level hypotheses from the operator clause (`QUSur.locRunHyp_F3_of_opIng` at a
canonical witness of the row; the start by `QUSup.locRun_start`). -/
def LocRunOfOpStmt (P : DisorderLaw) : Prop :=
  OpOnDrC Crec P → LocRunOnDrC Crec P

variable {Crec}

/-- **M3 from the run-level hypotheses** (`QUGCdExt.ext_of_locRun`). -/
theorem extC_of_locRun {P : DisorderLaw} (h : LocRunOnDrC Crec P) : ExtC Crec P :=
  fun γ hγ L e n r hr x hx =>
    QUGCdExt.ext_of_locRun (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) (fun y hy => h γ hγ L e n r hr y hy) x hx

/-- **Consumer check, core rows**: the input `hF` of `QFTyICore.coreRowRad_F3g_own` (`Fx := Fr''`, own provider,
tables off) on any `D ⊆ Dr''` of a canonical row, from `ExtC` (`QUO2aRun.FeR_own`). -/
theorem hF_of_extC {P : DisorderLaw} (h : ExtC Crec P) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
    ∀ x ∈ D, Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x =
      QUO2aRun.FeR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (QUO2aRun.ownAt (F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x :=
  fun x hx => (h γ hγ L e n r hr x (hD hx)).trans (QUO2aRun.FeR_own _ _ γ L e r.1 x).symm

/-- **Consumer check, free rows**: the input `ext` of `QRS4F.freeRowRad_S4F` (`Fx := Fr''`) on any `D ⊆ Dr''` of a
canonical row, from `ExtC`. -/
theorem extFree_of_extC {P : DisorderLaw} (h : ExtC Crec P) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
    ∀ x ∈ D, Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x =
      QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x :=
  fun x hx => h γ hγ L e n r hr x (hD hx)

/-- **The chain of the two targets**: M3 on `Dr''` at every canonical row from Type I's strip need. -/
theorem extC_of_targets {P : DisorderLaw} (h1 : OpOnDrOfStripStmt Crec P) (h2 : LocRunOfOpStmt Crec P)
    (hs : QFTyIR3.StripNeedC Crec P) : ExtC Crec P :=
  extC_of_locRun (h2 (h1 hs))

end QFTyIR3b
