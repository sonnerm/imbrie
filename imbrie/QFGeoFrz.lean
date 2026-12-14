import imbrie.QRLEFactsZone
import imbrie.QRGLHom
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowII
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QRM12N3
import imbrie.QUO2aRun

/-! # QFGeoFrz · geo, QA workflow round 1: the HomLocFacts ZONE re-freeze at gap-tested disorders (FROZEN)

Log: `imbrie/QF_GEO_log.md` §2. New file; no existing file edited. Lead decision D1 of that log
(advisor `QR_ADVISOR.md` answer 20, Q1, option (a), in the scale-invariant form below).

**Why.** `QRLE.HLFZoneJ5PassStmt` (J5 through the completed pass from the joint invariant `ZJ`) is false at
definition level for an arbitrary state (`QR_HLF2_log.md` §2: a fractional core gate `χ < 1` meeting a zone record
puts `(1 − χ)·S τ_B(S* g S) S*` into the split). The existing proof `QUZ.j5_wstateZ` needs gate one at the records
booked in the target zone (`QUZ.GateOne`, `QUZ.inHyp_pass`) and `DiagZ` before the pass (`QUZ.OutHyp.dg`). Both hold
at disorders where every in-`Q` birth of the class passes `GapOK` (`I1WAgree.birthGate_one`), and the consumers read
locality only at such disorders: `QRM11.SliceHomR` (the geo field's M11 input) and `QRGLHom.HomGaugeAt` quantify
over joint pairs of `D_c^{gap}`; the proofs compare a domain point with a POSITIVE DILATION of a domain point
(`QRM11L.smulD`, `QRGLHom.kbG_dil`), so the restriction is the dilation-invariant predicate `GapQ`, not membership
in `domRGap` (unit/hard clauses are not dilation invariant; `GapOK` is: `g_B` is a coordinate radius times a
constant, the birth matrix scales by `RunScl`).

**Frozen here.**
* `GapQ` — every in-`Q` birth (`bbox ⊆ Qu e`, the second conjunct of `QPGateL.GapClause`) passes `GapOK` in the
  class run `QRM11L.zD` at `ω`; `GapQDomStmt` (domain points are gap-tested), `GapQSclStmt` (dilation invariance).
* `HLFZoneJ5PassGDStmt` (operator half, at `GapQ` disorders): `ZJ` and `DiagZ` at `zoneR`, gate one at `zoneM`
  ⇒ `J5Z` and `DiagZ` at `zoneM` after the completed pass.
* `HLFGateOneQStmt` (gate half): at `GapQ` disorders, gate one at the records booked in `zoneM b j`.
* `HLFZoneQStmt`: `QRLE.HLFZoneStmt`'s body at `GapQ` disorders.
* `BirthLocHomRQ`, `BirthLocOwnRQ`: `QRGLHom.BirthLocHomR`, `QRM11L.BirthLocOwnR` with `GapQ ω ∧ GapQ ω'`.
* `HomOwnDilQ`, `HomGaugeStmtQ`: `QRGLHom.HomOwnDil` / `HomGaugeStmt` with the dilation identity asked only at
  joint pairs of `D_c^{gap}` (the only pairs where (a) reads it). `HomGaugeStmtQ` is the (a) leaf from now on.

**Proved here (sanity, no content):** `hlfZoneJ5Pass_of_GD` (the two halves give J5 + DiagZ through the pass at `GapQ` disorders).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel QPRun QPT1Def QUO2aRun

namespace QFGeoFrz
open QPFRow QPFRowGen SLRows QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QRM11L QRM12N

/-! ## 1. Gap-tested disorders -/

section Gap
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **`GapQ` (FROZEN).** At the disorder `ω`, every birth of the class's history whose birth box lies in `Qu e`
passes `GapOK` (gaps `≥ 2 g_B`) at the state after the completed pass of its clock, in the class run `zD`
(= `QRLE.zS`, `QRLE.zst_mSide`). The in-`Q` conjunct of `QPGateL.GapClause`, read on the run `zD`. -/
def GapQ (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) : Prop :=
  ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k, QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
    I1WAgree.GapOK (WT F T.fp γ ω) ω 0 (zD T F γ L e c ω k) q

/-- **(link 1, FROZEN)** domain points of `D_c^{gap}` are gap-tested. -/
def GapQDomStmt : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c : T2Class), ∀ x ∈ QPGateL.domRGap T F γ L e c,
    GapQ T F γ L e c (ofSample (QuC e) x)

/-- **(link 2, FROZEN)** `GapQ` is invariant under a positive dilation of the disorder. -/
def GapQSclStmt : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (t : ℝ), 0 < t →
    GapQ T F γ L e c ω → GapQ T F γ L e c (smulD t ω)

end Gap

/-! ## 2. The ZONE leaf split at gap-tested disorders -/

section Zone
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **J5-OP (FROZEN): the operator half.** At a gap-tested disorder and clock `j ≤ b.k`: the joint invariant
`ZJ` and `DiagZ` at the zone `zoneR b j` before the completed pass, and gate one at the records booked in
`zoneM b j` (`QUZ.GateOne`), give `J5Z` and `DiagZ` at `zoneM b j` after the pass (`QUZ.j5_wstateZ`,
`QUZ.dg_wstateZ`). `GapQ ω` is a premise because the split identity at gate one (`QUZf.splitT_localZ`, F4) reads
the frame/table/gap clauses of `QUZ.ZC`, which are inductive invariants of the run (carried through earlier
passes at gate one), not single-clock facts. -/
def HLFZoneJ5PassGDStmt : Prop :=
  QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, GapQ T F γ L e c ω → ∀ j ≤ b.k,
    QRLE.ZJ (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j) →
    QUZ.DiagZ (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j).Y.st →
    QUZ.GateOne (QRLE.zoneM F γ L b j) (QRLE.rS T F γ L e c ω j) →
      QUZ.J5Z (QRLE.zoneM F γ L b j) (QRLE.zS T F γ L e c ω j).st ∧
        QUZ.DiagZ (QRLE.zoneM F γ L b j) (QRLE.zS T F γ L e c ω j).st

/-- **GATEONE-Q (FROZEN): the gate half.** At a gap-tested disorder, at every clock `j ≤ b.k`, every register core
meeting a record booked in `zoneM b j` has gate one. -/
def HLFGateOneQStmt : Prop :=
  QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, GapQ T F γ L e c ω → ∀ j ≤ b.k,
    QUZ.GateOne (QRLE.zoneM F γ L b j) (QRLE.rS T F γ L e c ω j)

/-- **ZONE-Q (FROZEN).** `QRLE.HLFZoneStmt`'s body at gap-tested disorders. -/
def HLFZoneQStmt : Prop :=
  QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, GapQ T F γ L e c ω →
    ∃ Zr Zq : ℕ → Finset (Fin L), ∀ j ≤ b.k,
    QUSv.ZInv (Zr j) (QRLE.rS T F γ L e c ω j).Y.st ∧ QRLE.KmR F γ L b j ⊆ Zr j ∧
    (∀ cl, MFI.SupportedOn ((QRLE.rS T F γ L e c ω j).Y.st.part.cell cl ∪ (Zr j)ᶜ)
      ((QRLE.rS T F γ L e c ω j).Y.st.gate cl : Op L)) ∧
    (∀ cl, (QRLE.rS T F γ L e c ω j).Y.st.part.cell cl ⊆ Zr j →
      MFI.SupportedOn ((QRLE.rS T F γ L e c ω j).Y.st.part.cell cl)
        ((QRLE.rS T F γ L e c ω j).Y.st.gate cl : Op L)) ∧
    (∀ cl, ((QRLE.rS T F γ L e c ω j).Y.st.part.cell cl ∩ QRLE.KR F γ L b j).Nonempty →
      (QRLE.rS T F γ L e c ω j).Y.st.part.cell cl ⊆ Zr j) ∧
    QUSv.ZInv (Zq j) (QRLE.zS T F γ L e c ω j).st ∧ QRLE.KmR F γ L b j ⊆ Zq j

/-- Sanity: the two halves give J5 and `DiagZ` through the pass at gap-tested disorders. -/
theorem hlfZoneJ5Pass_of_GD (hO : HLFZoneJ5PassGDStmt T F γ G C dstar L e n c)
    (hG : HLFGateOneQStmt T F γ G C dstar L e n c) :
    QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, GapQ T F γ L e c ω → ∀ j ≤ b.k,
      QRLE.ZJ (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j) →
      QUZ.DiagZ (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j).Y.st →
        QUZ.J5Z (QRLE.zoneM F γ L b j) (QRLE.zS T F γ L e c ω j).st ∧
          QUZ.DiagZ (QRLE.zoneM F γ L b j) (QRLE.zS T F γ L e c ω j).st :=
  fun P hP v bv hv b hb hk hbb ω hω j hj hz hd =>
    hO P hP v bv hv b hb hk hbb ω hω j hj hz hd (hG P hP v bv hv b hb hk hbb ω hω j hj)

end Zone

/-! ## 3. The locality leaves at gap-tested disorders -/

section Loc
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **`BirthLocHomR` at gap-tested disorders (FROZEN).** -/
def BirthLocHomRQ (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec),
    CoreOwnAtP G P v bv → ∀ b ∈ c.hist, b.k < (c.rows.get v).t →
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S →
      ∀ ω ω' : Disorder, GapQ T F γ L e c ω → GapQ T F γ L e c ω' → AgreeRd F γ L b ω ω' →
        QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
          b.C b.B

/-- **`BirthLocOwnR` at gap-tested disorders (FROZEN).** -/
def BirthLocOwnRQ (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ ω ω' : Disorder, GapQ T F γ L e c ω → GapQ T F γ L e c ω' → AgreeRd F γ L b ω ω' →
      QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
        b.C b.B

variable {T F γ}

end Loc

/-! ## 4. HomOwnStmt' (a) with the dilation identity at joint pairs of `D_c^{gap}` only -/

section HomA
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **(b)'s conclusion at joint pairs of `D_c^{gap}` (FROZEN).** `QRGLHom.HomOwnDil` with `x` and
`dilB … u x` in `D_c^{gap}`. -/
def HomOwnDilQ {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (bv : PX.FH.BirthRec) : Prop :=
  ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) → ∀ x : crd (QuC e) → ℝ,
    x ∈ QPGateL.domRGap T F γ L e c → dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c →
    ∀ kb ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      HomOwn F γ L e (.core bv) (bixRec kb) →
        KbG (rowC T F γ sp L e c (c.rows.get v)) (dilB (P.d.pivot (P.d.group v)) u x) kb =
          (u v : ℂ) • KbG (rowC T F γ sp L e c (c.rows.get v)) x kb

/-- **(a), re-frozen (FROZEN, not proved; replaces `QRGLHom.HomGaugeStmt` as the open leaf of
`HomOwnStmt'`).** As `QRGLHom.HomGaugeStmt`, with `HomOwnDilQ` (dilation identity at joint pairs of `D_c^{gap}`)
in place of `HomOwnDil` (at every sample). -/
def HomGaugeStmtQ (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  QPGauge.Canon (F.D L) → DScale (F.D L) → ∀ P : Plan T F γ L e n c C dstar, AdmP G P →
    ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec), CoreOwnAtP G P v bv →
      (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
          (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j) →
      HomOwnDilQ T F γ sp P v bv → QRGLHom.HomGaugeAt T F γ sp P v bv

variable {T F γ sp}

end HomA

end QFGeoFrz
