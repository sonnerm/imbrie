import imbrie.QRLEFacts
import imbrie.QUZfDefs
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPBXTCCertP
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QUZpSplit

/-! # QRLEFactsZone · the joint ZONE induction: invariant, zones, per-clock statements (FROZEN)

Log: `imbrie/QR_HLF2_log.md` §2. New file; no existing file edited.

`HLFZoneStmt` is an operator invariant of the class run `rS = runD = FC.wRunC …`. It is proved by ONE run
induction carrying the triple

    `ZJ Z x := QUSv.ZInv Z x.Y.st ∧ QUZp.FrS Z x.Y.st x.F ∧ QUZ.J5Z Z x.Y.st`

(support invariant, cell-gate + table supports, bare buffer (J5) inside the zone). Why all three
(audit `oracle_audit_2026-12-10/tail_zone.md` §5): the completed pass in zone form (`QUZp.zinv_wPassC`)
reads `QUZp.PassZ`, whose field `frs` IS the cell-gate/table support (so `ZInv` alone cannot be carried:
using `QUSv.zinv_run_box` to discharge `zpassC1_of`'s frame input would be circular), and whose field `lk`
is obtained by `QUZp.passZ_of` from (J5) inside the zone (`QU_Z_log.md` §3: as typed from `ZInv` alone the
pass statement is false). Non-circularity: at clock `j` every input of the pass is the triple at clock `j`
(before the pass) plus metadata/register facts (sample-free) and the GUARD leaf; the step reads the triple
after the pass; no statement reads its own conclusion.

Per operation (zones `zoneR b j` before the pass, `zoneM b j` after it, value box `V = KmR b j`):
* START: the triple at every zone at clock `0` (exact start: `QUSup.startS_fstartY_any`, `ZInv.of_exact`,
  `FrS.of_exact`, (J5) from `SInv.j5o`) — to be PROVED (no frozen statement needed);
* PASS, supports: `ZInv`, `FrS` at `zoneM` after the pass — PROVED upstream given the triple and metadata
  (`QUZp.passZ_of`, `zinv_wPassC`, `QUZf.frs_pass`, `FrS.anti`; the cells given up `Oh` from the diameters);
* PASS, (J5): **`HLFZoneJ5PassStmt`** (FROZEN, OPEN: the one operator clause not known gate-free; the
  existing proof `QUZ.j5_wstateZ` needs the in-zone splits diagonal, i.e. `GateOne`, cf. M12Z's Z5);
* STEP: all three at `zoneStep V bs` — PROVED upstream (`QUSv.zinv_step_box`, `QUZf.frs_step` with `V ⊆ Z`,
  `QUZi.j5F_step` from `QUZ.StepZ`), then `.anti` to `zoneR (j+1)`;
* metadata per clock: **`HLFZoneMetaStmt`** (FROZEN: bookings, `PosIval`, tables on one cell, diameters,
  `ClockH`, new cells = guards, (G4), coarsening, guards of the committed cores in cells, (K3));
* arithmetic: **`ZoneArith`** (FROZEN family inequality; at `F3`/`F3g` from the audit's §3 margins).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPT2Cat
  I1OpRun I1OpStep I1WRun

/-! ## 1. The joint invariant and the zones -/

/-- **The joint zone invariant of a run state** (zone `Z`). -/
structure ZJ {L : ℕ} (Z : Finset (Fin L)) (x : WSt L) : Prop where
  z : QUSv.ZInv Z x.Y.st
  f : QUZp.FrS Z x.Y.st x.F
  j5 : QUZ.J5Z Z x.Y.st

section Zones
variable (F : RuleFam) (γ : ℝ) (L : ℕ)

/-- **The zone before the pass of clock `j`**: the `rK j + gk j` ball about `b.S` (one guard more than `K j`,
so every cell meeting `K j` lies in it). -/
def zoneR (b : PX.FH.BirthRec) (j : ℕ) : Finset (Fin L) :=
  ballS L b.S (rK F γ b j + QUGSep.gk F.par j)

/-- **The zone after the pass of clock `j`**: the `rKm j + gk j` ball about `b.S`. -/
def zoneM (b : PX.FH.BirthRec) (j : ℕ) : Finset (Fin L) :=
  ballS L b.S (rKm F γ b j + QUGSep.gk F.par j)

end Zones

/-- **ZONEARITH (FROZEN).** The family's margins for the zones, at overhangs `Da` (atom diameter), `Cw`
(cell width), `Dr` (selected-record diameter): the pass margin covers two overhangs, the step margin covers
the next zone's pad plus two guards, the radii decrease, cells are at most one guard wide. -/
def ZoneArith (F : RuleFam) (γ : ℝ) (Da Cw Dr : ℕ → ℕ) : Prop :=
  ∀ b : PX.FH.BirthRec,
    (∀ j ≤ b.k, rKm F γ b j + 2 * (Da j + Cw j + Dr j + 2) ≤ rK F γ b j) ∧
    (∀ j < b.k, rK F γ b (j + 1) + QUGSep.gk F.par (j + 1) + 2 * QUGSep.gk F.par j ≤ rKm F γ b j) ∧
    (∀ m j, m ≤ j → j ≤ b.k → rKm F γ b j ≤ rKm F γ b m ∧ rK F γ b j ≤ rK F γ b m) ∧
    (∀ j, Cw j ≤ QUGSep.gk F.par j)

section Facts
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **ZONEMETA (FROZEN).** The sample-free per-clock facts of the class run used by the induction (metadata,
diameters, register), at every disorder and clock `j ≤ b.k`. -/
def HLFZoneMetaStmt (Da Cw Dr : ℕ → ℕ) : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, ∀ j ≤ b.k,
    -- bookings of records are bookings; positive atoms on intervals; tables on one cell
    (∀ i, (rS T F γ L e c ω j).Y.st.part.IsBooking ((rS T F γ L e c ω j).Y.st.ord.entry i).book) ∧
    I1MSupp.PosIval (rS T F γ L e c ω j).Y.st ∧
    (∀ a, ((rS T F γ L e c ω j).Y.st.atom a).IsTable → ∃ cl, ((rS T F γ L e c ω j).Y.st.atom a).book = {cl}) ∧
    -- diameters: atoms, cells, selected records
    QLPass.AllDiam (Da j) (rS T F γ L e c ω j).Y ∧
    (∀ cl, ∀ y ∈ (rS T F γ L e c ω j).Y.st.part.cell cl, ∀ z ∈ (rS T F γ L e c ω j).Y.st.part.cell cl,
      z.val ≤ y.val + Cw j) ∧
    (∀ i ∈ Weak.sel (WT F T.fp γ ω).P (rS T F γ L e c ω j).Y.st,
      ∀ y ∈ (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book,
      ∀ z ∈ (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book,
        z.val ≤ y.val + Dr j) ∧
    -- register clauses of the step
    I1TStep.ClockH (rS T F γ L e c ω j).F (birthsAt c.hist j) ∧
    (∀ τ : TIx L (birthsAt c.hist j),
      (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell
        (sCell (regN T.fp 0 c.hist (mSide T F γ L e c ω) j) (birthsAt c.hist j) τ) =
          clip L (I1VCompose.tS τ)) ∧
    (∀ τ : TIx L (birthsAt c.hist j), clip L (I1VCompose.tS τ) ⊆ KmR F γ L b j →
      ∀ q, AsgPend (WT F T.fp γ ω).P (zS T F γ L e c ω j) (tC τ) q →
        (zS T F γ L e c ω j).st.part.phys ((zS T F γ L e c ω j).st.pend.entry q).base ⊆ clip L (tB τ)) ∧
    (∀ c0, ∃ c', (zS T F γ L e c ω j).st.part.cell c0 ⊆
      (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell c') ∧
    (∀ Pc ∈ (regN T.fp 0 c.hist (mSide T F γ L e c ω) j).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell c') ∧
    (∀ Pc ∈ (regN T.fp 0 c.hist (mSide T F γ L e c ω) j).cores, Pc.iv.Sub Pc.guard)

/-- **ZONEJ5PASS (FROZEN, OPEN).** The bare buffer (J5) inside the zone after the completed pass, from the
joint invariant before it. -/
def HLFZoneJ5PassStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, ∀ j ≤ b.k,
    ZJ (zoneR F γ L b j) (rS T F γ L e c ω j) →
      QUZ.J5Z (zoneM F γ L b j) (zS T F γ L e c ω j).st

end Facts

end QRLE
