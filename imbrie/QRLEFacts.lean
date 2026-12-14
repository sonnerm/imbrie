import imbrie.QRLE
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.I1RLDefs
import imbrie.QRM11L
import imbrie.I1OpRun

/-! # QRLEFacts · the fact leaf `HomLocFacts` split into per-fact statements (FROZEN) + assembly

Log: `imbrie/QR_HLF_log.md`. New file; no existing file edited.

**Boundary (log §1).** At `L = 0` no state has an ordinary record (`QULcL0.ord_empty_L0`), so `AllRec` is
vacuous there; for `0 < L` the start box `K 0 ⊆ zbox b` (the sites of `bbox b`) contains site `0` only if
`0 ∈ bbox b`, and then `AgreeRd` carries `J_{−1}` (`sampAgree_of_agreeRd`). Per class at `L = 0` the leaf is
not claimed (as `BirthLocOwnR` is not claimed for an arbitrary class).

**The boxes (Lemma R, concrete).** `K 0 = zbox b`; the radius about `b.S` of `K (j+1)` is the largest one at
which every birth of clock `j` whose block meets the box has its birth box (radius `padB (j+1)`, guard of
length `≤ gk j`) inside `bbox b`: `rK b (j+1) = padB (b.k+1) − padB (j+1) − gk j`; the pass box keeps half
of `K_cmp a_{j+1}`: `rKm b j = rK b j − K_cmp a_{j+1} / 2`. The families are intersections (so nested by
construction) and empty after `b.k`; every radius is a natural number, so every box holds `clip b.S`.

**The per-fact statements (FROZEN)**, all under the premise of `HomLocFacts` (`HLFCtx`), at every disorder
(single-run facts) or pair of disorders with `AgreeRd b` (difference sources), at the clocks `j ≤ b.k`:
`HLFZoneStmt` (zones: `ZInv`, `PrimSide` gate/cell clauses), `HLFClosStmt` (`AllClos`), `HLFNearStmt`
(`NearOK`), `HLFInterStmt` (`InterOK`), `HLFGuardStmt` (`GuardSepZ`), `HLFRegStmt` (`RegDisj`, injective new
cells), `HLFHermStmt` (Hermitian tables), `HLFSplitStmt` (chain read sets), `HLFRotStmt` (`RotSupp` of the
own rotations), `HLFBoxStmt` (`BoxOK`, history only), `HLFRqStmt` (window factors), `HLFRadStmt` (radii),
`HLFA0Stmt` (`C ⊆ B ⊆ S`). Bundle `HLFFacts`.

**Proved here** (`QRLEFactsAsm.lean`): the start (`SampAgree`), `WRel`, `FltLoc`, `SameVal`, `mode`, `orc`
(own rotations are equal where the birth matrices are), `AsgIn b` (from `GuardSepZ` at clock `b.k`, or
`pendOri` when `clip b.B = ∅`), and the assembly `homLocFacts_of_facts` / `allRec_birthLocHomR_of_facts`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat I1RLDefs QRM11L I1OpRun

/-! ## 1. The boxes -/

section Boxes
variable (F : RuleFam) (γ : ℝ) (L : ℕ)

/-- The radius of the birth box at PX clock `k` (`I1WRun.boxS`'s padding). -/
def padB (k : ℕ) : ℕ :=
  F.bp.Kcmp * (F.P γ).a k + (reach F.bp (F.P γ) k + F.bp.Cinv * (F.P γ).a k + 3)

/-- The sites of `Λ` in the `r`-box about the guard `S`. -/
def ballS (S : PP.Iv) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i => ((i : ℕ) : ℤ) ∈ (boxOf 0 L S r).sites

/-- **The sites of `bbox b`** in `Λ` (the start box). -/
def zbox (b : PX.FH.BirthRec) : Finset (Fin L) :=
  Finset.univ.filter fun i => ((i : ℕ) : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S

/-- **The radius of `K j`** about `b.S`. -/
def rK (b : PX.FH.BirthRec) : ℕ → ℕ
  | 0 => padB F γ (b.k + 1)
  | j + 1 => padB F γ (b.k + 1) - padB F γ (j + 1) - QUGSep.gk F.par j

/-- **The radius of the pass box `Km j`** about `b.S`. -/
def rKm (b : PX.FH.BirthRec) (j : ℕ) : ℕ := rK F γ b j - F.bp.Kcmp * (F.P γ).a (j + 1) / 2

/-- **The box `K j`** of Lemma R (before the pass of clock `j`). -/
def KR (b : PX.FH.BirthRec) (j : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i => j ≤ b.k ∧ (∀ m ≤ j, i ∈ ballS L b.S (rK F γ b m)) ∧
    ∀ m < j, i ∈ ballS L b.S (rKm F γ b m)

/-- **The pass box `Km j`** of Lemma R. -/
def KmR (b : PX.FH.BirthRec) (j : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i => j ≤ b.k ∧ (∀ m ≤ j, i ∈ ballS L b.S (rK F γ b m)) ∧
    ∀ m ≤ j, i ∈ ballS L b.S (rKm F γ b m)

end Boxes

/-! ## 2. The runs of the two sides, and the common premise -/

section Facts
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- The run of the M11L side at `ω` (`= runD`, `run_mSide`). -/
abbrev rS (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (j : ℕ) : I1WRun.WSt L :=
  run T.fp 0 c.hist (mSide T F γ L e c ω) j

/-- The filtered intermediate state of the M11L side at `ω` (`= zD`, `zst_mSide`). -/
abbrev zS (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (j : ℕ) : GState L :=
  zst T.fp 0 c.hist (mSide T F γ L e c ω) j

/-- **The premise of `HomLocFacts`**: an admissible plan, an own core `bv` of `v`, a birth `b` of the history
nested in `bbox bv` below the row's clock. -/
def HLFCtx (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)
    (Q : PX.FH.BirthRec → Prop) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec),
    CoreOwnAtP G P v bv → ∀ b ∈ c.hist, b.k < (c.rows.get v).t →
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S → Q b

variable (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)

/-- **ZONE (FROZEN).** At every disorder there are zones `Zr j` (run state) and `Zq j` (filtered intermediate
state) carrying the zone invariant, holding the pass box, with every cell gate on its cell plus the outside
of the zone (exactly on its cell inside it) and every cell meeting `K j` inside the zone. -/
def HLFZoneStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, ∃ Zr Zq : ℕ → Finset (Fin L), ∀ j ≤ b.k,
    QUSv.ZInv (Zr j) (rS T F γ L e c ω j).Y.st ∧ KmR F γ L b j ⊆ Zr j ∧
    (∀ cl, MFI.SupportedOn ((rS T F γ L e c ω j).Y.st.part.cell cl ∪ (Zr j)ᶜ)
      ((rS T F γ L e c ω j).Y.st.gate cl : Op L)) ∧
    (∀ cl, (rS T F γ L e c ω j).Y.st.part.cell cl ⊆ Zr j →
      MFI.SupportedOn ((rS T F γ L e c ω j).Y.st.part.cell cl) ((rS T F γ L e c ω j).Y.st.gate cl : Op L)) ∧
    (∀ cl, ((rS T F γ L e c ω j).Y.st.part.cell cl ∩ KR F γ L b j).Nonempty →
      (rS T F γ L e c ω j).Y.st.part.cell cl ⊆ Zr j) ∧
    QUSv.ZInv (Zq j) (zS T F γ L e c ω j).st ∧ KmR F γ L b j ⊆ Zq j

/-- **CLOS (FROZEN).** An atom booked meeting the pass box is supported in `K j`. -/
def HLFClosStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    QLShell.AllClos (KmR F γ L b j) (KR F γ L b j) (rS T F γ L e c ω j).Y

/-- **NEAR (FROZEN).** The pass facts of one state (`SelFin`, `Book`, `PosClos`, pending bookings in bases). -/
def HLFNearStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    I1RPPass.NearOK (WT F T.fp γ ω).P (KmR F γ L b j) (KR F γ L b j) (rS T F γ L e c ω j).Y

/-- **INTER (FROZEN).** (P2) and `Σ_q ⊆ B_q` of the intermediate state. -/
def HLFInterStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    I1RLRun.InterOK (zS T F γ L e c ω j)

/-- **GUARD (FROZEN).** The booking clauses of the step at the pass box. -/
def HLFGuardStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    QUSv.GuardSepZ (WT F T.fp γ ω).P (zS T F γ L e c ω j) (birthsAt c.hist j) (KmR F γ L b j)

/-- **REG (FROZEN).** Register facts: disjoint cores, injective new cells. -/
def HLFRegStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    I1TCover.RegDisj (rS T F γ L e c ω j).F ∧
    Function.Injective (PX.FH.oCell (L := L) (birthsAt c.hist j)
      (PX.FH.Reg.cc (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)))

/-- **HERM (FROZEN).** Tables are Hermitian. -/
def HLFHermStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    ∀ a, ((rS T F γ L e c ω j).Y.st.atom a).IsTable → ((rS T F γ L e c ω j).Y.st.atom a).op.IsHermitian

/-- **SPLIT (FROZEN).** The chain-aware split read set of every principal booked in the pass box lies in `K j`. -/
def HLFSplitStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    ∀ i, (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book ⊆ KmR F γ L b j →
      splitRd (rS T F γ L e c ω j)
        ((rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book) ⊆ KR F γ L b j

/-- **ROT (FROZEN).** The own rotations have the supports `RotSupp` at the pass box. -/
def HLFRotStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ (ω : Disorder), ∀ j ≤ b.k,
    QUGCfStep.RotSupp (fun q => (mSide T F γ L e c ω).R j q (zS T F γ L e c ω j)) (birthsAt c.hist j)
      (KmR F γ L b j)

/-- **BOX (FROZEN).** The box sizes of the step (history only). -/
def HLFBoxStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ j ≤ b.k,
    ∃ W, QPRLV2.BoxOK (birthsAt c.hist j) (KR F γ L b (j + 1)) W (KmR F γ L b j)

/-- **RQ (FROZEN).** The window factors of the principals booked in the pass box agree. -/
def HLFRqStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' → ∀ j ≤ b.k,
    ∀ (el : LocIso (KR F γ L b j) (rS T F γ L e c ω j).Y (rS T F γ L e c ω' j).Y)
      (g : OSub (KR F γ L b j) (rS T F γ L e c ω j).Y),
      (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book ⊆ KmR F γ L b j →
      (WT F T.fp γ ω').P.rq L (rS T F γ L e c ω' j).Y.st.part
          ((rS T F γ L e c ω' j).Y.st.ord.entry (el.eo g).1).book (rS T F γ L e c ω' j).Y.st.k =
        (WT F T.fp γ ω).P.rq L (rS T F γ L e c ω j).Y.st.part
          ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book (rS T F γ L e c ω j).Y.st.k

/-- **RAD (FROZEN).** The radii of the births whose block meets the next box agree. -/
def HLFRadStmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' → ∀ j ≤ b.k,
    ∀ q ∈ birthsAt c.hist j, (clip L q.2.1 ∩ KR F γ L b (j + 1)).Nonempty →
      rad ω (I1WRun.boxS F.bp (WT F T.fp γ ω).P 0 L (zS T F γ L e c ω j).st.k q.2.2) =
        rad ω' (I1WRun.boxS F.bp (WT F T.fp γ ω').P 0 L (zS T F γ L e c ω' j).st.k q.2.2)

/-- **A0 (FROZEN).** The births of the history satisfy `C ⊆ B ⊆ S`. -/
def HLFA0Stmt : Prop :=
  HLFCtx T F γ G C dstar L e n c fun _ => ∀ r ∈ c.hist, r.C.Sub r.B ∧ r.B.Sub r.S

/-- **The thirteen per-fact statements.** -/
structure HLFFacts : Prop where
  zone : HLFZoneStmt T F γ G C dstar L e n c
  clos : HLFClosStmt T F γ G C dstar L e n c
  near : HLFNearStmt T F γ G C dstar L e n c
  inter : HLFInterStmt T F γ G C dstar L e n c
  guard : HLFGuardStmt T F γ G C dstar L e n c
  reg : HLFRegStmt T F γ G C dstar L e n c
  herm : HLFHermStmt T F γ G C dstar L e n c
  split : HLFSplitStmt T F γ G C dstar L e n c
  rot : HLFRotStmt T F γ G C dstar L e n c
  box : HLFBoxStmt T F γ G C dstar L e n c
  rq : HLFRqStmt T F γ G C dstar L e n c
  rad : HLFRadStmt T F γ G C dstar L e n c
  a0 : HLFA0Stmt T F γ G C dstar L e n c

end Facts

end QRLE
