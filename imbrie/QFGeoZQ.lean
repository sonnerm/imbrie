import imbrie.QFGeoFrz
import imbrie.QFGeoZQRun
import imbrie.QRLEFactsTopZ
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L

/-! # QFGeoZQ · ZONE-Q and the locality chain at gap-tested disorders, from the two frozen halves (geo-r1-zq)

New file; no existing file edited. Plumbing only: copies of existing proofs with the restriction `GapQ` added.
The two open halves `QFGeoFrz.HLFZoneJ5PassGDStmt` and `QFGeoFrz.HLFGateOneQStmt` (and `HLFGuardAsgStmt`) are
HYPOTHESES here.

* `zj_runD'`: `QRLE.zj_run'` carrying `ZJ ∧ DiagZ` (the induction is `QFGeoZQRun.zj_runD`).
* `hlfZoneQ_of_halves`: `QRLE.hlfZone_of` for one `ω` with `GapQ ω`; the pass hypothesis is fed from
  `QFGeoFrz.hlfZoneJ5Pass_of_GD` (operator half and gate half).
* **NOT frozen, defined here:**
  - `HLFRotQStmt` : `QRLE.HLFRotStmt` at gap-tested disorders (`QRLE.hlfRot_of` reads the zone fact at `ω`, which is
    available only at gap-tested `ω`, so the `rot` field of the bundle needs the restriction); `hlfRotQ_of` derives it.
  - `HLFFactsQ` : `QRLE.HLFFacts` with `zone : QFGeoFrz.HLFZoneQStmt` and `rot : HLFRotQStmt`; the other eleven
    fields are the original statements.
  - `HomLocFactsQ` : `QRLE.HomLocFacts` with the premises `GapQ ω` and `GapQ ω'` added.
* `homLocFactsQ_of_facts` (zone fact used at `ω` and at `ω'` only), `birthLocHomRQ_of_engine` (engine
  `QRLE.locOps T.fp`), `birthLocOwnRQ_of_homRQ` and their `AllRec` forms (`piv ⊆ hist` by
  `QRLE.piv_sub_hist_recC`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QFGeoZQ
open QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QPBXTCStop QRM11L I1OpRun I1OpStep I1WRun

/-! ## 1. The induction with the run, intermediate state and register named -/

section Abstract
variable {L : ℕ} (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- `QFGeoZQRun.zj_runD` with the states `x k = wRunC`, `z k = wPassC (x k)` and the registers `rg k` named. -/
theorem zj_runD' (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (x : ℕ → WSt L) (z : ℕ → GState L)
    (rg : ℕ → PP.Reg) (hx : x = FC.wRunC par W D ω o Y0 F0 H)
    (hz : ∀ k, z k = FC.wPassC par W (x k)) (hrg : rg = QUExt.regC par W D ω o Y0 F0 H)
    (R M V : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : QRLE.ZJ (R 0) (x 0)) (hd0 : QUZ.DiagZ (R 0) (x 0).Y.st)
    (hMR : ∀ k ≤ N, M k ⊆ R k) (hVM : ∀ k < N, V k ⊆ M k)
    (hpass : ∀ k ≤ N, QRLE.ZJ (R k) (x k) →
      ∃ Oh, QRLE.PassS W.P (x k).Y.st (I1WTRun.compPrimT par W.P (x k).F (x k).gt (x k).Y.st)
        (R k) (M k) Oh)
    (hj5 : ∀ k < N, QRLE.ZJ (R k) (x k) → QUZ.DiagZ (R k) (x k).Y.st →
      QUZ.J5Z (M k) (z k).st ∧ QUZ.DiagZ (M k) (z k).st)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (z k) (birthsAt H k) (V k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (rg k)).cell (sCell (rg k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ∀ k < N, I1TStep.ClockH (x k).F (birthsAt H k))
    (hco : ∀ k < N, ∀ c0, ∃ c', (z k).st.part.cell c0 ⊆ (sPart L (rg k)).cell c')
    (hgc : ∀ k < N, ∀ Pc ∈ (rg k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (rg k)).cell c')
    (hk3 : ∀ k < N, ∀ Pc ∈ (rg k).cores, Pc.iv.Sub Pc.guard)
    (hg4 : ∀ k < N, ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ V k →
      ∀ q, AsgPend W.P (z k) (tC τ) q → (z k).st.part.phys ((z k).st.pend.entry q).base ⊆ clip L (tB τ))
    (hnext : ∀ k < N, R (k + 1) ⊆ QUSv.zoneStep (V k) (birthsAt H k)) :
    (∀ k ≤ N, QRLE.ZJ (R k) (x k)) ∧ (∀ k ≤ N, QUZ.DiagZ (R k) (x k).Y.st) ∧
      ∀ k ≤ N, QUSv.ZInv (M k) (z k).st := by
  subst hx
  have hz' : z = fun k => FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k) := funext hz
  subst hz'
  subst hrg
  exact QFGeoZQRun.zj_runD par W D ω o Y0 F0 H hH0 hb0 R M V N h0 hd0 hMR hVM hpass hj5 hgs hcell hR hco hgc
    hk3 hg4 hnext

end Abstract

/-! ## 2. ZONE-Q from the two halves -/

section Asm
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **ZONE-Q from the two halves.** `QRLE.hlfZone_of` at a gap-tested disorder `ω`: the pass hypothesis (J5 and
`DiagZ` through the completed pass from `ZJ` and `DiagZ`) comes from the operator half and the gate half
(`QFGeoFrz.hlfZoneJ5Pass_of_GD`); `DiagZ` at the start is the diagonality of the exact start's atoms. -/
theorem hlfZoneQ_of_halves (Da Cw Dr : ℕ → ℕ) (ha : QRLE.ZoneArith F γ Da Cw Dr)
    (hm : QRLE.HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr)
    (hO : QFGeoFrz.HLFZoneJ5PassGDStmt T F γ G C dstar L e n c)
    (hG : QFGeoFrz.HLFGateOneQStmt T F γ G C dstar L e n c)
    (hg : QRLE.HLFGuardStmt T F γ G C dstar L e n c)
    (hleft : QRLE.HLFGuardLeftStmt T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c) :
    QFGeoFrz.HLFZoneQStmt T F γ G C dstar L e n c := by
  have hjd := QFGeoFrz.hlfZoneJ5Pass_of_GD T F γ G C dstar L e n c hO hG
  intro P hP v bv hcore b hb hlt hsub ω hω
  have hm' := hm P hP v bv hcore b hb hlt hsub ω
  have hj' := hjd P hP v bv hcore b hb hlt hsub ω hω
  have hg' := hg P hP v bv hcore b hb hlt hsub ω
  have hh : 0 ≤ b.S.hi := hleft P hP v bv hcore b hb hlt hsub
  have hl := hlen P hP v bv hcore b hb hlt hsub
  have hS : PX.GF.StartS (startD T F γ L e c ω) := QUSup.startS_fstartY_any _ _ _ _ _ _ _
  have hrS : ∀ k, QRLE.rS T F γ L e c ω k = FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω)
      I1Geom.reg0 c.hist k := fun k => QRLE.run_mSide T F γ L e c ω k
  have hb0 := QRLE.bareF_of_startS hS
  have hbareR : ∀ k, QUZ.BareF (QRLE.rS T F γ L e c ω k).Y.st := fun k => by
    rw [hrS k]
    exact (QUZ.bareF_wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0 c.hist
      hb0 k).1
  have h0 : QRLE.ZJ (QRLE.zoneR F γ L b 0) (QRLE.rS T F γ L e c ω 0) := by
    rw [hrS 0]
    exact QRLE.zj_start (x := FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0
      c.hist 0) ⟨hS.s, hS.FA, hS.herm, hS.notab⟩ rfl _
  have hd0 : QUZ.DiagZ (QRLE.zoneR F γ L b 0) (QRLE.rS T F γ L e c ω 0).Y.st := by
    rw [hrS 0]
    exact fun j _ => hS.s.diag j
  have hmk : ∀ j ≤ b.k, QRLE.ZJ (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j) →
      ∃ Oh, QRLE.PassS (WT F T.fp γ ω).P (QRLE.rS T F γ L e c ω j).Y.st
        (I1WTRun.compPrimT T.fp (WT F T.fp γ ω).P (QRLE.rS T F γ L e c ω j).F (QRLE.rS T F γ L e c ω j).gt
          (QRLE.rS T F γ L e c ω j).Y.st) (QRLE.zoneR F γ L b j) (QRLE.zoneM F γ L b j) Oh := by
    intro j hj hzj
    obtain ⟨hbk, hpos, htab, hd, hcell, hrec, -⟩ := hm' j hj
    exact QRLE.passS_of_meta T.fp (WT F T.fp γ ω) hzj (hbareR j) hbk hpos htab
      (QRLE.zoneM_sub_zoneR ha b hj) hd hcell hrec (by omega) (QRLE.zone_reach ha hh hj)
  obtain ⟨hrun, -, hpz⟩ := zj_runD' T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0
    c.hist hS.herm hb0 (QRLE.rS T F γ L e c ω) (QRLE.zS T F γ L e c ω)
    (QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω))
    (funext hrS) (fun k => rfl)
    (funext fun k => by
      show QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω) k = _
      unfold QRLE.regN
      rw [QRLE.run_mSide]
      rfl)
    (QRLE.zoneR F γ L b) (QRLE.zoneM F γ L b) (QRLE.KmR F γ L b) b.k h0 hd0
    (fun k hk => QRLE.zoneM_sub_zoneR ha b hk) (fun k _ => QRLE.kmR_sub_zoneM b k) hmk
    (fun k hk hzj hdg => hj' k hk.le hzj hdg)
    (fun k hk => hg' k hk.le)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.2.2)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.1)
    (fun k hk => QRLE.zone_next ha hh hk (hl k hk.le))
  refine ⟨QRLE.zoneR F γ L b, QRLE.zoneM F γ L b, fun j hjk => ?_⟩
  have hcw := (hm' j hjk).2.2.2.2.1
  exact ⟨(hrun j hjk).z, (QRLE.kmR_sub_zoneM b j).trans (QRLE.zoneM_sub_zoneR ha b hjk),
    fun cl => ((hrun j hjk).f.fa cl).1, fun cl => ((hrun j hjk).f.fa cl).2,
    fun cl hne => QRLE.cell_in_zone ha hh (hcw cl) hne, hpz j hjk, QRLE.kmR_sub_zoneM b j⟩

end Asm

/-! ## 3. The bundle at gap-tested pairs -/

section Facts
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **ROT at gap-tested disorders** (NOT frozen; defined here): `QRLE.HLFRotStmt` with the premise `GapQ ω`. -/
def HLFRotQStmt : Prop :=
  QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, QFGeoFrz.GapQ T F γ L e c ω → ∀ j ≤ b.k,
    QUGCfStep.RotSupp (fun q => (QRLE.mSide T F γ L e c ω).R j q (QRLE.zS T F γ L e c ω j))
      (birthsAt c.hist j) (QRLE.KmR F γ L b j)

/-- **The per-fact bundle at gap-tested pairs** (NOT frozen; defined here): `QRLE.HLFFacts` with
`zone := QFGeoFrz.HLFZoneQStmt` and `rot := HLFRotQStmt` (ROT is derived from ZONE at the same disorder); the
other eleven fields are the original statements. -/
structure HLFFactsQ : Prop where
  zone : QFGeoFrz.HLFZoneQStmt T F γ G C dstar L e n c
  clos : QRLE.HLFClosStmt T F γ G C dstar L e n c
  near : QRLE.HLFNearStmt T F γ G C dstar L e n c
  inter : QRLE.HLFInterStmt T F γ G C dstar L e n c
  guard : QRLE.HLFGuardStmt T F γ G C dstar L e n c
  reg : QRLE.HLFRegStmt T F γ G C dstar L e n c
  herm : QRLE.HLFHermStmt T F γ G C dstar L e n c
  split : QRLE.HLFSplitStmt T F γ G C dstar L e n c
  rot : HLFRotQStmt T F γ G C dstar L e n c
  box : QRLE.HLFBoxStmt T F γ G C dstar L e n c
  rq : QRLE.HLFRqStmt T F γ G C dstar L e n c
  rad : QRLE.HLFRadStmt T F γ G C dstar L e n c
  a0 : QRLE.HLFA0Stmt T F γ G C dstar L e n c

/-- **`HomLocFacts` at gap-tested pairs** (NOT frozen; defined here): `QRLE.HomLocFacts` with the premises
`GapQ ω` and `GapQ ω'` added. -/
def HomLocFactsQ : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec),
    CoreOwnAtP G P v bv → ∀ b ∈ c.hist, b.k < (c.rows.get v).t →
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S →
      ∀ ω ω' : Disorder, QFGeoFrz.GapQ T F γ L e c ω → QFGeoFrz.GapQ T F γ L e c ω' →
        AgreeRd F γ L b ω ω' →
        ∃ (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ), b.k < N ∧
          QRLE.LocRun T.fp 0 c.hist (QRLE.mSide T F γ L e c ω) (QRLE.mSide T F γ L e c ω')
            K Km Zr Zr' Zq Zq' N ∧
          QPGLoc.AsgIn (WT F T.fp γ ω).P (Km b.k) (zD T F γ L e c ω b.k) b.C b.B ∧
          QPGLoc.AsgIn (WT F T.fp γ ω').P (Km b.k) (zD T F γ L e c ω' b.k) b.C b.B

variable {T F γ G C dstar L e n c}

/-- **ROT-Q from ZONE-Q and GUARD**: `QRLE.hlfRot_of` at gap-tested disorders. -/
theorem hlfRotQ_of (hz : QFGeoFrz.HLFZoneQStmt T F γ G C dstar L e n c)
    (hg : QRLE.HLFGuardStmt T F γ G C dstar L e n c) : HLFRotQStmt T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω hω j hj
  obtain ⟨Zr, Zq, h⟩ := hz P hP v bv hbv b hb hbt hbb ω hω
  obtain ⟨-, -, -, -, -, z2, k2⟩ := h j hj
  exact QRS5.rotSupp_own_zone (WT F T.fp γ ω).P (F.D L) z2 k2
    (hg P hP v bv hbv b hb hbt hbb ω j hj) j

/-- **The bundle without ROT**, ROT-Q derived. -/
theorem hlfFactsQ_of (hz : QFGeoFrz.HLFZoneQStmt T F γ G C dstar L e n c)
    (hc : QRLE.HLFClosStmt T F γ G C dstar L e n c)
    (hn : QRLE.HLFNearStmt T F γ G C dstar L e n c) (hi : QRLE.HLFInterStmt T F γ G C dstar L e n c)
    (hg : QRLE.HLFGuardStmt T F γ G C dstar L e n c) (hr : QRLE.HLFRegStmt T F γ G C dstar L e n c)
    (hh : QRLE.HLFHermStmt T F γ G C dstar L e n c) (hs : QRLE.HLFSplitStmt T F γ G C dstar L e n c)
    (hb : QRLE.HLFBoxStmt T F γ G C dstar L e n c) (hq : QRLE.HLFRqStmt T F γ G C dstar L e n c)
    (hd : QRLE.HLFRadStmt T F γ G C dstar L e n c) (ha : QRLE.HLFA0Stmt T F γ G C dstar L e n c) :
    HLFFactsQ T F γ G C dstar L e n c :=
  ⟨hz, hc, hn, hi, hg, hr, hh, hs, hlfRotQ_of hz hg, hb, hq, hd, ha⟩

/-- **`HomLocFactsQ` from the thirteen per-fact statements** (`0 < L`): `QRLE.homLocFacts_of_facts`, the zone
fact used at `ω` and at `ω'` only. -/
theorem homLocFactsQ_of_facts (hL : 0 < L) (h : HLFFactsQ T F γ G C dstar L e n c) :
    HomLocFactsQ T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω ω' hgω hgω' hω
  have hZ := h.zone P hP v bv hbv b hb hbt hbb
  obtain ⟨Zr, Zq, hz⟩ := hZ ω hgω
  obtain ⟨Zr', Zq', hz'⟩ := hZ ω' hgω'
  have hcl := h.clos P hP v bv hbv b hb hbt hbb
  have hne := h.near P hP v bv hbv b hb hbt hbb
  have hin := h.inter P hP v bv hbv b hb hbt hbb
  have hgu := h.guard P hP v bv hbv b hb hbt hbb
  have hre := h.reg P hP v bv hbv b hb hbt hbb
  have hhe := h.herm P hP v bv hbv b hb hbt hbb
  have hsp := h.split P hP v bv hbv b hb hbt hbb
  have hro := h.rot P hP v bv hbv b hb hbt hbb
  have hbo := h.box P hP v bv hbv b hb hbt hbb
  have hrq := h.rq P hP v bv hbv b hb hbt hbb ω ω' hω
  have hra := h.rad P hP v bv hbv b hb hbt hbb ω ω' hω
  have ha0 := h.a0 P hP v bv hbv b hb hbt hbb
  refine ⟨QRLE.KR F γ L b, QRLE.KmR F γ L b, Zr, Zr', Zq, Zq', b.k + 1, Nat.lt_succ_self _, ?_,
    QRLE.asgIn_of_guard hb (ha0 b hb).1 (QRLE.clip_sub_kmR b) (hgu ω b.k le_rfl),
    QRLE.asgIn_of_guard hb (ha0 b hb).1 (QRLE.clip_sub_kmR b) (hgu ω' b.k le_rfl)⟩
  refine ⟨QRLE.wRel_mSide T F γ L e c ω ω', QRLE.fltLoc_id, ha0, QRLE.kmR_sub_kR b, QRLE.kR_succ_sub b,
    QRLE.start_mSide e c (QRLE.sampAgree_of_agreeRd hL (QRLE.kR0_sub_zbox b) hω), fun j hj => ?_⟩
  have hjk : j ≤ b.k := Nat.lt_succ_iff.1 hj
  obtain ⟨z1, k1, g1, g2, g3, z2, k2⟩ := hz j hjk
  obtain ⟨z1', k1', g1', g2', g3', z2', k2'⟩ := hz' j hjk
  exact
    { vz := ⟨QRLE.sameVal_mSide ω ω', z1, z1', k1, k1', hcl ω j hjk, hcl ω' j hjk, hrq j hjk⟩
      near := hne ω j hjk
      near' := hne ω' j hjk
      prim := ⟨g1, g2, g3, hhe ω j hjk, (hre ω j hjk).1, hsp ω j hjk⟩
      prim' := ⟨g1', g2', g3', hhe ω' j hjk, (hre ω' j hjk).1, hsp ω' j hjk⟩
      inter := hin ω j hjk
      inter' := hin ω' j hjk
      step := ⟨z2, z2', k2, k2', hgu ω j hjk, hgu ω' j hjk, (hre ω j hjk).2, (hre ω j hjk).2, hbo j hjk⟩
      rot := hro ω hgω j hjk
      rot' := hro ω' hgω' j hjk
      orc := fun hY q hq hBn _ hS => QRLE.orc_mSide hY
        (QPRLV2.AsgIn.mono ((hgu ω j hjk).asg q hq hBn hS) hS)
        (QPRLV2.AsgIn.mono ((hgu ω' j hjk).asg q hq hBn hS) hS)
      mode := fun _ _ _ => Or.inl rfl
      radius := hra j hjk }

/-- **`BirthLocHomRQ` from the engine** (`QRLE.locOps T.fp`) and `HomLocFactsQ`. -/
theorem birthLocHomRQ_of_engine (hO : QRLE.LocOps T.fp) (hF : HomLocFactsQ T F γ G C dstar L e n c) :
    QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω ω' hgω hgω' hω
  obtain ⟨K, Km, Zr, Zr', Zq, Zq', N, hN, hR, ha, ha'⟩ := hF P hP v bv hbv b hb hbt hbb ω ω' hgω hgω' hω
  have hY := QRLE.locZ_of_ops hO hR hN
  rw [QRLE.zst_mSide, QRLE.zst_mSide] at hY
  obtain ⟨el, hv⟩ := hY.1
  exact ⟨Km b.k, el, hv, ha, ha'⟩

/-- **`BirthLocOwnRQ` is the case `b = bv` of `BirthLocHomRQ`**, given that the pivots are births of the history. -/
theorem birthLocOwnRQ_of_homRQ (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hpiv : ∀ b ∈ c.piv, b ∈ c.hist) : QFGeoFrz.BirthLocOwnRQ T F γ G C dstar L e n c :=
  fun P hP v b hb ω ω' hgω hgω' hω =>
    hL P hP v b hb b (hpiv b hb.1) hb.2.1 (subset_refl _) ω ω' hgω hgω' hω

end Facts

/-! ## 4. At every record class -/

section AllRecs
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **`HomLocFactsQ` at every record class** (`L = 0` vacuous: no ordinary record, `QULcL0.ord_empty_L0`). -/
theorem allRec_homLocFactsQ {cut : CutFam F γ}
    (h : AllRec F γ cut fun L e n c => HLFFactsQ T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => HomLocFactsQ T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ((QULcL0.ord_empty_L0 _).false i).elim
  · exact homLocFactsQ_of_facts hL (h L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocHomRQ` at every record class** from the per-fact statements. -/
theorem allRec_birthLocHomRQ_of_facts {cut : CutFam F γ}
    (h : AllRec F γ cut fun L e n c => HLFFactsQ T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c :=
  fun L ω j i t hcap pv τ hτ hne keep =>
    birthLocHomRQ_of_engine (QRLE.locOps T.fp) (allRec_homLocFactsQ h L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocOwnRQ` at every record class** from `BirthLocHomRQ` (the bridge `piv ⊆ hist` discharged). -/
theorem allRec_birthLocOwnRQ_of_homRQ {cut : CutFam F γ}
    (hL : AllRec F γ cut fun L e n c => QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => QFGeoFrz.BirthLocOwnRQ T F γ G C dstar L e n c :=
  fun L ω j i t hcap pv τ hτ hne keep =>
    birthLocOwnRQ_of_homRQ (hL L ω j i t hcap pv τ hτ hne keep) fun _ hb => QRLE.piv_sub_hist_recC hb

end AllRecs

end QFGeoZQ
