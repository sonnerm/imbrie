import imbrie.QFGeoAuditR1
import imbrie.QRLECons
import imbrie.QRRAEnd
import imbrie.QRM12W4b
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1RPVal
import imbrie.I1WRun
import imbrie.QLRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowII
import imbrie.QPFRowRad
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRLE
import imbrie.QRLEFacts
import imbrie.QRLEFactsAsm
import imbrie.QRLEFactsBox
import imbrie.QRLEFactsZoneArith
import imbrie.QRLEHom
import imbrie.QRLEOps
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QRM12N3
import imbrie.QUO2aRun

/-! # QFGeoHA · geo round 2: `HomGaugeStmtQ` (the gauge copy is the own run at `y`), reduction to the gauge-side facts

Log: `imbrie/QF_GEO_HA_log.md`. New file; no existing file edited.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QUO2aRun

namespace QFGeoHA
open QPFRow QPFRowGen QPFRowRad SLRows QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QPBXTCStop I1RLDefs I1RPVal QRM11L
  QRM12N QLRun I1OpRun I1OpStep I1WRun

section Sides
variable (ρ : FormalRow)

/-- The own side of the row at `y`. -/
abbrev ownS (y : ρ.κ → ℝ) : QRLE.Side ρ.L := QRLE.rSide ρ (ownG ρ y) (fun _ _ => false) y

/-- The gauge side of the row at base `x`, sample `y` (route `routeAC`). -/
abbrev gaugeS (x y : ρ.κ → ℝ) : QRLE.Side ρ.L :=
  QRLE.rSide ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x y) (modeOf ρ.tst) y

theorem zst_ownS (y : ρ.κ → ℝ) (j : ℕ) :
    QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j = zG ρ y j := by
  show FC.wPassC ρ.par' (W ρ y) (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j) = _
  rw [QRLE.run_rSide]
  rfl

theorem zst_gaugeS (x y : ρ.κ → ℝ) (j : ℕ) :
    QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j = QRRA.ZgCG ρ x y j := by
  show FC.wPassC ρ.par' (W ρ y) (QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j) = _
  rw [QRLE.run_rSide]

end Sides

section Indep
variable {L : ℕ}

theorem pass_k (par : I1FRun.Params) (W : WPar) (x : WSt L) :
    (FC.wPassC par W x).st.k = x.Y.st.k := rfl

theorem zst_id (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist) (s : QRLE.Side L)
    (hf : s.fl = fun _ => id) (j : ℕ) :
    QRLE.zst par o H s j = FC.wPassC par s.W (QRLE.run par o H s j) := by
  unfold QRLE.zst QRLE.mid
  rw [hf]
  rfl

/-- The register, the clock and the partition of a run do not depend on the provider, the table modes or the
gates: two sides with the same parameters and start agree on them (identity filters). -/
theorem run_indep (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist) (s s' : QRLE.Side L)
    (hW : s'.W = s.W) (hY : s'.Y0 = s.Y0) (hf : s.fl = fun _ => id) (hf' : s'.fl = fun _ => id) (j : ℕ) :
    (QRLE.run par o H s' j).F = (QRLE.run par o H s j).F ∧
      (QRLE.run par o H s' j).Y.st.k = (QRLE.run par o H s j).Y.st.k ∧
      (QRLE.run par o H s' j).Y.st.part = (QRLE.run par o H s j).Y.st.part := by
  induction j with
  | zero =>
    unfold QRLE.run
    rw [hY]
    exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hk : (QRLE.zst par o H s' j).st.k = (QRLE.zst par o H s j).st.k := by
      rw [zst_id par o H s hf, zst_id par o H s' hf', pass_k, pass_k, h2]
    rw [QRLE.run_succ, QRLE.run_succ]
    refine ⟨?_, ?_, ?_⟩
    · show cc (commitBs (cfg s'.W.par (QRLE.run par o H s' j).Y.st.k) (QRLE.run par o H s' j).F (birthsAt H j)) =
        cc (commitBs (cfg s.W.par (QRLE.run par o H s j).Y.st.k) (QRLE.run par o H s j).F (birthsAt H j))
      rw [hW, h1, h2]
    · show (QRLE.zst par o H s' j).st.k + 1 = (QRLE.zst par o H s j).st.k + 1
      rw [hk]
    · show sPart L (cc (commitBs (cfg s'.W.par (QRLE.run par o H s' j).Y.st.k) (QRLE.run par o H s' j).F
          (birthsAt H j))) =
        sPart L (cc (commitBs (cfg s.W.par (QRLE.run par o H s j).Y.st.k) (QRLE.run par o H s j).F
          (birthsAt H j)))
      rw [hW, h1, h2]

end Indep

/-! ## 2. The engine with provider/mode agreement asked only at births NEAR the output box `K (j+1)` -/

section EngineK
open QRLE
variable {L : ℕ}

/-- **STEP, near-`K` form (NEW, not proved; the first named missing statement).** `QRLE.LocStepStmt` with the
rotation and table-mode hypotheses asked only at the births whose guard meets the OUTPUT box `K`, not at every
birth whose guard lies in the value box `Kv`. A weaker hypothesis, so this implies `QRLE.LocStepStmt`. On paper true: the output values inside `K` read only the cell gates and table sums of the cells
meeting `K` (the new cells are the pairwise disjoint guards, `inj`; a rotation supported on `guard ∪ Kvᶜ` with the
guard missing `K ∪ (guards near K)` commutes with everything it meets). The existing proof (`QRLE.locStep` through
`stepLocTZ2`, `NearSplit` at the filter box `W`) asks the births near `W`. -/
def LocStepStmtK : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (c : PP.StepCfg) (Z Z' : GState L) (F : PP.Reg) (bs : List Trip)
    (rot rot' : Trip → unitaryGroup (Config L) ℂ) (cm cm' : Trip → Bool) (K Kv Zn Zn' : Finset (Fin L)),
    { P' with rq := P.rq } = P → K ⊆ Kv → LocY Kv Z Z' →
    I1RLRun.InterOK Z → I1RLRun.InterOK Z' → (∀ q ∈ bs, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2) →
    QUZ.C.StepSt2Z P P' Z Z' bs bs (FH.Reg.cc (cc (commitBs c F bs))) (FH.Reg.cc (cc (commitBs c F bs)))
      K Kv Zn Zn' →
    QUGCfStep.RotSupp rot bs Kv → QUGCfStep.RotSupp rot' bs Kv →
    (∀ q ∈ bs, (clip L q.2.1).Nonempty → I1RLStepAux.NearK K q → rot q = rot' q) →
    (∀ τ : TIx L bs, I1RLStepAux.NearK K (bs.get τ.1) →
      cm (bs.get τ.1) = cm' (bs.get τ.1) ∨
        ((cm (bs.get τ.1) = false →
            RunCanon (stepDataT P Z (cc (commitBs c F bs)) bs (fun i => rot (bs.get i))) τ) ∧
          (cm' (bs.get τ.1) = false →
            RunCanon (stepDataT P' Z' (cc (commitBs c F bs)) bs (fun i => rot' (bs.get i))) τ))) →
    LocY K (opStepT P c Z F bs (fun i => rot (bs.get i)) (fun i => cm (bs.get i))).1
      (opStepT P' c Z' F bs (fun i => rot' (bs.get i)) (fun i => cm' (bs.get i))).1

variable (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist)

/-- **The facts of one clock, near-`K` form**: `QRLE.LocClk` with the provider and table-mode agreements
(`orc`, `mode`) asked only at the births whose guard meets the next box `K1`. -/
structure LocClkA (s s' : Side L) (K Km K1 Zr Zr' Zq Zq' : Finset (Fin L)) (j : ℕ) : Prop where
  vz : QUZ.C.ValStZ s.W.P s'.W.P Km K Zr Zr' (run par o H s j).Y (run par o H s' j).Y
  near : I1RPPass.NearOK s.W.P Km K (run par o H s j).Y
  near' : I1RPPass.NearOK s'.W.P Km K (run par o H s' j).Y
  prim : PrimSide Km K Zr (run par o H s j)
  prim' : PrimSide Km K Zr' (run par o H s' j)
  inter : I1RLRun.InterOK (zst par o H s j)
  inter' : I1RLRun.InterOK (zst par o H s' j)
  step : QUZ.C.StepSt2Z s.W.P s'.W.P (zst par o H s j) (zst par o H s' j) (birthsAt H j) (birthsAt H j)
    (FH.Reg.cc (regN par o H s j)) (FH.Reg.cc (regN par o H s j)) K1 Km Zq Zq'
  rot : QUGCfStep.RotSupp (fun q => s.R j q (zst par o H s j)) (birthsAt H j) Km
  rot' : QUGCfStep.RotSupp (fun q => s'.R j q (zst par o H s' j)) (birthsAt H j) Km
  orc : LocEq Km (zst par o H s j) (zst par o H s' j) →
    ∀ q ∈ birthsAt H j, (clip L q.2.1).Nonempty → I1RLStepAux.NearK K1 q →
      s.R j q (zst par o H s j) = s'.R j q (zst par o H s' j)
  mode : ∀ τ : TIx L (birthsAt H j), I1RLStepAux.NearK K1 ((birthsAt H j).get τ.1) →
      s.cn j ((birthsAt H j).get τ.1) = s'.cn j ((birthsAt H j).get τ.1) ∨
        ((s.cn j ((birthsAt H j).get τ.1) = false → RunCanon (gStep par o H s j) τ) ∧
          (s'.cn j ((birthsAt H j).get τ.1) = false →
            RunCanon (stepDataT s'.W.P (zst par o H s' j) (regN par o H s j) (birthsAt H j)
              (fun i => s'.R j ((birthsAt H j).get i) (zst par o H s' j))) τ))
  radius : ∀ q ∈ birthsAt H j, (clip L q.2.1 ∩ K1).Nonempty →
    rad s.ω (boxS s.W.bp s.W.P o L (zst par o H s j).st.k q.2.2) =
      rad s'.ω (boxS s'.W.bp s'.W.P o L (zst par o H s' j).st.k q.2.2)

/-- **Two sides up to clock `N`, near-`K` form.** -/
structure LocRunA (s s' : Side L) (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  wrel : WRel s.W s'.W
  flt : FltLoc s.fl s'.fl
  a0 : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  start : LocInv (K 0) (run par o H s 0) (run par o H s' 0)
  clock : ∀ j < N, (∀ m ≤ j, LocInv (K m) (run par o H s m) (run par o H s' m)) →
    LocClkA par o H s s' (K j) (Km j) (K (j + 1)) (Zr j) (Zr' j) (Zq j) (Zq' j) j

variable {par o H}

theorem a0_birthsA {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRunA par o H s s' K Km Zr Zr' Zq Zq' N) (j : ℕ) :
    ∀ q ∈ birthsAt H j, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2 := by
  intro q hq
  unfold birthsAt at hq
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hq
  exact h.a0 β (List.mem_filter.1 hβ).1

theorem locZ_of_invA (hO : LocOps par) {s s' : Side L} {K Km K1 Zr Zr' Zq Zq' : Finset (Fin L)} {j : ℕ}
    (hw : WRel s.W s'.W) (hf : FltLoc s.fl s'.fl) (hKm : Km ⊆ K)
    (hc : LocClkA par o H s s' K Km K1 Zr Zr' Zq Zq' j) (hI : LocInv K (run par o H s j) (run par o H s' j)) :
    LocY Km (zst par o H s j) (zst par o H s' j) := by
  obtain ⟨⟨⟨e, hv⟩, hcg⟩, hreg, hgt⟩ := hI
  have hpa := hO.prim _ s.W.P s'.W.P Km K Zr Zr' _ _ hKm hw.P hc.vz hc.near hc.near' hc.prim hc.prim' hreg hgt e
    hv hcg
  have hpass := hO.pass _ s.W.P s'.W.P Km K Zr Zr' _ _ hKm hw.P hc.vz hc.near hc.near' e hv _ _ hpa
  refine hf j Km _ _ ⟨?_, ?_⟩
  · exact hpass
  · exact cellGt_mono hcg hKm

/-- **One clock of the engine, near-`K` form** (the frozen STEP replaced by `LocStepStmtK`). -/
theorem locInv_succA (hO : LocOps par) (hK : LocStepStmtK) {s s' : Side L}
    {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRunA par o H s s' K Km Zr Zr' Zq Zq' N) {j : ℕ} (hj : j < N)
    (hinv : ∀ m ≤ j, LocInv (K m) (run par o H s m) (run par o H s' m)) :
    LocInv (K (j + 1)) (run par o H s (j + 1)) (run par o H s' (j + 1)) := by
  have hI := hinv j le_rfl
  have hc := h.clock j hj hinv
  have hZ := locZ_of_invA hO h.wrel h.flt (h.mK j) hc hI
  have hk : (run par o H s' j).Y.st.k = (run par o H s j).Y.st.k := hI.y.1.elim fun e _ => e.k_eq
  have hreg := hI.reg
  have hcfg : cfg s'.W.par (run par o H s' j).Y.st.k = cfg s.W.par (run par o H s j).Y.st.k := by
    rw [h.wrel.par, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [run_succ, run_succ]
    show LocY (K (j + 1))
      (opStepT s.W.P (cfg s.W.par (run par o H s j).Y.st.k) (zst par o H s j) (run par o H s j).F
          (birthsAt H j) (fun i => s.R j ((birthsAt H j).get i) (zst par o H s j))
          (fun i => s.cn j ((birthsAt H j).get i))).1
      (opStepT s'.W.P (cfg s'.W.par (run par o H s' j).Y.st.k) (zst par o H s' j) (run par o H s' j).F
          (birthsAt H j) (fun i => s'.R j ((birthsAt H j).get i) (zst par o H s' j))
          (fun i => s'.cn j ((birthsAt H j).get i))).1
    rw [hcfg, hreg]
    exact hK _ s.W.P s'.W.P _ _ _ _ (birthsAt H j) (fun q => s.R j q (zst par o H s j))
      (fun q => s'.R j q (zst par o H s' j)) (s.cn j) (s'.cn j) (K (j + 1)) (Km j) (Zq j) (Zq' j) h.wrel.P
      (h.Km1 j) hZ hc.inter hc.inter' (a0_birthsA h j) hc.step hc.rot hc.rot' (hc.orc hZ.1) hc.mode
  · rw [run_succ, run_succ]
    show cc (commitBs (cfg s'.W.par (run par o H s' j).Y.st.k) (run par o H s' j).F (birthsAt H j)) =
      cc (commitBs (cfg s.W.par (run par o H s j).Y.st.k) (run par o H s j).F (birthsAt H j))
    rw [hcfg, hreg]
  · rw [run_succ, run_succ]
    refine hO.gate _ s.W s'.W s.ω s'.ω o _ _ _ _ (birthsAt H j) (K j) (K (j + 1)) (Km j) h.wrel
      ((h.Km1 j).trans (h.mK j)) hZ.1 hI.gt fun q hq hB => ?_
    obtain ⟨W0, hW0⟩ := hc.step.box
    have hBS : clip L q.2.1 ⊆ clip L q.2.2 := QUP4.clip_mono (a0_birthsA h j q hq).2
    have hnear : I1RLStepAux.NearK (K (j + 1)) q := by
      obtain ⟨z, hz⟩ := hB
      exact ⟨z, Finset.mem_inter.2 ⟨hBS (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩⟩
    have hSv : clip L q.2.2 ⊆ Km j := (hW0.inW q hq hnear).trans hW0.wv
    have hBn : (clip L q.2.1).Nonempty := by
      obtain ⟨z, hz⟩ := hB
      exact ⟨z, (Finset.mem_inter.1 hz).1⟩
    exact ⟨hc.step.gs.asg q hq hBn hSv, hc.step.gs'.asg q hq hBn hSv, hSv, hc.radius q hq hB⟩

theorem locInv_all_opsA (hO : LocOps par) (hK : LocStepStmtK) {s s' : Side L}
    {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRunA par o H s s' K Km Zr Zr' Zq Zq' N) :
    ∀ j ≤ N, ∀ m ≤ j, LocInv (K m) (run par o H s m) (run par o H s' m) := by
  intro j
  induction j with
  | zero =>
    intro _ m hm
    obtain rfl : m = 0 := by omega
    exact h.start
  | succ j ih =>
    intro hj m hm
    by_cases hmj : m ≤ j
    · exact ih (by omega) m hmj
    · obtain rfl : m = j + 1 := by omega
      exact locInv_succA hO hK h (by omega) (ih (by omega))

theorem locZ_of_opsA (hO : LocOps par) (hK : LocStepStmtK) {s s' : Side L}
    {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRunA par o H s s' K Km Zr Zr' Zq Zq' N) {j : ℕ} (hj : j < N) :
    LocY (Km j) (zst par o H s j) (zst par o H s' j) :=
  locZ_of_invA hO h.wrel h.flt (h.mK j) (h.clock j hj (locInv_all_opsA hO hK h j hj.le))
    (locInv_all_opsA hO hK h j hj.le j le_rfl)

end EngineK

/-! ## 3. The difference sources of the row sides: providers, table modes -/

section Rows
variable (ρ : FormalRow)

/-- **The aligned frame is the own frame, at a positive multiple** (matrix level): `rotAc` of the frame of `K_x`
at `u K_x` is the rule's rotation of `u K_x`, for a canonical scale-invariant rule. -/
theorem rot_eq_tested {L : ℕ} (D : Diag L) (hD : QPGauge.Canon D) (hDs : DScale D) (Q : Finset (Fin L))
    (Kx Ky : Op L) (u : ℝ) (hu : 0 < u) (hK : Ky = (u : ℂ) • Kx)
    (hH : ∀ e, (BHFibers.slice Q Kx e).IsHermitian) :
    QUO2b.rotAc Q (BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q Kx e)) Ky =
      BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q Ky e) := by
  subst hK
  rw [QRM12W4b.rotAc_smul_pos Q _ Kx hu, QUO2b.rotAc_rule hD Q Kx hH]
  refine QUO2b.controlled_congr Q fun e => ?_
  rw [QRM11W.slice_smul]
  exact (hDs Q _ u hu).symm

/-- The birth matrix does not read the window factor `rq`. -/
theorem birthOp_rq {L : ℕ} {P P' : PX.Params} (h : { P' with rq := P.rq } = P) (Z : GState L) (C B : PP.Iv) :
    birthOp P' Z C B = birthOp P Z C B := by
  rw [← h]
  rfl

theorem wRel_row (x y : ρ.κ → ℝ) : QRLE.WRel (W ρ x) (W ρ y) := ⟨rfl, rfl, rfl, rfl⟩

/-- **The providers agree** at a birth: given equal birth matrices on the two intermediate states (the locality
of the engine) and, at a tested birth, the dilation identity `K_y = u K_x` (`HomOwnDilQ`), the gauge copy's
rotation at the gauge state is the own rotation at the own state. -/
theorem prov_eq_row (hD : QPGauge.Canon (ρ.F.D ρ.L)) (hDs : DScale (ρ.F.D ρ.L)) {x y : ρ.κ → ℝ}
    (hx0 : I1WHerm.HermSt (start ρ x).st) {j : ℕ} {q : Trip} {Zg : GState ρ.L}
    (hbo : birthOp (W ρ y).P Zg q.1 q.2.1 = birthOp (W ρ y).P (zG ρ y j) q.1 q.2.1)
    (hhom : ρ.tst (j, q) → ∃ u : ℝ, 0 < u ∧ KbG ρ y (j, q) = (u : ℂ) • KbG ρ x (j, q)) :
    gaugeProvG ρ ρ.tst (pvAG ρ) x y j q Zg = ownG ρ y j q (zG ρ y j) := by
  by_cases hT : ρ.tst (j, q)
  · obtain ⟨u, hu, hK⟩ := hhom hT
    have h1 : birthOp (W ρ x).P Zg q.1 q.2.1 = birthOp (W ρ y).P Zg q.1 q.2.1 :=
      birthOp_rq (wRel_row ρ x y).P Zg q.1 q.2.1
    have hKy : birthOp (W ρ y).P (zG ρ y j) q.1 q.2.1 = (u : ℂ) • KbG ρ x (j, q) := hK
    have e1 : gaugeProvG ρ ρ.tst (pvAG ρ) x y j q Zg = pvAG ρ x j q Zg := by
      unfold gaugeProvG mixProv
      simp only [hT, ↓reduceIte]
    rw [e1]
    show QUO2b.rotAc (clip ρ.L q.2.1) (refG ρ x (j, q)) (birthOp (W ρ x).P Zg q.1 q.2.1) =
      sRot (W ρ y).P (ρ.F.D ρ.L) (zG ρ y j) q.1 q.2.1
    rw [h1, hbo]
    unfold sRot
    rw [hKy]
    exact rot_eq_tested (ρ.F.D ρ.L) hD hDs (clip ρ.L q.2.1) (KbG ρ x (j, q)) _ u hu rfl
      (slicesG_herm ρ hx0 (j, q))
  · have e1 : gaugeProvG ρ ρ.tst (pvAG ρ) x y j q Zg = ownG ρ y j q Zg := by
      unfold gaugeProvG mixProv
      simp only [hT, ↓reduceIte]
    rw [e1]
    show sRot (W ρ y).P (ρ.F.D ρ.L) Zg q.1 q.2.1 = sRot (W ρ y).P (ρ.F.D ρ.L) (zG ρ y j) q.1 q.2.1
    unfold sRot
    rw [hbo]

theorem runCanon_cast {L : ℕ} {Z Z' : GState L} (hZ : Z = Z') {R R' : PP.Reg} (hR : R = R') (P : PX.Params)
    (bs : List Trip) {t t' : Fin bs.length → unitaryGroup (Config L) ℂ} (ht : t = t') (τ : TIx L bs)
    (h : QRLE.RunCanon (stepDataT P Z R bs t) τ) : QRLE.RunCanon (stepDataT P Z' R' bs t') τ := by
  subst hZ hR ht
  exact h

/-- **The table modes agree or are canonical** (the `mode` field of the clock facts, near-`K` form): the gauge
side writes canonical tables exactly at the tested births, the own side the run's tables, which are canonical
there by (TC) at `y`. -/
theorem mode_row {x y : ρ.κ → ℝ} {j : ℕ} (htc : QRD7.TabCanonG ρ (modeOf ρ.tst) y j)
    (τ : TIx ρ.L (birthsAt ρ.hist j)) :
    (ownS ρ y).cn j ((birthsAt ρ.hist j).get τ.1) = (gaugeS ρ x y).cn j ((birthsAt ρ.hist j).get τ.1) ∨
      (((ownS ρ y).cn j ((birthsAt ρ.hist j).get τ.1) = false →
          QRLE.RunCanon (QRLE.gStep ρ.par' 0 ρ.hist (ownS ρ y) j) τ) ∧
        ((gaugeS ρ x y).cn j ((birthsAt ρ.hist j).get τ.1) = false →
          QRLE.RunCanon (stepDataT (gaugeS ρ x y).W.P (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j)
            (QRLE.regN ρ.par' 0 ρ.hist (ownS ρ y) j) (birthsAt ρ.hist j)
            (fun i => (gaugeS ρ x y).R j ((birthsAt ρ.hist j).get i)
              (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j))) τ)) := by
  by_cases hT : ρ.tst (j, (birthsAt ρ.hist j).get τ.1)
  · refine Or.inr ⟨fun _ => ?_, fun h => ?_⟩
    · have hc := htc τ (by unfold modeOf; exact decide_eq_true hT)
      have hc' : QRLE.RunCanon (stepDataT (W ρ y).P (QRD7.ZAG ρ y j) (QRD7.RgG ρ y j) (QRD7.bsG ρ j)
          (fun i => ownG ρ y j ((QRD7.bsG ρ j).get i) (QRD7.ZAG ρ y j))) τ := hc
      have hrun : QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j = QRD7.runAG ρ y j := QRLE.run_rSide ρ _ _ y j
      refine runCanon_cast (Z := QRD7.ZAG ρ y j) (zst_ownS ρ y j).symm ?_ _ (birthsAt ρ.hist j) ?_ τ hc'
      · show cc (commitBs (cfg (W ρ y).par (QRD7.runAG ρ y j).Y.st.k) (QRD7.runAG ρ y j).F (QRD7.bsG ρ j)) =
          cc (commitBs (cfg (W ρ y).par (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.k)
            (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).F (birthsAt ρ.hist j))
        rw [hrun]
      · funext i
        show ownG ρ y j _ (QRD7.ZAG ρ y j) = ownG ρ y j _ (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j)
        rw [zst_ownS]
        rfl
    · exfalso
      have : (gaugeS ρ x y).cn j ((birthsAt ρ.hist j).get τ.1) = true := decide_eq_true hT
      rw [this] at h
      exact Bool.noConfusion h
  · left
    have : (gaugeS ρ x y).cn j ((birthsAt ρ.hist j).get τ.1) = false := decide_eq_false hT
    rw [this]
    rfl


/-- **The provider agreement field** (`orc`, near-`K` form): the two intermediate states agree on `Km`, the items
of the birth are assigned inside `Km` on both, and at a tested birth the birth matrix at `y` is `u` times the one
at `x` (`HomOwnDilQ`): the rotations are equal. -/
theorem orc_row (hD : QPGauge.Canon (ρ.F.D ρ.L)) (hDs : DScale (ρ.F.D ρ.L)) {x y : ρ.κ → ℝ}
    (hx0 : I1WHerm.HermSt (start ρ x).st) {j : ℕ} {Km : Finset (Fin ρ.L)}
    (hY : LocEq Km (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j) (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j))
    {q : Trip}
    (hAo : QPGLoc.AsgIn (W ρ y).P Km (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j) q.1 q.2.1)
    (hAg : QPGLoc.AsgIn (W ρ y).P Km (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j) q.1 q.2.1)
    (hhom : ρ.tst (j, q) → ∃ u : ℝ, 0 < u ∧ KbG ρ y (j, q) = (u : ℂ) • KbG ρ x (j, q)) :
    (ownS ρ y).R j q (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j) =
      (gaugeS ρ x y).R j q (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) j) := by
  obtain ⟨el, hv⟩ := hY
  have hb := QPGLoc.birthOp_eq (P := (W ρ y).P) (P' := (W ρ y).P) el hv (QPGLoc.b_eq_of rfl el.k_eq) hAo hAg
  rw [zst_ownS ρ y j] at hb
  have h1 := prov_eq_row ρ hD hDs hx0 hb hhom
  show ownG ρ y j q (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) j) = gaugeProvG ρ ρ.tst (pvAG ρ) x y j q _
  rw [h1, zst_ownS]

/-- Hermitian states along the gauge side. -/
theorem herm_gauge (x y : ρ.κ → ℝ) (j : ℕ) :
    I1WHerm.HermSt (QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j).Y.st := by
  have h : QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j =
      runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x y) (modeOf ρ.tst) y j := QRLE.run_rSide ρ _ _ y j
  rw [h]
  exact (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ y) j).1

/-- **The window factor at the iso-corresponding principal agrees** (same sample, same partition, equal
physical bookings). -/
theorem rqW_congr {bp : BoxPar} {P : PX.Params} {ω : Disorder} {o : ℤ} {L : ℕ} (Q Q' : Partition L)
    (h : Q' = Q) (book' : Finset (Fin Q'.n)) (book : Finset (Fin Q.n))
    (hb : Q'.phys book' = Q.phys book) (k : ℕ) :
    PX.RT.rqW bp P ω o L Q' book' k = PX.RT.rqW bp P ω o L Q book k := by
  subst h
  unfold PX.RT.rqW PX.RT.boxP PX.RT.ctxP
  rw [hb]

/-- **The `rq` clause of the zone-form value facts** for the two row sides. -/
theorem rq_row (x y : ρ.κ → ℝ) (j : ℕ) {K : Finset (Fin ρ.L)}
    (el : LocIso K (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y (QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j).Y)
    (g : OSub K (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y) :
    (W ρ y).P.rq ρ.L (QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j).Y.st.part
        ((QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j).Y.st.ord.entry (el.eo g).1).book
        (QRLE.run ρ.par' 0 ρ.hist (gaugeS ρ x y) j).Y.st.k =
      (W ρ y).P.rq ρ.L (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.part
        ((QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.ord.entry g.1).book
        (QRLE.run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.k := by
  obtain ⟨-, hk, hpart⟩ := run_indep ρ.par' 0 ρ.hist (ownS ρ y) (gaugeS ρ x y) rfl rfl rfl rfl j
  show PX.RT.rqW ρ.F.bp (ρ.F.P ρ.γ) (ρ.emb y) 0 ρ.L _ _ _ = PX.RT.rqW ρ.F.bp (ρ.F.P ρ.γ) (ρ.emb y) 0 ρ.L _ _ _
  rw [hk]
  exact rqW_congr _ _ hpart _ _ (el.eo_book g) _

/-- **The conclusion of (a) from locality at the birth**: the two intermediate states agree on a box holding the
guard, and the items of the birth are assigned inside it on both: the gauge copy's birth matrix is the own run's. -/
theorem kgCG_eq_of_loc (x y : ρ.κ → ℝ) (kb : Bix) {Km : Finset (Fin ρ.L)}
    (el : LocIso Km (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) kb.1) (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) kb.1))
    (hv : ValAgree el)
    (hAo : QPGLoc.AsgIn (W ρ y).P Km (QRLE.zst ρ.par' 0 ρ.hist (ownS ρ y) kb.1) kb.2.1 kb.2.2.1)
    (hAg : QPGLoc.AsgIn (W ρ y).P Km (QRLE.zst ρ.par' 0 ρ.hist (gaugeS ρ x y) kb.1) kb.2.1 kb.2.2.1) :
    QRRA.KgCG ρ x y kb = KbG ρ y kb := by
  have hbo2 := QPGLoc.birthOp_eq (P := (W ρ y).P) (P' := (W ρ y).P) el hv (QPGLoc.b_eq_of rfl el.k_eq) hAo hAg
  rw [zst_ownS, zst_gaugeS] at hbo2
  show birthOp (W ρ x).P (QRRA.ZgCG ρ x y kb.1) kb.2.1 kb.2.2.1 = birthOp (W ρ y).P (zG ρ y kb.1) kb.2.1 kb.2.2.1
  rw [birthOp_rq (wRel_row ρ x y).P]
  exact hbo2

end Rows

/-! ## 4. The geometry: births near `K (j+1)` are nested -/

section Geo
variable {F : RuleFam} {γ : ℝ} {L : ℕ}

theorem bbox_eq' (k : ℕ) (S : PP.Iv) :
    QUBxRowsRef.bbox F γ L k S = (boxOf 0 L S (QRLE.padB F γ (k + 1))).sites := rfl

/-- **Lemma R, near form**: a birth of clock `j` whose guard meets the next box `K (j+1)` of `b` has its birth box
inside `bbox b` (`rK (j+1) + gk j + padB (j+1) = padB (b.k + 1)`). -/
theorem bbox_sub_of_near {b : PX.FH.BirthRec} {j : ℕ} {S : PP.Iv}
    (hnt : QRLE.padB F γ (j + 1) + QUGSep.gk F.par j ≤ QRLE.padB F γ (b.k + 1))
    (hlen : S.len ≤ QUGSep.gk F.par j) (hS0 : 0 ≤ b.S.hi)
    (hn : (clip L S ∩ QRLE.KR F γ L b (j + 1)).Nonempty) :
    QUBxRowsRef.bbox F γ L j S ⊆ QUBxRowsRef.bbox F γ L b.k b.S := by
  obtain ⟨p, hp⟩ := hn
  rw [Finset.mem_inter] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp2' : p ∈ QRLE.ballS L b.S (QRLE.rK F γ b (j + 1)) := by
    simp only [QRLE.KR, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    exact hp2.2.1 (j + 1) le_rfl
  have hpS : (p.val : ℤ) ∈ (boxOf 0 L b.S (QRLE.rK F γ b (j + 1))).sites := by
    unfold QRLE.ballS at hp2'
    exact (Finset.mem_filter.mp hp2').2
  have hpL : (p.val : ℤ) ≤ (L : ℤ) - 1 := by
    have := p.isLt
    omega
  have hpB : S.lo ≤ (p.val : ℤ) ∧ (p.val : ℤ) ≤ S.hi := PX.RS.mem_clip.mp hp1
  rw [bbox_eq', bbox_eq']
  refine QFGeoGOneCore.sites_box_mono (Nat.cast_nonneg _) hpL hpS hS0 hpB ⟨le_rfl, le_rfl⟩ hlen ?_
  have hr : QRLE.rK F γ b (j + 1) = QRLE.padB F γ (b.k + 1) - QRLE.padB F γ (j + 1) - QUGSep.gk F.par j := rfl
  omega

/-- A guard meeting `K (j+1)` forces `j + 1 ≤ b.k` (the boxes are empty after `b.k`). -/
theorem succ_le_of_near {b : PX.FH.BirthRec} {j : ℕ} {S : PP.Iv}
    (hn : (clip L S ∩ QRLE.KR F γ L b (j + 1)).Nonempty) : j + 1 ≤ b.k := by
  obtain ⟨p, hp⟩ := hn
  have hp2 := (Finset.mem_inter.1 hp).2
  simp only [QRLE.KR, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
  exact hp2.1

end Geo


/-! ## 5. The named gauge-side facts (the missing statements) -/

section GaugeFacts

/-- The cone-demoted row of `v`. -/
abbrev rowv (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    (v : Fin c.rows.length) : FormalRow := rowC T F γ sp L e c (c.rows.get v)

/-- **The dilation identity of the own run at a joint pair, cross form**: at the cone-demoted row of `v`, a joint
pair `(x, dilB piv u x)` of `v`'s group (both in `D_c^{gap}`), the frozen births nested in the birth box of the own
core `bw` of a row `w` of the group have birth matrices multiplied by `u w`. For `w = v`, `bw = bv` this is
`QFGeoFrz.HomOwnDilQ` (`HomOwnDilX … v v bv ↔ HomOwnDilQ …` is `Iff.rfl`). -/
def HomOwnDilX (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) (v w : Fin c.rows.length)
    (bw : PX.FH.BirthRec) : Prop :=
  ∀ u : Fin c.rows.length → ℝ, (∀ w', 0 < u w') → ∀ x : crd (QuC e) → ℝ,
    x ∈ QPGateL.domRGap T F γ L e c → dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c →
    ∀ kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)), HomOwn F γ L e (.core bw) (bixRec kb) →
      KbG (rowv T F γ sp L e c v) (dilB (P.d.pivot (P.d.group v)) u x) kb =
        (u w : ℂ) • KbG (rowv T F γ sp L e c v) x kb

/-- **(a) in cross form**: the gauge copy's birth matrix is the own run's at `y`, for the frozen births nested in
the birth box of the own core `bw` of the row `w`, at the cone-demoted row of `v`, below the clock of `w`. -/
def HomGaugeCrossAt (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) (v w : Fin c.rows.length)
    (bw : PX.FH.BirthRec) : Prop :=
  ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
    ∀ kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)), HomOwn F γ L e (.core bw) (bixRec kb) →
      kb.1 < (c.rows.get w).t →
      QRRA.KgCG (rowv T F γ sp L e c v) x y kb = KbG (rowv T F γ sp L e c v) y kb

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ)
  (e : CD.Key) (n : ℕ) (c : T2Class)

/-- The gauge side of the cone-demoted row of `v`, base `x`, sample `y`. -/
abbrev gSide (v : Fin c.rows.length) (x y : crd (QuC e) → ℝ) : QRLE.Side L :=
  gaugeS (rowv T F γ sp L e c v) x y

/-- Its run state at clock `j`. -/
abbrev gRun (v : Fin c.rows.length) (x y : crd (QuC e) → ℝ) (j : ℕ) : WSt L :=
  QRLE.run T.fp 0 c.hist (gSide T F γ sp L e c v x y) j

/-- Its filtered intermediate state (after the completed pass) at clock `j`. -/
abbrev gZst (v : Fin c.rows.length) (x y : crd (QuC e) → ℝ) (j : ℕ) : GState L :=
  QRLE.zst T.fp 0 c.hist (gSide T F γ sp L e c v x y) j

/-- **The engine's invariant at the clocks `≤ j`**: the own run and the gauge run agree on the boxes `K m` of the
birth `b` (names, values, cell gates, registers, gates of the intervals meeting the box). -/
def InvUpTo (v : Fin c.rows.length) (x y : crd (QuC e) → ℝ) (b : PX.FH.BirthRec) (j : ℕ) : Prop :=
  ∀ m ≤ j, QRLE.LocInv (QRLE.KR F γ L b m)
    (QRLE.run T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) m) (gRun T F γ sp L e c v x y m)

/-- **The context of the gauge facts**: the hypotheses of the cross form of `QFGeoFrz.HomGaugeStmtQ` (for
`w = v`, `bw = bv` exactly its hypotheses), a joint pair `(x, y)` of `v`'s group and a frozen birth `kb`
homogeneous for the own core `bw`, below the clock of `w`; `Q` is read at the record `bixRec kb`. -/
def GaugeCtx (Q : ∀ (_ : Fin c.rows.length) (_ _ : crd (QuC e) → ℝ) (_ : PX.FH.BirthRec), Prop) : Prop :=
  QPGauge.Canon (F.D L) → DScale (F.D L) → ∀ P : Plan T F γ L e n c C dstar, AdmP G P →
    ∀ (v w : Fin c.rows.length) (bw : PX.FH.BirthRec), P.d.group w = P.d.group v → CoreOwnAtP G P w bw →
      (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) x j) →
      HomOwnDilX T F γ sp P v w bw →
      ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
        ∀ kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)), HomOwn F γ L e (.core bw) (bixRec kb) →
          kb.1 < (c.rows.get w).t → Q v x y (bixRec kb)

/-- **G-ZONE (named, not proved).** `QFGeoFrz.HLFZoneQStmt`'s body for the GAUGE run, given the invariant at the
clocks `≤ j`: zones `Zr`, `Zq` of the run state and of the filtered intermediate state carrying the zone
invariant, holding the pass box, with the cell-gate supports. -/
def GZoneStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∃ Zr Zq : ℕ → Finset (Fin L), ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUSv.ZInv (Zr j) (gRun T F γ sp L e c v x y j).Y.st ∧ QRLE.KmR F γ L b j ⊆ Zr j ∧
    (∀ cl, MFI.SupportedOn ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl ∪ (Zr j)ᶜ)
      ((gRun T F γ sp L e c v x y j).Y.st.gate cl : Op L)) ∧
    (∀ cl, (gRun T F γ sp L e c v x y j).Y.st.part.cell cl ⊆ Zr j →
      MFI.SupportedOn ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl)
        ((gRun T F γ sp L e c v x y j).Y.st.gate cl : Op L)) ∧
    (∀ cl, ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl ∩ QRLE.KR F γ L b j).Nonempty →
      (gRun T F γ sp L e c v x y j).Y.st.part.cell cl ⊆ Zr j) ∧
    QUSv.ZInv (Zq j) (gZst T F γ sp L e c v x y j).st ∧ QRLE.KmR F γ L b j ⊆ Zq j

/-- **G-CLOS (named).** An atom of the gauge run booked meeting the pass box is supported in `K j`. -/
def GClosStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QLShell.AllClos (QRLE.KmR F γ L b j) (QRLE.KR F γ L b j) (gRun T F γ sp L e c v x y j).Y

/-- **G-NEAR (named).** The pass facts of the gauge run state. -/
def GNearStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    I1RPPass.NearOK (WT F T.fp γ (ofSample (QuC e) y)).P (QRLE.KmR F γ L b j) (QRLE.KR F γ L b j)
      (gRun T F γ sp L e c v x y j).Y

/-- **G-INTER (named).** `InterOK` of the gauge run's intermediate state. -/
def GInterStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j → I1RLRun.InterOK (gZst T F γ sp L e c v x y j)

/-- **G-GUARD (named).** The booking clauses of the step of the gauge run at the pass box. -/
def GGuardStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUSv.GuardSepZ (WT F T.fp γ (ofSample (QuC e) y)).P (gZst T F γ sp L e c v x y j)
      (birthsAt c.hist j) (QRLE.KmR F γ L b j)

/-- **G-SPLIT (named).** The chain-aware split read set of every principal of the gauge run booked in the pass box
lies in `K j`. -/
def GSplitStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    ∀ i, (gRun T F γ sp L e c v x y j).Y.st.part.phys
        ((gRun T F γ sp L e c v x y j).Y.st.ord.entry i).book ⊆ QRLE.KmR F γ L b j →
      QRLE.splitRd (gRun T F γ sp L e c v x y j) ((gRun T F γ sp L e c v x y j).Y.st.part.phys
        ((gRun T F γ sp L e c v x y j).Y.st.ord.entry i).book) ⊆ QRLE.KR F γ L b j

/-- **G-ROT (named).** The gauge provider's rotations (`rotAc` at the tested births, the rule elsewhere) have the
supports `RotSupp` at the pass box. -/
def GRotStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUGCfStep.RotSupp (fun q => (gSide T F γ sp L e c v x y).R j q (gZst T F γ sp L e c v x y j))
      (birthsAt c.hist j) (QRLE.KmR F γ L b j)

/-- **G-ASGEMPTY (named).** The one-sample assignment clause of the gauge run at a birth whose block misses `Λ`
(for a nonempty block it follows from G-GUARD, `homGaugeCross_of_facts`). -/
def GAsgEmptyStmt : Prop := GaugeCtx T F γ sp G C dstar L e n c fun v x y b =>
  InvUpTo T F γ sp L e c v x y b b.k → clip L b.B = ∅ →
    QPGLoc.AsgIn (WT F T.fp γ (ofSample (QuC e) y)).P (QRLE.KmR F γ L b b.k)
      (gZst T F γ sp L e c v x y b.k) b.C b.B

/-- **The gauge-side facts** (the single-state facts of the engine's clock facts for the gauge run). -/
structure GaugeFacts : Prop where
  zone : GZoneStmt T F γ sp G C dstar L e n c
  clos : GClosStmt T F γ sp G C dstar L e n c
  near : GNearStmt T F γ sp G C dstar L e n c
  inter : GInterStmt T F γ sp G C dstar L e n c
  guard : GGuardStmt T F γ sp G C dstar L e n c
  split : GSplitStmt T F γ sp G C dstar L e n c
  rot : GRotStmt T F γ sp G C dstar L e n c
  asgE : GAsgEmptyStmt T F γ sp G C dstar L e n c

end GaugeFacts

/-! ## 6. The reduction of `HomGaugeStmtQ` (and its cross form) -/

section Main
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ}
  {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **(a) in cross form from the per-fact statements of round 1 for the own run (`HLFFactsQ`), the near-`K` step
statement and the gauge-side facts.** The two runs compared are the gauge copy and the own run at the SAME sample
`y`; the engine `LocRunA` runs on the Lemma-R boxes of the birth `b` of the own core `bw` of `w`; the provider and
mode agreements are proved here (`orc_row`, `mode_row`), the births near the next box being nested
(`bbox_sub_of_near`) and hence homogeneous (`HomOwnDilX`). -/
theorem homGaugeCross_of_facts
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c) (hS0 : ∀ r ∈ c.hist, 0 ≤ r.S.hi)
    (hnt : ∀ (b : PX.FH.BirthRec) (j : ℕ), j + 1 ≤ b.k →
      QRLE.padB F γ (j + 1) + QUGSep.gk F.par j ≤ QRLE.padB F γ (b.k + 1))
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hK : LocStepStmtK)
    (hG : GaugeFacts T F γ sp G C dstar L e n c)
    (hCan : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L)) (P : Plan T F γ L e n c C dstar) (hP : AdmP G P)
    (v w : Fin c.rows.length) (bw : PX.FH.BirthRec) (hgrp : P.d.group w = P.d.group v)
    (hbw : CoreOwnAtP G P w bw)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) x j)
    (hdil : HomOwnDilX T F γ sp P v w bw) :
    HomGaugeCrossAt T F γ sp P v w bw := by
  intro x y hxy kb hkb hH hkw
  have hxy' := hxy
  obtain ⟨hx, hy, u, hu, hyu⟩ := hxy
  have hmem := (mem_bixG _).1 (Finset.mem_filter.1 hkb).1
  have hbmem : bixRec kb ∈ c.hist := by
    obtain ⟨j, q⟩ := kb
    exact QRGLHom.mem_hist_of_birthsAt hmem.2
  have hbtv : (bixRec kb).k < (c.rows.get v).t := hmem.1
  have hbt : (bixRec kb).k < (c.rows.get w).t := hkw
  have hbb := hH.1
  have hgω : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) y) := hD L e c y hy
  -- the own run (round 1)
  obtain ⟨Zr, Zq, hz⟩ := hF.zone P hP w bw hbw _ hbmem hbt hbb (ofSample (QuC e) y) hgω
  have hcl := hF.clos P hP w bw hbw _ hbmem hbt hbb
  have hne := hF.near P hP w bw hbw _ hbmem hbt hbb
  have hin := hF.inter P hP w bw hbw _ hbmem hbt hbb
  have hgu := hF.guard P hP w bw hbw _ hbmem hbt hbb
  have hre := hF.reg P hP w bw hbw _ hbmem hbt hbb
  have hhe := hF.herm P hP w bw hbw _ hbmem hbt hbb
  have hsp := hF.split P hP w bw hbw _ hbmem hbt hbb
  have hro := hF.rot P hP w bw hbw _ hbmem hbt hbb
  have hbo := hF.box P hP w bw hbw _ hbmem hbt hbb
  have ha0 := hF.a0 P hP w bw hbw _ hbmem hbt hbb
  -- the gauge run (named facts)
  obtain ⟨Zr', Zq', hz'⟩ := hG.zone hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hclG := hG.clos hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hneG := hG.near hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hinG := hG.inter hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hguG := hG.guard hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hspG := hG.split hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have hroG := hG.rot hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  have haE := hG.asgE hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  -- the homogeneity of the tested births near the next box
  have hhom : ∀ j ≤ (bixRec kb).k, ∀ q ∈ birthsAt c.hist j,
      I1RLStepAux.NearK (QRLE.KR F γ L (bixRec kb) (j + 1)) q → (rowv T F γ sp L e c v).tst (j, q) →
      ∃ u' : ℝ, 0 < u' ∧
        KbG (rowv T F γ sp L e c v) y (j, q) = (u' : ℂ) • KbG (rowv T F γ sp L e c v) x (j, q) := by
    intro j hjk q hq hnear hT
    have hjb : j + 1 ≤ (bixRec kb).k := succ_le_of_near hnear
    have hlenq := hlen P hP w bw hbw _ hbmem hbt hbb j hjk q hq
    have hnest := bbox_sub_of_near (hnt _ j hjb) hlenq (hS0 _ hbmem) hnear
    have hHom : HomOwn F γ L e (.core bw) (bixRec (j, q)) := ⟨hnest.trans hbb, hnest.trans hH.2⟩
    have hjc : j < (rowv T F γ sp L e c v).clock := lt_of_le_of_lt hjk hbtv
    have hix : (j, q) ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)) :=
      Finset.mem_filter.2 ⟨(mem_bixG _).2 ⟨hjc, hq⟩, hT⟩
    have := hdil u hu x hx (by rw [← hyu]; exact hy) (j, q) hix hHom
    exact ⟨u w, hu w, by rw [hyu]; exact this⟩
  have hx0 : I1WHerm.HermSt (start (rowv T F γ sp L e c v) x).st := QPS3.herm_start (rowv T F γ sp L e c v) x
  -- the engine run
  have hstart : QRLE.LocInv (QRLE.KR F γ L (bixRec kb) 0)
      (QRLE.run T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) 0)
      (QRLE.run T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) 0) := by
    have h0 : ∀ s : QRLE.Side L, QRLE.run T.fp 0 c.hist s 0 = wStart s.Y0 I1Geom.reg0 := fun s => rfl
    rw [h0, h0]
    exact QRLE.locInv_refl _ _
  have hrun : LocRunA T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) (gaugeS (rowv T F γ sp L e c v) x y)
      (QRLE.KR F γ L (bixRec kb)) (QRLE.KmR F γ L (bixRec kb)) Zr Zr' Zq Zq' ((bixRec kb).k + 1) := by
    refine ⟨QRLE.WRel.refl _, QRLE.fltLoc_id, ha0, QRLE.kmR_sub_kR _, QRLE.kR_succ_sub _, hstart,
      fun j hj hinv => ?_⟩
    have hjk : j ≤ (bixRec kb).k := Nat.lt_succ_iff.1 hj
    obtain ⟨z1, k1, g1, g2, g3, z2, k2⟩ := hz j hjk
    obtain ⟨z1', k1', g1', g2', g3', z2', k2'⟩ := hz' j hjk hinv
    refine
      { vz := ⟨QLShell.SameVal.refl _, z1, z1', k1, k1', hcl (ofSample (QuC e) y) j hjk, hclG j hjk hinv,
          fun el g _ => rq_row (rowv T F γ sp L e c v) x y j el g⟩
        near := hne (ofSample (QuC e) y) j hjk
        near' := hneG j hjk hinv
        prim := ⟨g1, g2, g3, hhe (ofSample (QuC e) y) j hjk, (hre (ofSample (QuC e) y) j hjk).1,
          hsp (ofSample (QuC e) y) j hjk⟩
        prim' := ⟨g1', g2', g3', fun a _ => (herm_gauge (rowv T F γ sp L e c v) x y j).atom a, ?_,
          hspG j hjk hinv⟩
        inter := hin (ofSample (QuC e) y) j hjk
        inter' := hinG j hjk hinv
        step := ⟨z2, z2', k2, k2', hgu (ofSample (QuC e) y) j hjk, hguG j hjk hinv,
          (hre (ofSample (QuC e) y) j hjk).2, (hre (ofSample (QuC e) y) j hjk).2, hbo j hjk⟩
        rot := hro (ofSample (QuC e) y) hgω j hjk
        rot' := hroG j hjk hinv
        orc := ?_
        mode := ?_
        radius := ?_ }
    · obtain ⟨hF', -, -⟩ := run_indep T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y)
        (gaugeS (rowv T F γ sp L e c v) x y) rfl rfl rfl rfl j
      show I1TCover.RegDisj (QRLE.run T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).F
      rw [hF']
      exact (hre (ofSample (QuC e) y) j hjk).1
    · intro hYm q hq hBn hnear
      obtain ⟨W0, hW0⟩ := hbo j hjk
      have hSv : clip L q.2.2 ⊆ QRLE.KmR F γ L (bixRec kb) j := (hW0.inW q hq hnear).trans hW0.wv
      exact orc_row (rowv T F γ sp L e c v) hCan hDs hx0 hYm
        (QPRLV2.AsgIn.mono ((hgu (ofSample (QuC e) y) j hjk).asg q hq hBn hSv) hSv)
        (QPRLV2.AsgIn.mono ((hguG j hjk hinv).asg q hq hBn hSv) hSv) (hhom j hjk q hq hnear)
    · intro τ _
      exact mode_row (rowv T F γ sp L e c v) (htc y hy j (lt_of_le_of_lt hjk hbtv)) τ
    · intro q hq hB
      obtain ⟨-, hk, -⟩ := run_indep T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y)
        (gaugeS (rowv T F γ sp L e c v) x y) rfl rfl rfl rfl j
      have hzk : (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).st.k =
          (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) j).st.k := by
        rw [zst_id _ _ _ _ rfl, zst_id _ _ _ _ rfl, pass_k, pass_k, hk]
      show rad _ (boxS _ _ 0 L (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) j).st.k q.2.2) =
        rad _ (boxS _ _ 0 L (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).st.k q.2.2)
      rw [hzk]
      rfl
  -- values-locality at the birth
  have hYb := locZ_of_opsA (QRLE.locOps T.fp) hK hrun (Nat.lt_succ_self (bixRec kb).k)
  obtain ⟨el, hv⟩ := hYb.1
  have hAo : QPGLoc.AsgIn (W (rowv T F γ sp L e c v) y).P (QRLE.KmR F γ L (bixRec kb) (bixRec kb).k)
      (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) (bixRec kb).k) (bixRec kb).C (bixRec kb).B := by
    have := QRLE.asgIn_of_guard (T := T) (F := F) (γ := γ) (e := e) (c := c) (ω := ofSample (QuC e) y)
      hbmem (ha0 _ hbmem).1 (QRLE.clip_sub_kmR _) (hgu (ofSample (QuC e) y) (bixRec kb).k le_rfl)
    rwa [← QRLE.zst_mSide] at this
  have hinvb : InvUpTo T F γ sp L e c v x y (bixRec kb) (bixRec kb).k :=
    fun m hm => locInv_all_opsA (QRLE.locOps T.fp) hK hrun _ (Nat.le_succ _) m hm
  have hSV : clip L (bixRec kb).S ⊆ QRLE.KmR F γ L (bixRec kb) (bixRec kb).k := QRLE.clip_sub_kmR (bixRec kb)
  have hgsb := hguG (bixRec kb).k le_rfl hinvb
  have hAg : QPGLoc.AsgIn (W (rowv T F γ sp L e c v) y).P (QRLE.KmR F γ L (bixRec kb) (bixRec kb).k)
      (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) (bixRec kb).k) (bixRec kb).C (bixRec kb).B := by
    by_cases hBn : (clip L (bixRec kb).B).Nonempty
    · have h1 := hgsb.asg ((bixRec kb).C, (bixRec kb).B, (bixRec kb).S) (QRLE.mem_birthsAt_self hbmem) hBn hSV
      exact QPRLV2.AsgIn.mono h1 hSV
    · exact haE hinvb (Finset.not_nonempty_iff_eq_empty.1 hBn)
  exact kgCG_eq_of_loc (rowv T F γ sp L e c v) x y kb el hv hAo hAg

/-- **`HomGaugeStmtQ` from the same inputs** (the case `w = v`, `bw = bv`). -/
theorem homGaugeStmtQ_of_facts
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c) (hS0 : ∀ r ∈ c.hist, 0 ≤ r.S.hi)
    (hnt : ∀ (b : PX.FH.BirthRec) (j : ℕ), j + 1 ≤ b.k →
      QRLE.padB F γ (j + 1) + QUGSep.gk F.par j ≤ QRLE.padB F γ (b.k + 1))
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hK : LocStepStmtK)
    (hG : GaugeFacts T F γ sp G C dstar L e n c) :
    QFGeoFrz.HomGaugeStmtQ T F γ sp G C dstar L e n c := by
  intro hCan hDs P hP v bv hb htc hdil x y hxy kb hkb hH
  exact homGaugeCross_of_facts hF hlen hS0 hnt hD hK hG hCan hDs P hP v v bv rfl hb htc hdil x y hxy kb hkb
    hH ((mem_bixG _).1 (Finset.mem_filter.1 hkb).1).1

end Main


/-! ## 7. At every record class of `F3g` (from the `t2s` field) -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`HLFFactsQ` at every record class of `F3g` from the `t2s` field** (round 1's chain). -/
theorem allRec_hlfFactsQ_F3g_of_t2s (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoZQ.HLFFactsQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  QFGeoZQTop.allRec_hlfFactsQ_F3g (QXFinal3.T3g Crec P q) G C dstar P q cut (QXFinal.legal_X P.densityBound hγ)
    rfl
    (QFGeoAuditR1.allRec_hlfZoneJ5PassGD_F3g_of_asg (QXFinal3.T3g Crec P q) G C dstar P q cut
      (QXFinal.legal_X P.densityBound hγ) rfl (QFGeoAsgStmt.allRec_hlfGuardAsg_F3g_of_t2s G C dstar P q hγ cut hl))
    (QFGeoGOneTop.allRec_hlfGateOneQ_F3g (QXFinal3.T3g Crec P q) G C dstar P q cut
      (QXFinal.legal_X P.densityBound hγ))
    (QFGeoAsgStmt.allRec_hlfGuardAsg_F3g_of_t2s G C dstar P q hγ cut hl)

/-- **The pad arithmetic at `F3g`**: `padB (j+1) + gk j ≤ padB (b.k+1)` for `j + 1 ≤ b.k`
(`ZoneArith` margin: `rK (j+1) ≥ 4`). -/
theorem hnt_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (b : PX.FH.BirthRec) (j : ℕ) (hj : j + 1 ≤ b.k) :
    QRLE.padB (QXFinal3.F3g Crec P q) γ (j + 1) + QUGSep.gk (QXFinal3.F3g Crec P q).par j ≤
      QRLE.padB (QXFinal3.F3g Crec P q) γ (b.k + 1) := by
  obtain ⟨hz1, -, -, -⟩ := QRLE.zoneArith_F3g (Crec := Crec) P q γ (d := 0) (by norm_num) b
  have h1 := hz1 (j + 1) hj
  have hr : QRLE.rK (QXFinal3.F3g Crec P q) γ b (j + 1) =
      QRLE.padB (QXFinal3.F3g Crec P q) γ (b.k + 1) - QRLE.padB (QXFinal3.F3g Crec P q) γ (j + 1) -
        QUGSep.gk (QXFinal3.F3g Crec P q).par j := rfl
  omega

/-- **HEADLINE (conditional): `HomGaugeStmtQ` at every record class of `F3g`**, from the `t2s` field, the near-`K`
step statement `LocStepStmtK` and the gauge-side facts. -/
theorem allRec_homGaugeStmtQ_F3g (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (sp : ℕ → ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000)
    (hK : LocStepStmtK)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => GaugeFacts (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HomGaugeStmtQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  exact homGaugeStmtQ_of_facts
    (allRec_hlfFactsQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLenAll (QXFinal3.T3g Crec P q) G C dstar cut (QXFinal.legal_X P.densityBound hγ)
      L ω j i t hcap pv τ hτ hne keep)
    (QFGeoGOneTop.allRec_histNonneg (QXFinal3.F3g Crec P q) γ cut L ω j i t hcap pv τ hτ hne keep)
    (hnt_F3g P q γ) (QFGeoConsLink.gapQDom_F3g P q γ) hK (hG L ω j i t hcap pv τ hτ hne keep)

/-- **Consumer check: `QRLE.HomOwnStmt'` at every record class of `F3g`** from the headline above and round 1's
`BirthLocHomRQ` (`QFGeoAuditR1.homOwnStmt'_F3g_of_Q` accepts `HomGaugeStmtQ` as typed). -/
theorem allRec_homOwnStmt'_F3g (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (sp : ℕ → ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000)
    (hK : LocStepStmtK)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => GaugeFacts (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c =>
      ∀ (_ : QPGauge.Canon ((QXFinal3.F3g Crec P q).D L)) (_ : DScale ((QXFinal3.F3g Crec P q).D L))
        (Pl : Plan (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e n c C dstar) (_ : AdmP G Pl)
        (v : Fin c.rows.length)
        (_ : ∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c,
          ∀ j < (c.rows.get v).t,
            QRD7.TabCanonG (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v))
              (modeOf (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v)).tst) x j)
        (bv : PX.FH.BirthRec),
        QRLE.HomOwnStmt' (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G Pl v bv := by
  intro L ω j i t hcap pv τ hτ hne keep hCan hDs Pl hP v htc bv
  exact QFGeoAuditR1.homOwnStmt'_F3g_of_Q P q
    (allRec_homGaugeStmtQ_F3g G C dstar P q sp hγ cut hl hK hG L ω j i t hcap pv τ hτ hne keep)
    (QFGeoAuditR1.allRec_birthLocHomRQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
    hCan hDs hP htc bv

end F3g

end QFGeoHA
