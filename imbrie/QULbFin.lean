import imbrie.QULbRun
import imbrie.QPLRPrin
import imbrie.QPLRT2
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover

/-! # QULbFin · corrected `T1LocR`, `T2LocR` and the assembly to `QAStatement` (worker QULb)

Round of 2026-12-07 19:00, item 3, row `QULb`; log `QU_LB_log.md`.

`QPLR.T1Loc`, `QPLR.T2Loc` (LOCRUN) ask, through `CRunC`/`TwoRuns`, RLV's `StepSt2` at every clock of
both completed runs, hence `GuardSep.asg` at EVERY birth of the clock, which F0 of `QU_GSEP_log.md`
breaks on the local run (Type I) and on the class run (Type II). Here the same residuals with the step
field as `QULb.StepSt2R` (`GuardSepR` at `Km k`):

* `T1RunsR` (twin of `QPLR.T1Runs`: `w`, `l` as `CRunCR`), `T1RunsR.two`,
  `locTransfer_ofR`, `prin_of_runsR`, `birthLocT1_ofR`;
* `T2RunsR` (twin of `QPLR.T2Runs` at upstream's `QuC` sample: `two` as `TwoRunsR`),
  `rowLocIn_ofR`, `birthLocT2_ofR`;
* `T1LocR`, `T2LocR` (`PrinRest`, `GateRest`, `RowRest`, `TestRest` unchanged);
* `prin_F3R`, `gate_F3R`, `t2_rl_F3R`: exactly the types of `QXFinal3.Remaining3.prin`, `.gate`, `.t2_rl`;
* `Remaining3LR` (`QPLR.Remaining3L` with `T1LocR`, `T2LocR`),
  `Remaining3LR.toRemaining3`, **`qaStatement_of_remaining3LR`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QULb

/-! ## 1. Type I -/

section T1
open QPT1Def QPRLT1

/-- **`QPLR.T1Runs` with the clock step as `StepSt2R`** (box families per witness clock `j`, horizon
`j + 1`; `w`, `l`: `CRunCR` of the witness's and of the local completed run; `hAL`, `iv`, `mid` as in
`T1Runs`). Non-vacuity: as `T1Runs`; every `CClockR` field is a statement on actual states that can
fail (`GuardSepR.asg` at births whose guard lies in `Km k`, `out` at every birth). -/
structure T1RunsR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H (K L e j) (Km L e j) (j + 1)
  hAL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ x ∈ decH r.1, x.C.Sub x.B ∧ x.B.Sub x.S
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    QLRun.LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QLRun.LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- `T1RunsR` at a witness is `TwoRunsR` (`QPLR.T1Runs.two`). -/
theorem T1RunsR.two (h : T1RunsR F par' γ K Km) {L : ℕ} {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    TwoRunsR par' (WT F par' γ ω) (WT F par' γ (QPLR.wL e ω)) (F.D L) ω (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) H (decH r.1)
      (K L e j) (Km L e j) (j + 1) :=
  ⟨CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2 (h.w L e r ω H μ j hW),
    CRunR.ofC rfl (decH_sorted r.1) (h.hAL L e r ω H μ j hW) (h.l L e r ω H μ j hW),
    h.iv L e r ω H μ j hW, h.mid L e r ω H μ j hW⟩

/-- **`QPLR.LocTransfer` from `T1RunsR` and `PrinRest`** at the box `K L e j j` (`QPLR.locTransfer_of`). -/
theorem locTransfer_ofR (h : T1RunsR F par' γ K Km)
    (R : QPLR.PrinRest F par' γ (fun L e j => K L e j j)) :
    QPLR.LocTransfer F par' γ (fun L e j => K L e j j) :=
  { R with
    locW := fun _ _ _ _ _ _ j hW => locCR _ _ _ _ _ _ _ _ (h.two hW).c j (Nat.le_succ j)
    locL := fun _ _ _ _ _ _ j hW => locCR _ _ _ _ _ _ _ _ (h.two hW).c' j (Nat.le_succ j)
    iv := fun L e r ω H μ j hW => h.iv L e r ω H μ j hW j (Nat.le_succ j) }

/-- **`PrinLocT1''` from `T1RunsR` and `PrinRest`** (`QPLR.prin_of_runs`). -/
theorem prin_of_runsR (h : T1RunsR F par' γ K Km)
    (R : QPLR.PrinRest F par' γ (fun L e j => K L e j j)) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    QPRLK.PrinLocT1'' F par' γ :=
  QPLR.prinLocT1''_of_loc (locTransfer_ofR h R) hsch

/-- **GLOC's `BirthLocT1`** from `T1RunsR` and the margin `GateRest` (`QPLR.birthLocT1_of`). -/
theorem birthLocT1_ofR (h : T1RunsR F par' γ K Km) (G : QPLR.GateRest F par' γ Km) :
    QPGLoc.BirthLocT1 F par' γ := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ?_⟩
  obtain ⟨hB, hS⟩ := G.loc L e r ω H μ j hW β hβ hbox
  have hk : β.k < j + 1 := Nat.lt_succ_of_le (decide_eq_true_eq.mp (List.mem_filter.1 hβ).2)
  exact (h.two hW).birthLoc β.k hk (c := (β.C, β.B, β.S))
    (QPLR.trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
    (QPLR.trips_of_mem (QPLR.mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS

end T1

/-! ## 2. Type II (upstream's `QuC` sample) -/

section T2
open QPT2Cat QPT2Cover

/-- **`QPLR.T2Runs` with `TwoRunsR`**: the full run (`fullRun … ω j`, history `rHY … j`) and the class
run (`frun … (ext (QuC e) ω)`, mask `maskFn (Qu e) c`, history `c.hist`), clocks `≤ j + 1`. -/
structure T2RunsR (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  two : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      QPRLT2.LocData F γ L ω j (key F γ ω L j i) c →
        TwoRunsR T.fp (wpar T F γ ω) (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) ω
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) c.hist
          (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)

variable {T : T2Par} {F : RuleFam} {γ : ℝ}
  {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}

/-- **RLV's `RowLocIn` from `T2RunsR` and `RowRest`** (`QPLR.rowLocIn_of`). -/
theorem rowLocIn_ofR (h : T2RunsR T F γ K Km) (R : QPLR.RowRest T F γ K) : QPRLV2Row.RowLocIn T F γ := by
  intro L ω j i t hf c hc r hr
  exact ⟨K L ω j (key F γ ω L j i) c r.t,
    (h.two L ω j i t hf c hc).loc r.t (hr.1.trans (Nat.le_succ j)), (R.win L ω j i t hf c hc r hr).1,
    (R.win L ω j i t hf c hc r hr).2⟩

/-- **GLOC's `BirthLocT2` from `T2RunsR` and `TestRest`** (`QPLR.birthLocT2_of`). -/
theorem birthLocT2_ofR (h : T2RunsR T F γ K Km) (G : QPLR.TestRest T F γ Km) :
    QPGLoc.BirthLocT2 T F γ := by
  refine ⟨fun L ω j i t hf c hc k q hq hbox => ?_⟩
  obtain ⟨hkj, hB, hS⟩ := G.loc L ω j i t hf c hc k q hq hbox
  exact (h.two L ω j i t hf c hc).birthLoc k (Nat.lt_succ_of_le hkj) (QPLR.trips_full hc hq) hq hB hS

end T2

/-! ## 3. The corrected residuals and the assembly at `F3` -/

/-- **The corrected Type I residual of LOCRUN** (`QPLR.T1Loc` with `T1RunsR`). Non-vacuity: as
`T1Loc`; `PrinRest.prinW` puts the principal inside `K j j`, `GateRest` puts the guards of the
births with box in `Q` inside `Km`, so empty boxes do not satisfy it. -/
def T1LocR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsR F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **The corrected Type II residual of LOCRUN** (`QPLR.T2Loc` with `T2RunsR`, at upstream's `QuC`
sample). Non-vacuity: `RowRest`, `TestRest` as in `T2Loc`. -/
def T2LocR (T : QPT2Cat.T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → QPT2Cat.T2Class → ℕ → Finset (Fin L),
    T2RunsR T F γ K Km ∧ QPLR.RowRest T F γ K ∧ QPLR.TestRest T F γ Km

section Fin
open QXFinal3

/-- **The field `Remaining3.prin` from `T1LocR`.** -/
theorem prin_F3R (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocR (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prin_of_runsR hr hp (fun _ => rfl)

/-- **The field `Remaining3.gate` from `T1LocR`.** -/
theorem gate_F3R (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocR (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hg⟩ := h γ hγ
  exact QPGLoc.gateLocT1_of (birthLocT1_ofR hr hg)

/-- **The field `Remaining3.t2_rl` from `T2LocR`.** -/
theorem t2_rl_F3R (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2LocR (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hw, ht⟩ := h γ hγ
  exact ⟨QPRLV2Row.row_loc_of (rowLocIn_ofR hr hw),
    QPGLoc.tests_loc_F3 P q hγ (birthLocT2_ofR hr ht)⟩

/-- **`QPLR.Remaining3L` with `T1LocR`, `T2LocR` in place of `T1Loc`, `T2Loc`.** -/
structure Remaining3LR (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2loc : ∀ γ, (F3 P q).InRange γ → T2LocR (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1loc : ∀ γ, (F3 P q).InRange γ → T1LocR (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LR.toRemaining3 {P : DisorderLaw} {q : Par} (h : Remaining3LR P q) : Remaining3 P q :=
  ⟨h.S_pos, h.bx, t2_rl_F3R P q h.t2loc, h.iso, prin_F3R P q h.t1loc, gate_F3R P q h.t1loc, h.meas,
    h.dr⟩

/-- **`QAStatement P` from `Remaining3LR`.** -/
theorem qaStatement_of_remaining3LR (P : DisorderLaw) {q : Par} (h : Remaining3LR P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P h.toRemaining3

end Fin

end QULb
