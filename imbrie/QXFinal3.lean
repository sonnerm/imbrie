import imbrie.QXFinal2
import imbrie.QXFinal
import imbrie.QPConstExCut
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QPConstExLegal
import imbrie.QPConstExPre
import imbrie.QPConstExRule
import imbrie.QPConstExT2
import imbrie.QPBXCount
import imbrie.QPCIRegFinal
import imbrie.QPRLKRow

/-! # QXFinal3 · final assembly after the QA round (package FIN3)

Log: `QP_FIN3_log.md`.

`QXFinal2.qaStatement_of_remaining2 : Remaining2 P q → QAStatement P` at `F2 = FX ρ₀ εX`. Here the
packages finished since FIN2 are plugged in, and what is still open is collected in
`Remaining3 P q`:

* **BX** (`QPBX.restHyp_actual`, `QPBX.countHyp_actual`, `short` via `ecat_ge3`): Type II is the
  single field `bx : QPBX.BXTheorem …`. FIN2's `bx`, `count`, `kept`, `budget`, `rowsOK`, `pivOK`
  are gone (`CountHyp.box`, `hist_card`, `hist_bits` are proved by `QPBXHist`).
* **SCENE2** (`QPCI.Reg.scene_FX_all`): FIN2's `scene` becomes `iso : QPCI.Reg.IsoHyp`, at
  `C_rem = CremX` (fixed, no longer a parameter).
* **RL3 + DR2** (`QPRLK.t1Hyp''_of`, `QPRLK.typeI_price''`, `rI''`, `EI''`): Type I on the new
  row keys. FIN2's `t1_rl` (`RLT1Hyp'`, whose `val'` RL3 found false at some witnesses) and
  `t1_hexp` (on `Dr'`) are replaced by `prin` (`PrinLocT1''`: `ex`, `val`), `gate`
  (`GateLocT1.lam`), `meas` (`meas''`) and `dr` (`DRT1Hyp''`).

**The family changes**: `F3 P q = FX ρ₀ (εX3 P q)` with
`εX3 = min(min(eIIof ρ₀ E_enc, εAll ρ₀ S CremX), min(eI3 P, eDR δ C_Q))`:
`eI` becomes `eI3` (with `E_I''` in place of `E_I`), the cut `eDR δ C_Q` of DR2 is added, and
`C_rem := CremX`. `E_enc` is no longer free: it is `EencOf q = max 0 ((K_bits + 1) log 2)` at BX's
counting constants, so FIN2's `Eenc_nonneg`, `Eenc_ge` are theorems. BX's four budget constants
are fixed at the largest values `restHyp_actual` allows (`cBX`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel QPConstEx QXFinal QXFinal2

namespace QXFinal3

/-! ## Parameters, constants and the cut -/

/-- **The free parameters of FIN3.** `par1` (Type I filter, also Type II's `fp`); `S` (CI's
interaction budget); `M` (the shift of BX's history code, `hBOf … M`); `cO, cB, cW` (BX's
tree-program constants, CP2-T (6.1)–(7.3), the `Spec` constants `c.cO, c.cB, c.cW`); `δ`, `CQ`
(DR2's run constants `δ = β_B τ/2 − κ_B` and `C_Q`, entering only the cut `eDR δ C_Q`). -/
structure Par where
  par1 : I1FRun.Params
  S : ℝ
  M : ℕ
  cO : ℝ
  cB : ℝ
  cW : ℝ
  δ : ℝ
  CQ : ℝ≥0

/-- CBOX's seed constant `C_seed = 144978`. -/
abbrev Cseed : ℕ := 144978

/-- BX's `K_bits` at `c_Q = C_seed`, `h_O = hOf`, `h_B = hBOf … M` (at `parT`, the family's `par`). -/
def Kb (q : Par) : ℝ :=
  QPT2Code.Kbits ((Cseed : ℕ) : ℝ) (QPBX.hOf parT ((Cseed : ℕ) : ℝ))
    (QPBX.hBOf parT ((Cseed : ℕ) : ℝ) q.M) q.cO q.cB q.cW

/-- **`E_enc`, chosen**: the least admissible value `(K_bits + 1) log 2` (clipped at `0`). -/
def EencOf (q : Par) : ℝ := max 0 ((Kb q + 1) * Real.log 2)

theorem EencOf_nonneg (q : Par) : 0 ≤ EencOf q := le_max_left _ _

theorem EencOf_ge (q : Par) : (Kb q + 1) * Real.log 2 ≤ EencOf q := le_max_right _ _

/-- The Type II parameters: QC4's `T2of ρ₀ par1 E_enc`. -/
abbrev T3 (P : DisorderLaw) (q : Par) : QPT2Cat.T2Par := T2of P.densityBound q.par1 (EencOf q)

/-- **BX's constants, chosen**: `C_bx = C/2`, `ρ`, `C_E`, `V` at T2B's `K2` (the largest values
`QPBX.restHyp_actual` allows; `Spec` only weakens as they grow, by inspection of its fields,
not proved in Lean), the flow constants from `q`. -/
def cBX (q : Par) : QPBX.Consts := ⟨CT2 / 2, ρT2, CET2, VT2, q.cO, q.cB, q.cW⟩

/-- T1B's Type I band on the new catalogue: `exp(−(E_I'' + λ + log 12)/η_I)` (`E_I''` read at
`FT ρ₀`; it is the same at every cut, `EI''_eq`). -/
def eI3 (P : DisorderLaw) : ℝ :=
  Real.exp (-(QPRLK.EI'' P (FT P.densityBound) K1 + lamT + Real.log 12) / ηI)

/-- **The cut of FIN3**. -/
def εX3 (P : DisorderLaw) (q : Par) : ℝ :=
  min (min (eIIof P.densityBound (EencOf q)) (QPConstExRate.εAll P.densityBound q.S QPCI.Reg.CremX))
    (min (eI3 P) (QPDRA.eDR q.δ q.CQ))

theorem εX3_pos (P : DisorderLaw) (q : Par) (hS : 0 < q.S) : 0 < εX3 P q :=
  lt_min (lt_min (eIIof_pos _ _) (QPConstExRate.εAll_pos _ hS QPCI.Reg.CremX_nonneg))
    (lt_min (Real.exp_pos _) (QPDRA.eDR_pos _ _ q.CQ.2))

theorem εX3_le_II (P : DisorderLaw) (q : Par) : εX3 P q ≤ eIIof P.densityBound (EencOf q) :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem εX3_le_All (P : DisorderLaw) (q : Par) :
    εX3 P q ≤ QPConstExRate.εAll P.densityBound q.S QPCI.Reg.CremX :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem εX3_le_CI (P : DisorderLaw) (q : Par) : εX3 P q ≤ QPConstExCI.εCI q.S QPCI.Reg.CremX :=
  (εX3_le_All P q).trans (min_le_left _ _)

theorem εX3_le_rate (P : DisorderLaw) (q : Par) :
    εX3 P q ≤ QPConstExRate.eRate P.densityBound q.S :=
  (εX3_le_All P q).trans (min_le_right _ _)

theorem εX3_le_I (P : DisorderLaw) (q : Par) : εX3 P q ≤ eI3 P :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem εX3_le_DR (P : DisorderLaw) (q : Par) : εX3 P q ≤ QPDRA.eDR q.δ q.CQ :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- **The family of FIN3**: `FX ρ₀ εX3`. -/
abbrev F3 (P : DisorderLaw) (q : Par) : QPRun.RuleFam := FX P.densityBound (εX3 P q)

theorem EI''_eq (P : DisorderLaw) (ρ0 : ℝ≥0) (εx : ℝ) :
    QPRLK.EI'' P (FX ρ0 εx) K1 = QPRLK.EI'' P (FT ρ0) K1 := rfl

/-- The measurable-window condition of `QPRLK.RLT1Hyp''` (RL3's `meas''`), as a predicate. -/
def Meas'' (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey''),
    MeasurableSet {x | x ∈ QPRLK.Dr'' F par' γ L e n r ∧
      |QPRLK.Fr'' F par' γ L e n r x - 0| ≤ QPT1Def.tI F γ n}

theorem ecat_ge3 (P : DisorderLaw) (q : Par) : (Kb q + 1) * Real.log 2 ≤ QPT2Cat.Ecat (T3 P q) := by
  have := EHT_nonneg
  have := EencOf_ge q
  show _ ≤ EHT + EencOf q
  linarith

theorem kappa_nonneg (P : DisorderLaw) (q : Par) (γ : ℝ) : 0 ≤ ((F3 P q).P γ).κ := by
  show (0 : ℝ) ≤ κT
  exact κT_pos.le

/-! ## What remains -/

/-- **The inputs of `QAStatement P` still open after the QA round** (FIN3). Parameters `q : Par`,
family `F3 P q = FX ρ₀ (εX3 P q)`, `ρ₀ = P.densityBound`. One constant condition, then seven open
hypotheses, each per coupling of the range, in the exact type of the package lemma that consumes
it. -/
structure Remaining3 (P : DisorderLaw) (q : Par) : Prop where
  /-- **CONST2/CONST3** (`ciRate`, `QPConstExRate.rateHyp_X`): the interaction budget `S > 0`.
  Not vacuous: holds at `S = 1` (`constFields_q3`). Not implied by other fields: no other field
  reads `S` except through the family's cut. -/
  S_pos : 0 < q.S
  /-- **BX** (`QPBX.BXTheorem`, BX Theorem B / CP2-B §10, CP2-T §§1, 4–7): an expansion of each
  actual capped shell meeting `Spec` at `cBX q`. Feeds `restHyp_actual` (cert, budget, RowsOK,
  PivOK) and `countHyp_actual` (flow fields). Not vacuous: an existence statement about the actual
  run; `Spec.count`/`weight` are the content of CP2-B (no degenerate witness known, BX log §2).
  Not implied by others: the only field about Type II expansions. -/
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  /-- **RL `RLT2Hyp`** (QPRLT2; LC §7.4 for the formal run of a Type II class: root locality of
  values and gates). Kept from FIN2: BX's `restHyp_actual` takes it as an input independent of
  the expansion. Not vacuous: a locality equation of the formal run, not a `False`-premise.
  Not implied: `bx` speaks about the expansion's records, not the formal run's values. -/
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  /-- **SCENE2 `IsoHyp`** (`QPCI.Reg.IsoHyp`, CP2 §6.3 isolation; ISO is proving it in
  `QPCIIso*`, not used here). With `scene_FX_all` it gives FIN2's `scene`. Not vacuous: a
  universally quantified vanishing statement on pending records of the actual pass `passZ`;
  ISO reports it holds on paper (CP2 (19)). Not implied: the only field about CI's pass. -/
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  /-- **RL3 `PrinLocT1''`** (fields `ex`: LC §7.4 (i)–(iii), the `wRunPC`↔`fRun` metadata bridge,
  RL3 log §4; `val`: LC §7.4 (iv), Lemma RL values; QL proves (iv) only for the `opRunF` pass, not
  for the completed run read here). Not vacuous: statements about every row witness, which exist
  whenever a Type I row is nonempty. Not implied: `gate`, `meas`, `dr` say nothing about the local
  principal or its value. -/
  prin : ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ
  /-- **RL2 `GateLocT1.lam`** (`QPRLVGate`, the birth-gate locality; gives `RLT1Hyp''.tests` via
  `tests_of`). Not vacuous / not implied: an equation of gate values at the witness and at the
  local sample, which none of `prin`, `meas`, `dr` mentions. -/
  gate : ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ
  /-- **RL3 `meas''`** (measurability of the local window `{x ∈ Dr'' | |Fr''| ≤ t_I}`; CP2-B §9;
  RL3 log §3, depends on the GAUGE decision on `D = Diag.spectral`). Not vacuous: a
  measurability statement, true if the run is Borel in the sample. Not implied: no other field
  is a measurability statement. -/
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  /-- **DR2/RL3 `DRT1Hyp''`** (the Type I split on `Dr''` at `η₀ = 1/5`; analytic lemmas M1–M4 of
  `QP_DR2_log.md`). From row data via `QPRLK.drT1Hyp''_of_rows` (with cut `eDR`). Not vacuous:
  `split` is asked only at nonempty rows and gives a `DRRow` (a quantitative bound). Not implied:
  RL's fields fix the domain and the value, not its derivative. -/
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ K1

/-! ## From `Remaining3` to `Remaining` -/

section Build

variable {P : DisorderLaw} {q : Par} (h : Remaining3 P q)
include h

theorem pos : 0 < εX3 P q := εX3_pos P q h.S_pos

/-- **`T1Hyp''` on the range** (RL3's `t1Hyp''_of`). -/
theorem t1Hyp (γ : ℝ) (hγ : (F3 P q).InRange γ) : QPRLK.T1Hyp'' P (F3 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F3 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P q))).Cdim
    linarith
  exact QPRLK.t1Hyp''_of (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) ((consts_X _ (pos h) P le_rfl).sched_P γ) hCd
    (h.prin γ hγ) (h.gate γ hγ) (h.meas γ hγ) (h.dr γ hγ)

theorem rI_band (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    QPRLK.rI'' P (F3 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine QPRLK.rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI''_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (pos h)) hγ
  have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)

/-- QC4's `t2` with T1's filter parameters at `E_enc = EencOf q`. -/
def t2 : T2Side P (F3 P q) :=
  QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (pos h) (εX3_le_II P q)

/-- **`RestHyp` of BX's `actualBX`** (`QPBX.restHyp_actual`). -/
theorem restHyp (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    QPT2Code.RestHyp (T3 P q) (QPBX.actualBX (T3 P q) (F3 P q) γ (cBX q)) :=
  QPBX.restHyp_actual (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (h.t2_rl γ hγ) (h.bx γ hγ)
    (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
    (K2_legal P.densityBound).V_nonneg (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
    (kappa_nonneg P q γ)

/-- **`Remaining P` from `Remaining3 P q`.** -/
def toRemaining : Remaining P where
  εx := εX3 P q
  εx_pos := pos h
  par1 := q.par1
  rI := QPRLK.rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => QPRLK.rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rI_band h
  typeI_price := fun γ hγ => QPRLK.typeI_price'' (t1Hyp h γ hγ)
  t2 := t2 h
  typeII_cover := fun γ hγ =>
    QPT2Cover.typeII_cover (legal_X _ hγ)
      (QPT2Code.toCoverHyp (T3 P q) (legal_X _ hγ) (QPBX.actualBX (T3 P q) (F3 P q) γ (cBX q))
        (QPBX.countHyp_actual (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (h.bx γ hγ))
        (ecat_ge3 P q) (restHyp h γ hγ))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (pos h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun γ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (pos h) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound h.S_pos.le (pos h) (εX3_le_All P q) hγ (h.iso γ hγ))
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le QPCI.Reg.CremX_nonneg (pos h)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (pos h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (pos h)

end Build

/-- **`QAStatement P` from `Remaining3 P q`** (through `QXFinal.qaStatement_of_remaining`). -/
theorem qaStatement_of_remaining3 (P : DisorderLaw) {q : Par} (h : Remaining3 P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining P (toRemaining h)

/-! ## Non-vacuity of the constant part -/

/-- A parameter choice: `par1 = fpT`, `S = 1`, `M = 20` (BX log §5), flow constants `0`, `δ = 1`,
`C_Q = 1`. -/
def q3 : Par := ⟨fpT, 1, 20, 0, 0, 0, 1, 1⟩

/-- **The constant field of `Remaining3` holds at `q3`, and the cut is positive.** -/
theorem constFields_q3 (P : DisorderLaw) : 0 < q3.S ∧ 0 < εX3 P q3 :=
  ⟨zero_lt_one, εX3_pos P q3 zero_lt_one⟩

/-! ## QRPC: the family, `T3` and `cBX` at a constant record (`QR_PC_log.md`) -/

section QRPCg
open QRPC

/-- `T3` at a constant record. -/
abbrev T3g (C : ConstRec) (P : DisorderLaw) (q : Par) : QPT2Cat.T2Par :=
  T2ofg C P.densityBound q.par1 (EencOf q)

/-- `cBX` at a constant record (`C_E := C.CE`). -/
def cBXg (C : ConstRec) (q : Par) : QPBX.Consts := ⟨CT2 / 2, ρT2, C.CE, VT2, q.cO, q.cB, q.cW⟩

/-- The cut `εX3` at a constant record (band cut `eIIofg C`). -/
def εX3g (C : ConstRec) (P : DisorderLaw) (q : Par) : ℝ :=
  min (min (eIIofg C P.densityBound (EencOf q)) (QPConstExRate.εAll P.densityBound q.S QPCI.Reg.CremX))
    (min (eI3 P) (QPDRA.eDR q.δ q.CQ))

/-- **The family at a constant record**: `FX ρ₀ (εX3g C P q)`. -/
abbrev F3g (C : ConstRec) (P : DisorderLaw) (q : Par) : QPRun.RuleFam := FX P.densityBound (εX3g C P q)

example (P : DisorderLaw) (q : Par) : T3g ConstRec.old P q = T3 P q := rfl
example (q : Par) : cBXg ConstRec.old q = cBX q := rfl
example (P : DisorderLaw) (q : Par) : εX3g ConstRec.old P q = εX3 P q := rfl
example (P : DisorderLaw) (q : Par) : F3g ConstRec.old P q = F3 P q := rfl

variable {C : ConstRec}

theorem εX3g_pos (P : DisorderLaw) (q : Par) (hS : 0 < q.S) : 0 < εX3g C P q :=
  lt_min (lt_min (eIIofg_pos _ _ _) (QPConstExRate.εAll_pos _ hS QPCI.Reg.CremX_nonneg))
    (lt_min (Real.exp_pos _) (QPDRA.eDR_pos _ _ q.CQ.2))

theorem εX3g_le_II (P : DisorderLaw) (q : Par) : εX3g C P q ≤ eIIofg C P.densityBound (EencOf q) :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem εX3g_le_All (P : DisorderLaw) (q : Par) :
    εX3g C P q ≤ QPConstExRate.εAll P.densityBound q.S QPCI.Reg.CremX :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem εX3g_le_CI (P : DisorderLaw) (q : Par) : εX3g C P q ≤ QPConstExCI.εCI q.S QPCI.Reg.CremX :=
  (εX3g_le_All P q).trans (min_le_left _ _)

theorem εX3g_le_rate (P : DisorderLaw) (q : Par) :
    εX3g C P q ≤ QPConstExRate.eRate P.densityBound q.S :=
  (εX3g_le_All P q).trans (min_le_right _ _)

theorem εX3g_le_I (P : DisorderLaw) (q : Par) : εX3g C P q ≤ eI3 P :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem εX3g_le_DR (P : DisorderLaw) (q : Par) : εX3g C P q ≤ QPDRA.eDR q.δ q.CQ :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem ecat_ge3g (P : DisorderLaw) (q : Par) :
    (Kb q + 1) * Real.log 2 ≤ QPT2Cat.Ecat (T3g C P q) := ecat_ge3 P q

theorem kappa_nonnegg (P : DisorderLaw) (q : Par) (γ : ℝ) : 0 ≤ ((F3g C P q).P γ).κ := by
  show (0 : ℝ) ≤ κT
  exact κT_pos.le

end QRPCg

end QXFinal3
