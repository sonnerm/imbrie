import imbrie.QPLRFin
import imbrie.QPMRStar
import imbrie.QPCIIsoFinal
import imbrie.QUJetLab
import imbrie.QUAudDR
import imbrie.QPDRP10
import imbrie.QPBXTermsCAsm
import imbrie.QPBXFlowOps
import imbrie.QPBXFlowBits
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QXFinal3

/-! # QUFin · the final assembly: `QAStatement P` from what is still open, at one parameter record

Round of 2026-12-07 19:00 (against upstream, tip `91a833a` with TERMS-C), item 4, prefix `QUFin`.
Log: `QU_FIN_log.md`.

One family and one cut: `F3 P qStar = FX ρ₀ (εX3 P qStar)` with the explicit record
`QUConst.qStar = ⟨fpT, S = 1, M = 20, c_O = 20000, c_B = 50000, c_W = 70000, δ = 1, C_Q = 254873⟩`
(re-pinned 2026-12-08 from `(2000, 10⁵, 1.5·10⁵)`; `QP_REPIN_log.md`).

**`RemainingNow P`** has only the hypotheses that are open today:
* root locality: `t1loc` (`QPLR.T1Loc`), `t2loc` (`QPLR.T2Loc`, at the QuC sample);
* the later clocks of `dr`, pair form: `ext` (`QPDRL.ExtLateStmt`), `late_free`
  (`QUAudDR.LateFreeExStmt`, one pivot; implied by the frozen `QPDRL.LateFreeStmt`), `late_core`
  (`LateCoreBoxStmt` at the explicit run constants `Cs`; equivalent at `F3 P qStar` to the frozen
  `QPDRL.LateCoreStmt`, and implied by it at ANY admissible run constants: `lateCoreBox_Cs_of`);
* Type II over the connector-exposing terms (TERMS-C, `QPBXTC.bx_F3_C`): `fiber` (STRUCT-C,
  KEPT-C, WEIGHT-C, FIBERSYM-C), `ops_run`, `bits_run`, `lab_run` (FLOW's run parts at the budgets
  `2000`, `50000`, `35000`; before the re-pin `2000`, `10⁵`, `75000`), `rows_all` (ROWS-ALL-C), `dr_sel` (DR-SEL-C).

**Discharged in the proof** (theorems, not fields): `S_pos`; `iso` (`QPCI.Iso.isoHyp_FX`); `meas`
(`QPMRStar.meas_qStar`); the first clock of `dr` (`QUJetLab.dr_F3_of_late`); the run constants
(`runConst_s`, the witness of `QPDRP10.runConst_F3`) and `DRConsts` (`QPDRA2.drConsts_F3`); the card
bound in the box branch (`QPDRP9.card_F3`, `cQneed = 1784109/7 ≤ 254873`); OPS-C and BITS-C
(`QPBXFlowOps.opsC`, `QPBXFlowBits.bitsC`); the flow constants (`QUConst.condQ_qStar`); inside
`bx_F3_C`: MONO/SUM, REC-CC, WORD-CC, CODE, PIV, BUDGET.

**`qaStatement_of_remainingNow`**: through `QPLR.qaStatement_of_remaining3L`.
**`qaStatement_of_rlFields`**: the same with `t1loc`, `t2loc` replaced by their consumers `prin`,
`gate`, `t2_rl` (weaker hypotheses), through `QXFinal3.qaStatement_of_remaining3`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel QXFinal3

namespace QUFin
open QPRLK QPDRA2

/-! ## 1. The run constants of `dr` at `qStar` (the witness of `QPDRP10.runConst_F3`) -/

/-- `β_B = 2 (δ + κ_B)` at `qStar`. -/
def βBs (P : DisorderLaw) : ℝ := 2 * (QUConst.qStar.δ + (F3 P QUConst.qStar).bp.κB)

/-- `b̃ = min (1/6) (ε^{β_B/2})` at `qStar` and the coupling `γ`. -/
def bs (P : DisorderLaw) (γ : ℝ) : ℝ :=
  min (1 / 6) (((F3 P QUConst.qStar).P γ).ε ^ (βBs P / 2))

theorem bs_pos {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) : 0 < bs P γ :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos (QXFinal.eps_X hγ).1 _)

theorem bs_le (P : DisorderLaw) (γ : ℝ) : bs P γ ≤ 1 / 6 := min_le_left _ _

/-- **The run constants of `dr` at `qStar`**: QPDRP10's two-site model `Cb` with `b̃ = bs P γ`
(and `C_box = 2`). Only `bt` and `Cbox` are read by the late core rows. -/
def Cs {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) : I1BRun.Consts :=
  QPDRP10.Cb (bs P γ) (bs_pos hγ) (bs_le P γ)

theorem Cs_bt {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    (Cs hγ).bt = bs P γ := rfl

theorem Cs_Cbox {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    (Cs hγ).Cbox = 2 := rfl

theorem βBs_half (P : DisorderLaw) : βBs P / 2 = 1 + (F3 P QUConst.qStar).bp.κB := by
  unfold βBs
  show 2 * ((1 : ℝ) + _) / 2 = _
  ring

/-- **`RunConstStmt` at `qStar`** at the explicit constants (`d_* = 2`, so `τ = 1`). -/
theorem runConst_s {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    QPDRL.RunConstStmt P QUConst.qStar γ (Cs hγ) (βBs P) 2 := by
  refine ⟨bs_pos hγ, bs_le P γ, min_le_right _ _, by norm_num, ?_, (QUConst.condQ_qStar P).δ_pos⟩
  show βBs P * min 1 (2 / 2) / 2 - (F3 P QUConst.qStar).bp.κB = QUConst.qStar.δ
  unfold βBs
  norm_num

/-- On the range, `ε ≤ eDR 1 254873 ≤ 1/6`. -/
theorem eps_le_sixth {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ((F3 P QUConst.qStar).P γ).ε ≤ 1 / 6 := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P QUConst.qStar (QUConst.condQ_qStar P).S_pos)) hγ
  have hcut : QPConstEx.epsOf γ ≤ QPDRA.eDR QUConst.qStar.δ QUConst.qStar.CQ :=
    h1.le.trans ((min_le_right _ _).trans (εX3_le_DR P QUConst.qStar))
  have h2 : QPDRA.eDR QUConst.qStar.δ QUConst.qStar.CQ ≤ 1 / 6 := by
    unfold QPDRA.eDR
    refine (min_le_right _ _).trans ?_
    show (15 * (((254873 : ℝ≥0)) : ℝ) + 1)⁻¹ ^ (1 / (1 : ℝ)) ≤ 1 / 6
    rw [div_one, Real.rpow_one]
    push_cast
    norm_num
  exact hcut.trans h2

/-- On the range, `b̃ = bs P γ = ε^{1 + κ_B}`: the late core rate is `3 ε^{(1+κ_B) m}`. -/
theorem bs_eq {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    bs P γ = ((F3 P QUConst.qStar).P γ).ε ^ (1 + (F3 P QUConst.qStar).bp.κB) := by
  have hε := QXFinal.eps_X hγ
  have hκ := QPDRAe.κB_F3_nonneg P QUConst.qStar
  unfold bs
  rw [βBs_half]
  refine min_eq_right ?_
  calc ((F3 P QUConst.qStar).P γ).ε ^ (1 + (F3 P QUConst.qStar).bp.κB)
      ≤ ((F3 P QUConst.qStar).P γ).ε ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith)
    _ = ((F3 P QUConst.qStar).P γ).ε := Real.rpow_one _
    _ ≤ 1 / 6 := eps_le_sixth hγ

/-! ## 2. The late core rows, with the card conjunct also in box form -/

section Stmts
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **`QPDRL.LateCoreStmt` with the card conjunct relaxed**: `1 ≤ m ∧ |S| ≤ C_Q m`, OR `S` lies in
the coordinates of a birth box `boxS … (k + 1) S_B` with tag `m = a_{k+1}` and guard bound
`|S_B| ≤ G a_{k+1}` (DR work order P8's choice; the card bound then follows from `QPDRP9.card_F3`,
`lateCore_of_box`). The M4 data and the pairwise bound of `Fe − Λ` at the rate
`3 b̃^{τ m}` are verbatim. -/
def LateCoreBoxStmt (C : I1BRun.Consts) (dstar CQ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → QPT1Price.jOf F.par e ≠ 0 →
    (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
        ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
          (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
          M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
      PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) M.S (fun _ => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))
        (Dr'' F par' γ L e n r)
        (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QPDR.eigΛ M.K M.ia M.ib x)

end Stmts

/-- **The card bound discharged**: at `F3` with `cQneed ≤ C_Q` the relaxed statement gives the frozen
one (`QPDRP9.card_F3` in the box branch; `m = a_{k+1} ≥ 1`). -/
theorem lateCore_of_box {P : DisorderLaw} {q : Par} {γ : ℝ} {C : I1BRun.Consts} {dstar : ℝ}
    (hCQ : QPDRP9.cQneed (F3 P q) ≤ (q.CQ : ℝ))
    (h : LateCoreBoxStmt (F3 P q) q.par1 γ C dstar q.CQ) :
    QPDRL.LateCoreStmt (F3 P q) q.par1 γ C dstar q.CQ := by
  intro L e n r hr h0 hno
  obtain ⟨M, hc, hp⟩ := h L e n r hr h0 hno
  rcases hc with ⟨hm, hcard⟩ | ⟨ω, k, SB, hm, hSB, hsub⟩
  · exact ⟨M, hm, hcard, hp⟩
  · refine ⟨M, ?_, ?_, hp⟩
    · rw [hm]; exact Nat.succ_le_of_lt ((F3 P q).par.a_pos (k + 1))
    · have h1 := QPDRP9.card_F3 P q γ e ω L k SB hSB hCQ
      have h2 : (M.S.card : ℝ) ≤ ((QPDRP9.boxCoords e
          (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (k + 1) SB)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [hm]
      exact h2.trans h1

/-- `PairLip` is monotone in the rates. -/
theorem pairLip_mono {κ : Type*} {A : κ → Set ℝ} {S : Finset κ} {β β' : κ → ℝ}
    {D : Set (κ → ℝ)} {g : (κ → ℝ) → ℝ} (h : PairLip A S β D g) (hβ : ∀ c ∈ S, β c ≤ β' c) :
    PairLip A S β' D g := by
  intro x hx y hy hr
  refine (h x hx y hy hr).trans ?_
  unfold rho
  exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hβ c hc) (abs_nonneg _)

/-- **The rate at any admissible run constants is at most the rate at `Cs`** (on the range):
`b̃^{τ m} ≤ (ε^{β_B/2})^{τ m} = ε^{(δ + κ_B) m} = bs^m`, using `ε^{1+κ_B} ≤ 1/6`. -/
theorem rate_le_s {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hK : QPDRL.RunConstStmt P QUConst.qStar γ C βB dstar)
    (m : ℕ) :
    3 * C.bt ^ (min 1 (dstar / C.Cbox) * m) ≤ 3 * (Cs hγ).bt ^ (min 1 (2 / (Cs hγ).Cbox) * m) := by
  obtain ⟨h0, -, hbε, hd, hδ, -⟩ := hK
  have hε := QXFinal.eps_X hγ
  have hτ0 : 0 ≤ min 1 (dstar / C.Cbox) := le_min zero_le_one (div_nonneg hd C.hCbox.le)
  have hexp : βB / 2 * min 1 (dstar / C.Cbox) = βBs P / 2 := by
    rw [βBs_half]
    have : QUConst.qStar.δ = 1 := rfl
    rw [this] at hδ
    linarith
  have h1 : C.bt ^ min 1 (dstar / C.Cbox) ≤ ((F3 P QUConst.qStar).P γ).ε ^ (βBs P / 2) := by
    calc C.bt ^ min 1 (dstar / C.Cbox)
        ≤ (((F3 P QUConst.qStar).P γ).ε ^ (βB / 2)) ^ min 1 (dstar / C.Cbox) :=
          Real.rpow_le_rpow h0.le hbε hτ0
      _ = ((F3 P QUConst.qStar).P γ).ε ^ (βB / 2 * min 1 (dstar / C.Cbox)) :=
          (Real.rpow_mul hε.1.le _ _).symm
      _ = ((F3 P QUConst.qStar).P γ).ε ^ (βBs P / 2) := by rw [hexp]
  have h3 : C.bt ^ min 1 (dstar / C.Cbox) ≤ bs P γ := by
    have h2 : ((F3 P QUConst.qStar).P γ).ε ^ (βBs P / 2) ≤ 1 / 6 := by
      have := bs_eq hγ
      unfold bs at this
      rw [βBs_half] at this ⊢
      rw [← this]
      exact min_le_left _ _
    exact le_min (h1.trans h2) h1
  have h4 : C.bt ^ (min 1 (dstar / C.Cbox) * m) ≤ bs P γ ^ (m : ℝ) := by
    rw [Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) h3 (Nat.cast_nonneg _)
  rw [Cs_bt, Cs_Cbox, show min (1 : ℝ) (2 / 2) * (m : ℝ) = m by norm_num]
  linarith

/-- **The explicit run constants lose nothing on the range**: the late core rows at ANY run constants
`(C, β_B, d_*)` admissible for `qStar` (`RunConstStmt`) give them at `Cs`, `d_* = 2`. -/
theorem lateCoreBox_Cs_of {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hK : QPDRL.RunConstStmt P QUConst.qStar γ C βB dstar)
    (h : LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C dstar QUConst.qStar.CQ) :
    LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Cs hγ) 2 QUConst.qStar.CQ := by
  intro L e n r hr h0 hno
  obtain ⟨M, hc, hp⟩ := h L e n r hr h0 hno
  exact ⟨M, hc, pairLip_mono hp fun _ _ => rate_le_s hγ hK M.m⟩

/-! ## 3. The fields `dr`, `bx`, `meas`, `iso` of `Remaining3L` at `qStar` -/

/-- **The field `dr`** (`DRT1Hyp''`) at `γ` from the three open late statements: first clock
proved (`QUJetLab.dr_F3_of_late`), late rows by `QUAudDR.late_rows_ex`, `DRConsts` from the explicit
run constants (`QPDRA2.drConsts_F3`, the cut `eDR` is in `εX3`), card by `lateCore_of_box`. -/
theorem dr_now {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (hext : QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hfree : QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hcore : LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Cs hγ) 2 QUConst.qStar.CQ) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  obtain ⟨h0, h6, hε, hd, hδ, hδ0⟩ := runConst_s hγ
  have hC := QPDRA2.drConsts_F3 (QUConst.condQ_qStar P).S_pos hγ (Cs hγ) h0 h6 hε hd hδ hδ0
  exact QUJetLab.dr_F3_of_late hγ
    (QUAudDR.late_rows_ex hC hext hfree (lateCore_of_box (QUConst.condQ_qStar P).CQ_ge hcore))

/-- **The field `bx`** over the connector-exposing terms (`QPBXTC.bx_F3_C`): OPS-C, BITS-C and the
flow constants are theorems; MONO/SUM, REC-CC, WORD-CC, CODE, PIV, BUDGET are proved inside. -/
theorem bx_now {P : DisorderLaw}
    (hW : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
      QPBXTC.StructStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K ∧
      QPBXTC.KeptStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) ∧
      QPBXTC.WeightStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K Cw ρw ∧
      QPBXTC.FiberSymStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ))
    (hOR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.OpsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 2000)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.BitsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 50000)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.LabRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 35000)
    (hA : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.RowsAllStmtC (F3 P QUConst.qStar) γ (2 / 3))
    (hD : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.DRSelStmtC (F3 P QUConst.qStar) γ (2 / 3) (T3 P QUConst.qStar) (cBX QUConst.qStar)) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar) :=
  QPBXTC.bx_F3_C hW QPBXFlowOps.opsC QPBXFlowBits.bitsC
    (fun γ hγ => ⟨hOR γ hγ, hBR γ hγ, hLR γ hγ⟩) (fun γ hγ => ⟨hA γ hγ, hD γ hγ⟩)
    (QUConst.condQ_qStar P).flow_eq

/-- **The field `iso`.** -/
theorem iso_now (P : DisorderLaw) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ → QPCI.Reg.IsoHyp (F3 P QUConst.qStar) γ :=
  fun _ hγ => QPCI.Iso.isoHyp_FX P.densityBound hγ

/-! ## 4. What is still open, and the theorem -/

/-- **The hypotheses of `QAStatement P` still open on 2026-12-07** (upstream tip `91a833a`), at
`qStar` and `F3 P qStar`. -/
structure RemainingNow (P : DisorderLaw) : Prop where
  /-- root locality, Type I (LOCRUN; gives `prin`, `gate`) -/
  t1loc : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPLR.T1Loc (F3 P QUConst.qStar) QUConst.qStar.par1 γ
  /-- root locality, Type II (LOCRUN at the QuC sample; gives `t2_rl`) -/
  t2loc : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPLR.T2Loc (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ
  /-- `dr`, later clocks: M3 (`Fr'' = Fe` on `Dr''`) -/
  ext : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
  /-- `dr`, later clocks: free rows, one changed free pivot -/
  late_free : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
  /-- `dr`, later clocks: core rows at the explicit run constants (rate `3 ε^{(1+κ_B) m}`) -/
  late_core : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
    LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Cs hγ) 2 QUConst.qStar.CQ
  /-- `bx`: FIBER's four pieces over `CLEx` with their constant rows (C1–C4) -/
  fiber : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
    Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
    QPBXTC.StructStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K ∧
    QPBXTC.KeptStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) ∧
    QPBXTC.WeightStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K Cw ρw ∧
    QPBXTC.FiberSymStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ)
  /-- `bx`: OPS-RUN (C10) -/
  ops_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTC.OpsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 2000
  /-- `bx`: BITS-RUN (C11) -/
  bits_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTC.BitsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 50000
  /-- `bx`: LAB-RUN (C9) -/
  lab_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTC.LabRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 35000
  /-- `bx`: ROWS-ALL (C7) -/
  rows_all : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTC.RowsAllStmtC (F3 P QUConst.qStar) γ (2 / 3)
  /-- `bx`: DR-SEL (C8) -/
  dr_sel : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBXTC.DRSelStmtC (F3 P QUConst.qStar) γ (2 / 3) (T3 P QUConst.qStar) (cBX QUConst.qStar)

/-- `RemainingNow P` gives LOCRUN's `Remaining3L P qStar`. -/
theorem toRemaining3L {P : DisorderLaw} (h : RemainingNow P) : QPLR.Remaining3L P QUConst.qStar where
  S_pos := (QUConst.condQ_qStar P).S_pos
  bx := bx_now h.fiber h.ops_run h.bits_run h.lab_run h.rows_all h.dr_sel
  t2loc := h.t2loc
  iso := iso_now P
  t1loc := h.t1loc
  meas := QPMRStar.meas_qStar P
  dr := fun γ hγ => dr_now hγ (h.ext γ hγ) (h.late_free γ hγ) (h.late_core γ hγ)

/-- **`QAStatement P` from `RemainingNow P`.** -/
theorem qaStatement_of_remainingNow (P : DisorderLaw) (h : RemainingNow P) :
    ImbrieModel.QAStatement P :=
  QPLR.qaStatement_of_remaining3L P (toRemaining3L h)

/-! ## 5. The same theorem from the consumers of root locality (weaker hypotheses) -/

/-- **`QAStatement P` with `prin`, `gate`, `t2_rl` in place of `T1Loc`, `T2Loc`** (weaker
hypotheses). Not affected by a refutation of `T1Loc`/`T2Loc` as stated. -/
theorem qaStatement_of_rlFields (P : DisorderLaw)
    (prin : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (t2_rl : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLT2.RLT2Hyp (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ)
    (ext : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (late_free : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (late_core : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Cs hγ) 2 QUConst.qStar.CQ)
    (fiber : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
      QPBXTC.StructStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K ∧
      QPBXTC.KeptStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) ∧
      QPBXTC.WeightStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) K Cw ρw ∧
      QPBXTC.FiberSymStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ))
    (ops_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.OpsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 2000)
    (bits_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.BitsRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 50000)
    (lab_run : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.LabRunStmtC (QPBXTC.YRuleF3C P QUConst.qStar γ) 35000)
    (rows_all : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.RowsAllStmtC (F3 P QUConst.qStar) γ (2 / 3))
    (dr_sel : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPBXTC.DRSelStmtC (F3 P QUConst.qStar) γ (2 / 3) (T3 P QUConst.qStar) (cBX QUConst.qStar)) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P
    ⟨(QUConst.condQ_qStar P).S_pos, bx_now fiber ops_run bits_run lab_run rows_all dr_sel, t2_rl,
      iso_now P, prin, gate, QPMRStar.meas_qStar P,
      fun γ hγ => dr_now hγ (ext γ hγ) (late_free γ hγ) (late_core γ hγ)⟩

end QUFin

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUFin
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

def βBsg (P : DisorderLaw) : ℝ := 2 * (QUConst.qStar.δ + (F3g Crec P QUConst.qStar).bp.κB)

def bsg (P : DisorderLaw) (γ : ℝ) : ℝ :=
  min (1 / 6) (((F3g Crec P QUConst.qStar).P γ).ε ^ (βBsg Crec P / 2))

end QUFin
namespace QUFin
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

set_option linter.unusedSectionVars false in
theorem bs_posg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) : 0 < (bsg Crec) P γ :=
  lt_min (by norm_num) (Real.rpow_pos_of_pos (QXFinal.eps_X hγ).1 _)

set_option linter.unusedSectionVars false in
theorem bs_leg (P : DisorderLaw) (γ : ℝ) : (bsg Crec) P γ ≤ 1 / 6 := min_le_left _ _

end QUFin
namespace QUFin
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

def Csg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) : I1BRun.Consts :=
  QPDRP10.Cb (bsg Crec P γ) (bs_posg hγ) (bs_leg (Crec := Crec) P γ)

end QUFin
namespace QUFin
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

set_option linter.unusedSectionVars false in
theorem βBs_halfg (P : DisorderLaw) : (βBsg Crec) P / 2 = 1 + (F3g Crec P QUConst.qStar).bp.κB := by
  unfold βBsg
  show 2 * ((1 : ℝ) + _) / 2 = _
  ring

theorem runConst_sg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    (QPDRL.RunConstStmtg Crec) P QUConst.qStar γ (Csg Crec hγ) (βBsg Crec P) 2 := by
  refine ⟨bs_posg hγ, (bs_leg (Crec := Crec)) P γ, min_le_right _ _, by norm_num, ?_, (QUConst.condQ_qStarg (Crec := Crec) P).δ_pos⟩
  show (βBsg Crec) P * min 1 (2 / 2) / 2 - (F3g Crec P QUConst.qStar).bp.κB = QUConst.qStar.δ
  unfold βBsg
  norm_num

theorem eps_le_sixthg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    ((F3g Crec P QUConst.qStar).P γ).ε ≤ 1 / 6 := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3g Crec P QUConst.qStar) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3g_pos (C := Crec) P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos)) hγ
  have hcut : QPConstEx.epsOf γ ≤ QPDRA.eDR QUConst.qStar.δ QUConst.qStar.CQ :=
    h1.le.trans ((min_le_right _ _).trans (εX3g_le_DR (C := Crec) P QUConst.qStar))
  have h2 : QPDRA.eDR QUConst.qStar.δ QUConst.qStar.CQ ≤ 1 / 6 := by
    unfold QPDRA.eDR
    refine (min_le_right _ _).trans ?_
    show (15 * (((254873 : ℝ≥0)) : ℝ) + 1)⁻¹ ^ (1 / (1 : ℝ)) ≤ 1 / 6
    rw [div_one, Real.rpow_one]
    push_cast
    norm_num
  exact hcut.trans h2

theorem bs_eqg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    (bsg Crec) P γ = ((F3g Crec P QUConst.qStar).P γ).ε ^ (1 + (F3g Crec P QUConst.qStar).bp.κB) := by
  have hε := QXFinal.eps_X hγ
  have hκ := (QPDRAe.κB_F3_nonnegg (Crec := Crec)) P QUConst.qStar
  unfold bsg
  rw [(βBs_halfg (Crec := Crec))]
  refine min_eq_right ?_
  calc ((F3g Crec P QUConst.qStar).P γ).ε ^ (1 + (F3g Crec P QUConst.qStar).bp.κB)
      ≤ ((F3g Crec P QUConst.qStar).P γ).ε ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith)
    _ = ((F3g Crec P QUConst.qStar).P γ).ε := Real.rpow_one _
    _ ≤ 1 / 6 := eps_le_sixthg hγ

theorem lateCore_of_boxg {P : DisorderLaw} {q : Par} {γ : ℝ} {C : I1BRun.Consts} {dstar : ℝ}
    (hCQ : QPDRP9.cQneed (F3g Crec P q) ≤ (q.CQ : ℝ))
    (h : LateCoreBoxStmt (F3g Crec P q) q.par1 γ C dstar q.CQ) :
    QPDRL.LateCoreStmt (F3g Crec P q) q.par1 γ C dstar q.CQ := by
  intro L e n r hr h0 hno
  obtain ⟨M, hc, hp⟩ := h L e n r hr h0 hno
  rcases hc with ⟨hm, hcard⟩ | ⟨ω, k, SB, hm, hSB, hsub⟩
  · exact ⟨M, hm, hcard, hp⟩
  · refine ⟨M, ?_, ?_, hp⟩
    · rw [hm]; exact Nat.succ_le_of_lt ((F3g Crec P q).par.a_pos (k + 1))
    · have h1 := QPDRP9.card_F3g P q γ e ω L k SB hSB hCQ
      have h2 : (M.S.card : ℝ) ≤ ((QPDRP9.boxCoords e
          (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k + 1) SB)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [hm]
      exact h2.trans h1

theorem dr_nowg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hext : QPDRL.ExtLateStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (hfree : QUAudDR.LateFreeExStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (hcore : LateCoreBoxStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Csg Crec hγ) 2 QUConst.qStar.CQ) :
    QPRLK.DRT1Hyp'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  obtain ⟨h0, h6, hε, hd, hδ, hδ0⟩ := runConst_sg hγ
  have hC := QPDRA2.drConsts_F3g (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ (Csg Crec hγ) h0 h6 hε hd hδ hδ0
  exact QUJetLab.dr_F3_of_lateg hγ
    (QUAudDR.late_rows_ex hC hext hfree (lateCore_of_boxg (QUConst.condQ_qStarg (Crec := Crec) P).CQ_ge hcore))

end QUFin
