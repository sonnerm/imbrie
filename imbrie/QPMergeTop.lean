import imbrie.QPMergeBX
import imbrie.QPMergeSel
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPConstExT2
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB

/-! # QPMergeTop · the merged assembly A0: ONE theorem for `ImbrieModel.QAStatement P`

Round 1 of `QA_ROADMAP.md`, item A0 (also §M6). Log: `QP_MERGE_log.md`. New file; no existing file edited.

Type II by route (C) only (`BXTheoremG` on `domRGap`, event `typeIIG`), over the rule-2 code `toTermF2`
(`QPMergeBX.bxG2_open`); SEL-CERT on `D_c^{gap}` with the paper's classes (`QPMergeSel.selCertG_cls`);
Type I from Dan's four fields.

* §1 Dan's fields at a general `q` (`DanFieldsAt P q`, with `LocReadAt`: `QUFinP.LocRead` at `q`), and the
  Type I side at a general `q`: `t1ResBA_at`, `t1Cons_at`, `rows_of_late_at` (copies of `QULr.t1ResBA_of_opIn`
  and `QCCert.rows_of_late` with `qStar` replaced by `q`; the field measurability needs `ParBorel q.par1`).
  `danFieldsAt_qStar`: `QPGateC.DanFieldsQ P` IS `DanFieldsAt P qStar` (field by field).
* §2 **`qaStatement_merge_q`**: the assembly for ANY parameter record `q` with `0 < q.S`, `ParBorel q.par1`,
  the count-constant conditions (nonnegativity, the ASM row, three thresholds), Dan's fields at `q`, the
  three open run statements and SEL-CERT on `D_c^{gap}` at `q`.
* §3 at `qStar`: **`qaStatement_merge`** (THE headline: Dan's fields `DanFieldsQ` verbatim, run statements,
  `SelInputsCls`, thresholds against `qStar`'s fields), `DanFieldsQC` and `qaStatement_mergeQC` (the `D*` /
  QC form of Dan's later clocks, `QUFinQ.RemainingNowQC`), and the constants:
  `qaStatement_merge_new_of` (the thresholds at `(c_O, c_B, c_W) = (20000, 50000, 70000)` given as a
  hypothesis on `qStar`'s fields), `qaStatement_merge_new` (the same with that hypothesis discharged by
  `QUConst.CondQ.flow_eq` of the re-pinned `qStar`), `qaStatement_merge_cand` (any `q` carrying the three
  values; uses NO `flow_eq`, only the values). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QPMerge
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-! ## 1. Dan's fields and the Type I side at a general `q` -/

section TypeI

/-- `QUFinP.LocRead` at a general parameter record `q` (the points read by the operator clauses). -/
def LocReadAt (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (N : ℕ) : Prop :=
  (∃ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      RowWit (F3 P q) q.par1 γ L e r ω H μ j ∧ 0 < L ∧
        x = QPT2Moment.sample (coords e) ω ∧ N = j + 1) ∨
    (∃ (n : ℕ) (B : Finset ℤ),
      (rowBase'' (F3 P q) q.par1 γ L e n (r, B)).Nonempty ∧
        jOf (F3 P q).par e ≠ 0 ∧
        x ∈ Dr'' (F3 P q) q.par1 γ L e n (r, B) ∧ N = jOf (F3 P q).par e)

/-- **Dan's four fields at a general `q`** (`QPGateC.DanFieldsQ` with `qStar` replaced by `q`). -/
structure DanFieldsAt (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  opIn : ∀ γ, (F3 P q).InRange γ → ∀ L e r x N, LocReadAt P q γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P q) q.par1 γ L e r ((F3 P q).D L) x t
  opInF : ∀ γ, (F3 P q).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P q) q.par1 γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P q).InRange γ → QULt.ClsStepB (T3 P q) (F3 P q) γ 0 4000
  rows_late : ∀ γ, (F3 P q).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
    jOf (F3 P q).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r)
      (tI (F3 P q) γ n) (slopeI (F3 P q) K1 γ n))

/-- **`DanFieldsQ` (types unchanged) is `DanFieldsAt` at `qStar`.** -/
theorem danFieldsAt_qStar {P : DisorderLaw} (h : QPGateC.DanFieldsQ P) :
    DanFieldsAt P QUConst.qStar :=
  ⟨h.opIn, h.opInF, h.t2s, h.rows_late⟩

variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- `QULr.t1ResBA_of_opIn` at a general `q` (same proof). -/
theorem t1ResBA_at (hγ : (F3 P q).InRange γ)
    (ho : ∀ L e r x N, LocReadAt P q γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P q) q.par1 γ L e r ((F3 P q).D L) x t)
    (hF : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3 P q) q.par1 γ L e r ((F3 P q).D L)
        (QPT2Moment.sample (coords e) ω) t) :
    QULr.T1ResBA P q γ 4000 0 := by
  have hL := QUDRFin.legal_F3 P q hγ
  have hCA := QUSur.hCA_F3 P q γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk _ _ _ _ _ => ?_⟩
  · have hR : LocReadAt P q γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact QUSup.locSupp_F3_of_opIn P q hγ hW
      (fun t ht => ho L e r _ _ hR t (by have := QUSur.jOf_wit hL hW; omega)) (hF L e r ω H μ j hW hL0)
  · have hR : LocReadAt P q γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r _ _ hR t (by omega)) _⟩

/-- `prin ∧ gate` at a general `q` from the two operator clauses (`QUFinQ.t1Cons_of_opIn` at `q`). -/
theorem t1Cons_at (h : DanFieldsAt P q) :
    ∀ γ, (F3 P q).InRange γ → PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  QULr.t1Cons_of_resBA P q (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => t1ResBA_at hγ (h.opIn γ hγ) (h.opInF γ hγ)

/-- `QCCert.rows_of_late` at a general `q` (the first clock is a theorem; field measurability from
`ParBorel q.par1`). -/
theorem rows_of_late_at (hPar : QPMR.ParBorel q.par1) (hγ : (F3 P q).InRange γ)
    (prin : PrinLocT1'' (F3 P q) q.par1 γ) (gate : QPRLVGate.GateLocT1 (F3 P q) q.par1 γ)
    (rows_late : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n))) :
    ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
        (slopeI (F3 P q) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3 P q).par e = 0
  · exact QCCert.rowCert_first K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonneg P _)
      (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate) (QUJetLab.firstStmt_F3 hγ)
      (QPMRFinal.meas_field P q hPar γ hγ L e n r) hr h0
  · exact rows_late L e n r hr h0

/-- **`Remaining3CertG P q` from Dan's fields at `q` and our `bx`.** -/
theorem remaining3CertG_at (hS : 0 < q.S) (hPar : QPMR.ParBorel q.par1) (hD : DanFieldsAt P q)
    (bx : ∀ γ, (F3 P q).InRange γ → QPGateC.BXTheoremG (T3 P q) (F3 P q) γ (cBX q)) :
    QPGateC.Remaining3CertG P q :=
  ⟨hS, bx, QULt.t2_rl_F3L P q (by norm_num) (by norm_num) (by norm_num) hD.t2s,
    fun γ hγ => rows_of_late_at hPar hγ (t1Cons_at hD γ hγ).1 (t1Cons_at hD γ hγ).2 (hD.rows_late γ hγ)⟩

end TypeI

/-! ## 2. The assembly at a general `q` -/

section General
open QPBXTCLink QPBXEncGRun QPBXEncGNowB

/-- **THE MERGED ASSEMBLY, parametric in the parameter record `q`.**

`ImbrieModel.QAStatement P` from:

* conditions on `q`: `0 < q.S`; `ParBorel q.par1`; `0 ≤ c_O, c_B, c_W`; the ASM row
  `(20 c_O + 2 c_B + 3 c_W + 1) log 2 ≤ C_T2/2`; the thresholds `755 + 8 Kc ≤ c_O`, `2 Kf + 151 ≤ c_B`,
  `2 Kw ≤ c_W`;
* Type II, open (route (C), rule-2 code):
  - CONJ-SUM-2 `ConjSum2Stmt (YRuleF3CO γ) Kc`,
  - BITS-RUN-G `BitsRunGStmt (YRuleF3CO γ) Kf`,
  - LAB-RUN-F2 for every keep selection `LabRunAllF2 (F3 P q) γ (cutYO …) Kw`,
  - SEL-CERT on `D_c^{gap}` `SelCertGStmt … (T3 P q) kT`;
* Type I, Dan's four fields at `q` (`DanFieldsAt P q`: `opIn`, `opInF`, `t2s`, `rows_late`). -/
theorem qaStatement_merge_q (P : DisorderLaw) (q : QXFinal3.Par) {Kc Kf Kw : ℝ}
    (hS : 0 < q.S) (hPar : QPMR.ParBorel q.par1)
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2)
    (hKc : 755 + 8 * Kc ≤ q.cO) (hKf : 2 * Kf + 151 ≤ q.cB) (hKw : 2 * Kw ≤ q.cW)
    (hCS : ∀ γ, (F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (F3 P q).InRange γ → BitsRunGStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (F3 P q).InRange γ → LabRunAllF2 (F3 P q) γ (cutYO (F3 P q) γ (2 / 3)) Kw)
    (hSG : ∀ γ, (F3 P q).InRange γ →
      QPGateC.SelCertGStmt (F3 P q) γ (cutYO (F3 P q) γ (2 / 3)) (T3 P q) QPBXY.kT)
    (hD : DanFieldsAt P q) : ImbrieModel.QAStatement P :=
  QPGateC.qaStatement_of_remaining3CertG P
    (remaining3CertG_at hS hPar hD (bxG2_open hc0 hc hKc hKf hKw hCS hBR hLR hSG))

end General

/-! ## 3. At `qStar` -/

section Star
open QPBXTCLink QPBXEncGRun QPBXEncGNowB

/-- **THE HEADLINE at `qStar`.** `ImbrieModel.QAStatement P` from the frozen open inputs:

1. `hCS` CONJ-SUM-2: `ConjSum2Stmt (YRuleF3CO γ) Kc` (rule-2 `conj` ports `≤ Kc n`);
2. `hBR` BITS-RUN-G: `BitsRunGStmt (YRuleF3CO γ) Kf` (rule-2 bits functional `bitsG ≤ Kf n`);
3. `hLR` LAB-RUN-F2 for every keep selection: `LabRunAllF2 (F3 P qStar) γ (cutYO …) Kw`;
4. `hSel` the SEL-CERT inputs with the paper's classes, `QPMergeSel.SelInputsCls P γ` (`G.cg ≤ 1`, `YThrF3C`,
   `K_A ≥ 0`, `ClsBudgets`, `GradePosR`, `PivBoxR`, `PivSafeR`, `BoxGdR`, `HallSlotsR`, `YInertR`,
   FREE-COEF, `HomRG`, `LamGapLink`, `FrozenRowsJG` on `D_c^{gap}`);
5. `hD` Dan's four fields `QPGateC.DanFieldsQ P` (`opIn`, `opInF`, `t2s`, `rows_late`; types unchanged);
6. the thresholds against `qStar`'s count constants: `755 + 8 Kc ≤ qStar.cO`, `2 Kf + 151 ≤ qStar.cB`,
   `2 Kw ≤ qStar.cW` (the row and nonnegativity come from `QUConst.condQ_qStar`). -/
theorem qaStatement_merge (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : 755 + 8 * Kc ≤ QUConst.qStar.cO) (hKf : 2 * Kf + 151 ≤ QUConst.qStar.cB)
    (hKw : 2 * Kw ≤ QUConst.qStar.cW)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hSel : ∀ γ, (F3 P QUConst.qStar).InRange γ → SelInputsCls P γ)
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_merge_q P QUConst.qStar (QUConst.condQ_qStar P).S_pos QPMRStar.parBorel_qStar
    (QUConst.condQ_qStar P).flow_nonneg (QUConst.condQ_qStar P).asm_row hKc hKf hKw hCS hBR hLR
    (fun γ hγ => selCertG_cls P hγ (hSel γ hγ)) (danFieldsAt_qStar hD)

/-- **Dan's fields in the QC (`D*`) form** (`QUFinQ.RemainingNowQC` without `bx`; types verbatim): the two
operator clauses, the class step, and for the later clocks `canon`, `chart`, `radD`. -/
structure DanFieldsQC (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  canon : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e (r : RowKey''),
    jOf (F3 P QUConst.qStar).par e ≠ 0 → 0 < L → QUDom.CanonLow P γ L e r
  chart : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L,
    QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

/-- **The QC form gives Dan's four fields** (`QUFinQ.RemainingNowQC.toQD`, `RemainingNowQD.toQ` without
`bx`). -/
theorem danFieldsQ_of_QC {P : DisorderLaw} (h : DanFieldsQC P) : QPGateC.DanFieldsQ P :=
  ⟨h.opIn, h.opInF, h.t2s, fun γ hγ =>
    QUFinQ.rowsLate_dStar_qStar hγ (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (QUFinQ.t1Cons_of_opIn h.opIn h.opInF γ hγ).2
      (fun L e n r h0 => by
        rcases Nat.eq_zero_or_pos L with rfl | hL
        · exact QUFinQ.witAgree_L0
        · exact QUDom.witAgree_qStar hγ (h.opIn γ hγ) (h.opInF γ hγ) hL (h.canon γ hγ L e r h0 hL))
      (fun L e r _ => QUDom.isoMeas_of_chartHyp (h.chart γ hγ L).1 (h.chart γ hγ L).2)
      (h.radD γ hγ)⟩

/-- **The headline with Dan's later clocks in the QC (`D*`) form.** -/
theorem qaStatement_mergeQC (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : 755 + 8 * Kc ≤ QUConst.qStar.cO) (hKf : 2 * Kf + 151 ≤ QUConst.qStar.cB)
    (hKw : 2 * Kw ≤ QUConst.qStar.cW)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hSel : ∀ γ, (F3 P QUConst.qStar).InRange γ → SelInputsCls P γ)
    (hD : DanFieldsQC P) : ImbrieModel.QAStatement P :=
  qaStatement_merge P hKc hKf hKw hCS hBR hLR hSel (danFieldsQ_of_QC hD)

/-- **Corollary at the new constants, with the values as a hypothesis on `qStar`'s fields.** The run
constants need only `Kc ≤ 19245/8 (= 2405.625)`, `Kf ≤ 49849/2 (= 24924.5)`, `Kw ≤ 35000`. -/
theorem qaStatement_merge_new_of (P : DisorderLaw)
    (hq : QUConst.qStar.cO = 20000 ∧ QUConst.qStar.cB = 50000 ∧ QUConst.qStar.cW = 70000)
    {Kc Kf Kw : ℝ} (hKc' : Kc ≤ 19245 / 8) (hKf' : Kf ≤ 49849 / 2) (hKw' : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hSel : ∀ γ, (F3 P QUConst.qStar).InRange γ → SelInputsCls P γ)
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := hq
  refine qaStatement_merge P ?_ ?_ ?_ hCS hBR hLR hSel hD
  · rw [hO]; linarith
  · rw [hB]; linarith
  · rw [hW]; linarith

/-- **Corollary at the re-pinned `qStar` = `(20000, 50000, 70000)`** (values from `CondQ.flow_eq`). -/
theorem qaStatement_merge_new (P : DisorderLaw)
    {Kc Kf Kw : ℝ} (hKc' : Kc ≤ 19245 / 8) (hKf' : Kf ≤ 49849 / 2) (hKw' : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hSel : ∀ γ, (F3 P QUConst.qStar).InRange γ → SelInputsCls P γ)
    (hD : QPGateC.DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_merge_new_of P (QUConst.condQ_qStar P).flow_eq hKc' hKf' hKw' hCS hBR hLR hSel hD

/-- **Corollary at ANY `q` carrying `(c_O, c_B, c_W) = (20000, 50000, 70000)`** (no `flow_eq` is read: the
ASM row is `QPBXEncGNow.row_Q2`). Dan's fields and SEL-CERT are then needed at that `q`. -/
theorem qaStatement_merge_cand (P : DisorderLaw) (q : QXFinal3.Par)
    (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) (hS : 0 < q.S) (hPar : QPMR.ParBorel q.par1)
    {Kc Kf Kw : ℝ} (hKc' : Kc ≤ 19245 / 8) (hKf' : Kf ≤ 49849 / 2) (hKw' : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P q).InRange γ → ConjSum2Stmt (YRuleF3CO (P := P) (q := q) γ) Kc)
    (hBR : ∀ γ, (F3 P q).InRange γ → BitsRunGStmt (YRuleF3CO (P := P) (q := q) γ) Kf)
    (hLR : ∀ γ, (F3 P q).InRange γ → LabRunAllF2 (F3 P q) γ (cutYO (F3 P q) γ (2 / 3)) Kw)
    (hSG : ∀ γ, (F3 P q).InRange γ →
      QPGateC.SelCertGStmt (F3 P q) γ (cutYO (F3 P q) γ (2 / 3)) (T3 P q) QPBXY.kT)
    (hD : DanFieldsAt P q) : ImbrieModel.QAStatement P := by
  obtain ⟨hO, hB, hW⟩ := hq
  refine qaStatement_merge_q P q hS hPar ?_ ?_ ?_ ?_ ?_ hCS hBR hLR hSG hD
  · rw [hO, hB, hW]; norm_num
  · rw [hO, hB, hW]; exact QPBXEncGNow.row_Q2
  · rw [hO]; linarith
  · rw [hB]; linarith
  · rw [hW]; linarith

end Star

end QPMerge
