import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPConstExT2
import imbrie.QPConstExCut
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QXFinal3
import imbrie.QUFin
import imbrie.QCPair

/-! # QCCert · the final assembly in CERTIFICATE form (task T1)

On this tree the final theorem at `qStar` is `QUFin.qaStatement_of_rlFields`, through
`QXFinal3.qaStatement_of_remaining3 : Remaining3 P q → QAStatement P`. `Remaining3` reaches the Type I price
only through `QXFinal3.t1Hyp : T1Hyp''`, built by `QPRLK.t1Hyp''_of` from the four fields `prin`, `gate`,
`meas`, `dr`; and `T1Hyp''` is consumed only by `QPRLK.typeI_price''`. Its field `row` is a `RowCert` per row
with FREE domain and function (`QCPair`). So:

**Generic in the family.**
* `mem_window_of`: upstream's `QPRLK.mem_window''` with `PrinLocT1''` and the tests as separate hypotheses
  (the same proof; `RLT1Hyp''.meas''` on `Dr''` is not read by it).
* `firstRow_ae`, `rowCert_first`: a witnessed row of the FIRST clock (`jOf = 0`) has a certificate on `Dr''`
  from `QPDRL.FirstStmt` (upstream's `QUPreAe.freeRowAe_clock0`, `freeRowAe_clock0_soft`), `PrinLocT1''`, the
  tests and the measurability of its window over `Dr''`.
* `rowsLate_of_rad`: later-clock certificates from two-point radial row data (`QCPair.FreeRowRad`,
  `CoreRowRad`) on ANY family of domains `D L e n r` containing the witnesses' coordinates, with measurable
  windows.

**At `F3 P q`.**
* `Remaining3Cert P q`: `Remaining3` with the four Type I fields replaced by ONE field
  `rows : ∀ γ in range, ∀ L e n r, (rowBase'' …).Nonempty → Nonempty (RowCert (coords e) (rowEv'' …) (tI …)
  (slopeI … K1 …))`, and `iso` dropped (a theorem: `QPCI.Iso.isoHyp_FX`). Fields: `S_pos`, `bx`, `t2_rl`,
  `rows`.
* **`qaStatement_of_remaining3Cert`**: `Remaining3Cert P q → QAStatement P` (`toRemainingC` is
  `QXFinal3.toRemaining` with `typeI_price` from `QCPair.t1Hyp''_of_certs`).

**At `F3 P qStar`.**
* `rows_of_late`: all rows from the LATER-clock certificates alone: the first clock is discharged by
  `QUJetLab.firstStmt_F3`, `QPMRStar.meas_qStar`, `prin`, `gate`.
* **`qaStatement_of_lateCerts`**: `QUFin.qaStatement_of_rlFields` with `ext`, `late_free`, `late_core` (all
  three pinned to `Dr''`) replaced by the single hypothesis `rows_late` (a `RowCert` for every witnessed row
  with `jOf ≠ 0`); the other hypotheses verbatim.

**Which inputs mention `Dr''`, and their fate in certificate form** (see the report for the full table):
`dr`/`drp`/`dra` (`DRT1Hyp''`, `DRT1HypPair`, `DRT1HypAe`) and `ext`, `late_free`, `late_core`: DROPPED
(replaced by `rows_late`); `meas` (`Meas''` on `Dr''`): no longer an input for the later clocks, used here only
for the first clock, where it is a theorem at `qStar`; `prin`, `gate`: KEPT (they do not mention `Dr''`; they
give "the witnesses' coordinates lie in `Dr''` and `|Fr''| ≤ t_I` there": `mem_window_of`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPLadder QPT1Def
  QPConstEx QXFinal QXFinal2

namespace QCCert
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-! ## 1. Generic: the window, the first clock, radial data -/

section Generic
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **Every witness of a new row lies in the local window over `Dr''`** (`QPRLK.mem_window''` without the
field `meas''`: from `PrinLocT1''` and the tests). -/
theorem mem_window_of (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {ω : Disorder}
    (hω : ω ∈ rowBase'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} := by
  obtain ⟨hu, H, μ, hA, hμ, hB, j, hj, hk, hm, i, hi, hg, hlo, hhi, hbk, u, v, -, hoff, hlt, hu1,
    hv1⟩ := hω
  have hW : RowWit F par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hB, hj, hk, hm⟩
  have hP : IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i :=
    ⟨hi, hg, hlo, hhi⟩
  obtain ⟨i', hi', hph⟩ := Pr.ex L e n r.1 ω H μ j hW i hP
  have hval := Pr.val L e n r.1 ω H μ j hW i hP u v hoff hu1 hv1 i' hi' hph
  have hi'' : IsPrin'' F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F r.2 i' := by
    refine ⟨hi', ?_⟩
    rw [← hbk]
    unfold bookZ
    rw [hph]
  have hbe := blockEq_ofBox e ω
  have hD : QPT2Moment.sample (coords e) ω ∈ Dr'' F par' γ L e n r := by
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, tests L e r.1 ω H μ j hW⟩, ⟨i', hi''⟩⟩
    · obtain ⟨e1, e2, e3⟩ := hbe y hy
      have hU := unitBox_blockUnit hu y
      exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
    · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
      rw [← e2, ← hm]
      have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
      simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask,
        Birth.Stage.hardMask, decide_eq_true_eq]
  refine ⟨hD, ?_⟩
  rw [Fr''_eq_dL hi'', hval, sub_zero]
  exact hlt.le

/-- **A witnessed row of the first clock has a.e. free-label data on `Dr''`**, from `QPDRL.FirstStmt`
(the first-clock branch of `QUPreAe.drT1HypAe_of_clock0`, per row). -/
theorem firstRow_ae (hpre : QPDRL.FirstStmt F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e = 0) :
    Nonempty (QPDRAe.FreeRowAe F γ e r.1 (Dr'' F par' γ L e n r) (Fr'' F par' γ L e n r)) := by
  by_cases hs : ∃ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
      ((d : ℕ) : ℤ) ∉ r.1.2.1
  · obtain ⟨d, hdiff, hsoft⟩ := hs
    exact ⟨QUPreAe.freeRowAe_clock0_soft hr h0 d hdiff hsoft⟩
  · have hall : ∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d →
        ((d : ℕ) : ℤ) ∈ r.1.2.1 := by
      intro d hdiff
      by_contra hh
      exact hs ⟨d, hdiff, hh⟩
    obtain ⟨d, hd, hdiff, hP⟩ := hpre L e n r hr h0 hall
    exact ⟨QUPreAe.freeRowAe_clock0 hr h0 d hd hdiff hP⟩

/-- **The certificate of a first-clock row, on `Dr''`.** -/
theorem rowCert_first (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    (hpre : QPDRL.FirstStmt F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (meas : MeasurableSet
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e = 0) :
    Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  obtain ⟨R⟩ := firstRow_ae hpre hr h0
  exact QCPair.rowCert_of_free K hK hε0 hε1 hκ hq (Dr'' F par' γ L e n r)
    (fun ω hω => mem_window_of Pr tests hω) meas
    (QCPair.FreeRowPair.toRad (QPDRA2.FreeRowAe.toPair R (Dr''_sub F par' γ L e n r))
      (Dr''_sub F par' γ L e n r))

/-- **Later-clock certificates from two-point radial row data on arbitrary domains** `D L e n r`: the
witnesses' coordinates lie in the domain, its window is measurable, and the row has free-label or pure-core
radial data on it. -/
theorem rowsLate_of_rad (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    (D : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → Set (coords e → ℝ))
    (hwit : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → ∀ ω ∈ rowBase'' F par' γ L e n r,
      QPT2Moment.sample (coords e) ω ∈ D L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (D L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (D L e n r) (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  intro L e n r hr h0
  have hwin : ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
    fun ω hω => ⟨hwit L e n r h0 ω hω, (mem_window_of Pr tests hω).2⟩
  rcases rad L e n r hr h0 with ⟨⟨R⟩⟩ | ⟨⟨R⟩⟩
  · exact QCPair.rowCert_of_free K hK hε0 hε1 hκ hq _ hwin (meas L e n r h0) R
  · exact QCPair.rowCert_of_core K hK hε0 hε1 _ hwin (meas L e n r h0) R

end Generic

/-! ## 2. At `F3 P q`: `Remaining3` in certificate form -/

/-- **`QXFinal3.Remaining3` in certificate form**: the Type I fields `prin`, `gate`, `meas`, `dr` are replaced
by one certificate per witnessed row; `iso` is a theorem (`QPCI.Iso.isoHyp_FX`). -/
structure Remaining3Cert (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  /-- **the Type I input**: a transversality certificate for every witnessed row (domain and function free) -/
  rows : ∀ γ, (F3 P q).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P q) q.par1 γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P q) q.par1 γ L e n r) (tI (F3 P q) γ n)
      (slopeI (F3 P q) K1 γ n))

section Build
variable {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3Cert P q)
include h

theorem posC : 0 < εX3 P q := εX3_pos P q h.S_pos

/-- **`T1Hyp''` on the range from the certificates** (`QCPair.t1Hyp''_of_certs`). -/
theorem t1HypC (γ : ℝ) (hγ : (F3 P q).InRange γ) : T1Hyp'' P (F3 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F3 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX3 P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX3 P q))).Cdim
    linarith
  exact QCPair.t1Hyp''_of_certs (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1
    (by norm_num [K1]) (by norm_num [K1]) ((consts_X _ (posC h) P le_rfl).sched_P γ) hCd
    (h.rows γ hγ)

theorem rIC_band (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    rI'' P (F3 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine rI''_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI''_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX3 P q) := eps_lt_x (FX_pos (posC h)) hγ
  have h2 : min (e26 P.densityBound) (εX3 P q) ≤ eI3 P := (min_le_right _ _).trans (εX3_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI3 P)

/-- QC4's `t2` with T1's filter parameters at `E_enc = EencOf q`. -/
def t2C : T2Side P (F3 P q) :=
  QPConstEx.t2SideOf P q.par1 (EencOf_nonneg q) (posC h) (εX3_le_II P q)

theorem restHypC (γ : ℝ) (hγ : (F3 P q).InRange γ) :
    QPT2Code.RestHyp (T3 P q) (QPBX.actualBX (T3 P q) (F3 P q) γ (cBX q)) :=
  QPBX.restHyp_actual (legal_X _ hγ) (T2of_ϑ_one _ _ _) (τT_pos _) (h.t2_rl γ hγ) (h.bx γ hγ)
    (by show 2 * (CT2 / 2) ≤ CT2; linarith) le_rfl le_rfl le_rfl
    (K2_legal P.densityBound).V_nonneg (eps_X hγ).1 (eps_X hγ).2 (τT_pos _) (τT_le_one _)
    (kappa_nonneg P q γ)

/-- **`Remaining P` from `Remaining3Cert P q`** (`QXFinal3.toRemaining` with the Type I price from the
certificates and `iso` from `QPCI.Iso.isoHyp_FX`). -/
def toRemainingC : Remaining P where
  εx := εX3 P q
  εx_pos := posC h
  par1 := q.par1
  rI := rI'' P (F3 P q) K1
  rI_nonneg := fun γ hγ => rI''_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rIC_band h
  typeI_price := fun γ hγ => typeI_price'' (t1HypC h γ hγ)
  t2 := t2C h
  typeII_cover := fun γ hγ =>
    QPT2Cover.typeII_cover (legal_X _ hγ)
      (QPT2Code.toCoverHyp (T3 P q) (legal_X _ hγ) (QPBX.actualBX (T3 P q) (F3 P q) γ (cBX q))
        (QPBX.countHyp_actual (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) q.M
          (h.bx γ hγ))
        (ecat_ge3 P q) (restHypC h γ hγ))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (posC h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun _ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (posC h) (εX3_le_rate P q) hγ)
        (QPCI.Reg.scene_FX_all P.densityBound h.S_pos.le (posC h) (εX3_le_All P q) hγ
          (QPCI.Iso.isoHyp_FX P.densityBound hγ))
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le QPCI.Reg.CremX_nonneg (posC h)
          (εX3_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX3 P q)))
      (consts_X _ (posC h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (posC h)

end Build

/-- **`QAStatement P` from `Remaining3Cert P q`.** -/
theorem qaStatement_of_remaining3Cert (P : DisorderLaw) {q : QXFinal3.Par}
    (h : Remaining3Cert P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining P (toRemainingC h)

/-! ## 3. At `F3 P qStar`: only the later-clock certificates are an input -/

/-- **All row certificates at `qStar` from the later-clock ones**: the first clock is a theorem
(`QUJetLab.firstStmt_F3`, `QPMRStar.meas_qStar`, with `prin` and `gate`). -/
theorem rows_of_late (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (prin : PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (rows_late : ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))) :
    ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)) := by
  intro L e n r hr
  by_cases h0 : jOf (F3 P QUConst.qStar).par e = 0
  · exact rowCert_first K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonneg P _)
      (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate) (QUJetLab.firstStmt_F3 hγ)
      (QPMRStar.meas_qStar P γ hγ L e n r) hr h0
  · exact rows_late L e n r hr h0

/-- **`QAStatement P` at `qStar` with the later clocks of Type I in certificate form.**
`QUFin.qaStatement_of_rlFields` with `ext`, `late_free`, `late_core` replaced by `rows_late`: a
transversality certificate (free domain and function) for every witnessed row with `jOf ≠ 0`. -/
theorem qaStatement_of_lateCerts (P : DisorderLaw)
    (prin : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (t2_rl : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLT2.RLT2Hyp (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ)
    (rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)))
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
  qaStatement_of_remaining3Cert P
    ⟨(QUConst.condQ_qStar P).S_pos, QUFin.bx_now fiber ops_run bits_run lab_run rows_all dr_sel,
      t2_rl, fun γ hγ => rows_of_late P hγ (prin γ hγ) (gate γ hγ) (rows_late γ hγ)⟩

end QCCert
