import imbrie.QFTyIOp
import imbrie.QFTyIOpF

/-! # QFTyIPC · the per-clock T1 induction for Type I: frozen interface (QA workflow, lead, round 2)

Log: `imbrie/QF_TYI_log_r2.md` §2. New file; nothing existing is edited.

**Lead decision D1 (route).** Round 1 reduced `QRD4S.OpInWg` to the strip, `QFTyIOp.WitTestsg` and `Clock0Degg`
(`QFTyIOp.opInWg_of_ptD`); `WitTestsg` (the birth tests of the local run at every row-witness sample) is an OUTPUT of
the T1 chain that `OpInWg` feeds (`QPRLVGate.tests_of`), so it cannot be proved on its own. The T1 chain is already a
clock induction whose step hypotheses are CONDITIONAL on the induction premises of the clock (`QULi.LocPassR`,
`QULr.OutR` = `QUFinP.UnderLocRest …`: witness clocks, local clocks `< k`, `iv` up to `k`, `mid` below `k`).
At clock `k` these premises already give the tests of the births of clocks `< k` (two runs at horizon `k`, GLOC's
`BirthLoc`, the transfer of `QPRLVGate.tests_of`), and the operator clauses at clocks `≤ k` need only those tests
(zone form: `QULfGate.gated_leaves_gen` reads its test hypothesis only below the clock, `QF_TYI_Op_log.md` §3).
So the joint induction is run INSIDE the T1 chain: `LocPassR` and `OutR` are produced clock by clock from the
per-clock leaves below, and `WitTestsg`, `OpInWg`, `OpInFLeaf` follow from the T1 output (`QFTyIPCTop`).

This file freezes:
* §1 `TestsLt` (the birth tests of the births of clocks `< k`), `PtDLt` (`QRCSP.PtD` with `TestsLt k`);
* §2 the two collar leaves in per-clock form, both owned by the collar-strip side (t2s), each implying the
  round-1 form: **`CollarStripPtDLt`** (⇒ `QRCSP.CollarStripPtD`, `collarStripPtD_of_lt`) and **`CollarOpInFLt`**
  (⇒ `QFTyIOpF.CollarOpInFg` given the tests, `collarOpInFg_of_lt`);
* §3 the worker statements of round 2: `ZoneLtStmt` (per-clock zone form), `PremAt` / `TestsOfPremStmt` (tests from
  the T1 premises), `OpLocUpTo` / `OpFormUpTo` (operator clauses up to a clock from the tests below it),
  `OpUnderPrem` / `PassOutStmt` (`LocPassR` and `OutR` from the operator clauses under the premises).
The assembly (`TypeISrcg` from these) is `QFTyIPCTop`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIPC

open ImbrieModel PX PX.RS I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1 QLRun QXFinal3

/-! ## 1. The birth tests below a clock -/

section Tests
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}

/-- **The birth tests of the births of clocks `< k`** (`QPT1Def.BirthTestsIn` restricted to the clocks `j < k`). -/
def TestsLt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (e : CD.Key) (k : ℕ) : Prop :=
  ∀ j < k, ∀ q ∈ I1OpRun.birthsAt H j,
    (I1WRun.boxS F.bp (F.Pr γ ω) 0 L
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H j)).st.k q.2.2).sites ⊆ resBox e →
      I1WAgree.GapOK (WT F par' γ ω) ω 0
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H j)) q

theorem testsLt_of_testsIn {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist} {e : CD.Key}
    (h : BirthTestsIn F par' γ L ω μ H e) (k : ℕ) : TestsLt F par' γ L ω μ H e k :=
  fun j _ => h j

theorem TestsLt.mono {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist} {e : CD.Key} {k k' : ℕ}
    (h : TestsLt F par' γ L ω μ H e k) (hk : k' ≤ k) : TestsLt F par' γ L ω μ H e k' :=
  fun j hj => h j (lt_of_lt_of_le hj hk)

/-- **`QRCSP.PtD` with the tests of the clocks `< k` only.** -/
def PtDLt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (k : ℕ) : Prop :=
  (∀ z ∈ CD.box e, 0 ≤ z → QPCyl.BlockUnit (ofBox e y) z) ∧
    (∀ z ∈ resBox e, z ∈ r.2.1 → (F.n γ).τ0 ≤ |transverse (ofBox e y) z|) ∧
    TestsLt F par' γ L (ofBox e y) (maskL e r) (decH r.1) e k

theorem ptDLt_of_ptD {e : CD.Key} {r : RowKey} {y : coords e → ℝ} (h : QRCSP.PtD F par' γ L e r y)
    (k : ℕ) : PtDLt F par' γ L e r y k :=
  ⟨h.1, h.2.1, testsLt_of_testsIn h.2.2 k⟩

/-- **The sample of a row witness satisfies `PtDLt k`** as soon as the tests below `k` hold there (unit blocks and
mask from the witness, as in `QFTyIOp.sample_mem_Dr`). -/
theorem sample_ptDLt {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j)
    (ht : TestsLt F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e k) :
    PtDLt F par' γ L e r (QPT2Moment.sample (coords e) ω) k := by
  obtain ⟨hu, -, hμ, -, -, -, hm⟩ := hW
  have hbe := blockEq_ofBox e ω
  refine ⟨fun y hy _ => ?_, fun y hy hyr => ?_, ht⟩
  · obtain ⟨e1, e2, e3⟩ := hbe y hy
    have hU := QPCyl.unitBox_blockUnit hu y
    exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
  · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
    have hiff : (y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e (QPT2Moment.sample (coords e) ω)) y|) := by
      rw [← e2, ← hm]
      have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
      simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask, Birth.Stage.hardMask,
        decide_eq_true_eq]
    exact hiff.1 hyr

end Tests

/-! ## 2. The two collar leaves in per-clock form (owned by the collar-strip side) -/

section Strip
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN (t2s). The narrowed collar strip, per clock**: `QRCSP.CollarStripPtD` at clock `t` with the point
condition `PtDLt … y t` (tests of the births of clocks `< t` only) in place of `PtD` (tests at every clock).
This is what the joint clock induction can supply; the zone form at clock `t`, which the strip's proof is expected to
use, reads only those tests. It implies `CollarStripPtD` (`collarStripPtD_of_lt`), so every consumer of the
round-1 form (geo's `QRCSP.fields_recC_F3gD`) is served. -/
def CollarStripPtDLt (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    PtDLt (F3g Crec P q) par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- The per-clock strip implies the round-1 strip. -/
theorem collarStripPtD_of_lt {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (h : CollarStripPtDLt Crec P q par' γ) : QRCSP.CollarStripPtD Crec P q par' γ :=
  fun L e r ω H μ j hW y hy t ht ht1 τ i hb hi hnt =>
    h L e r ω H μ j hW y t ht ht1 (ptDLt_of_ptD hy t) τ i hb hi hnt

/-- **OPEN (t2s formal strip + formal slack removal). The plain formal-run clause at the collar births, per
clock**: `QFTyIOpF.CollarOpInFg` with the tests of the births of clocks `< t` at the sample as a hypothesis. Any
point form of the formal strip (at every point with `PtDLt … t`) implies it at the sample (`sample_ptDLt`). -/
def CollarOpInFLt (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j, 1 ≤ t →
    TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.aIdx),
        ¬ (boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
          (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t) (tB τ) i →
        ¬ ((QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.atom i).op

/-- The per-clock formal clause gives the round-1 one once the tests hold at every witness sample. -/
theorem collarOpInFg_of_lt {P : DisorderLaw} (h : CollarOpInFLt Crec P) (ht : QFTyIOp.WitTestsg Crec P) :
    QFTyIOpF.CollarOpInFg Crec P :=
  fun γ hγ L e r ω H μ j hW hL0 t ht' ht1 τ i hb hi hnt =>
    h γ hγ L e r ω H μ j hW hL0 t ht' ht1 (testsLt_of_testsIn (ht γ hγ L e r ω H μ j hW hL0) t) τ i hb hi hnt

end Strip

/-! ## 3. The worker statements of round 2 -/

section Stmts
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **(W-A) The zone form of the completed `opIn` at clock `k` from the tests below `k`**: `QRM12ZL.opInLoc_zone_tests`
(`cp = 833`, `r0 = 0`) with `BirthTestsIn` (all clocks) replaced by `TestsLt … k`. -/
def ZoneLtStmt (P : DisorderLaw) : Prop :=
  ∀ (q : Par) (par' : I1FRun.Params) (γ : ℝ), (F3g Crec P q).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P q) par' γ L e r ω H μ j → 0 < L → ∀ (x : coords e → ℝ) (k : ℕ), k < j + 1 →
    TestsLt (F3g Crec P q) par' γ L (ofBox e x) (maskL e r) (decH r.1) e k →
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmBg Crec P q 833 0 L e j k)ᶜ)
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ QUFinP.KmBg Crec P q 833 0 L e j k →
      ∀ (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op)

/-- **(W-D, completed run) The completed `opIn` at every clock `t ≤ K` at a row-witness sample from the tests of the
clocks `< K` there.** Expected proof: `QFTyIOp.opInLoc_at_ptDg` with `PtDLt t` (zone: `ZoneLtStmt`; strip:
`CollarStripPtDLt`; clock 0: `QRCC0.opInLoc0_F3g_of_chain` or `QFTyIOp.Clock0Degg`) inside the strong induction of
`QRCLP.joint_local` cut at `K` (`QUSur.clockLoc_upto` with `M := t`, `QRCLP.edgeReadsAt_low`). -/
def OpLocUpTo (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ K ≤ j,
    TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e K →
    ∀ t ≤ K, QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t

/-- **(W-D, formal run) The formal `opIn` at every clock `t < K` at a row-witness sample from the tests of the clocks
`< K` there.** Expected proof: `QFTyIOpF.opInFLeaf_of_collar` per clock, with `CollarOpInFLt` (tests below `t`) at
the collar births, `QFTyIOpZ.opInF_zone_F3Bg` + `QUFinP.hSm_Bg` at the tested births, clock 0 as there. -/
def OpFormUpTo (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ K ≤ j,
    TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e K →
    ∀ t < K, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t

end Stmts

section Prem
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The premises of `QULi.LocPassR` at clock `k`** of a row witness (verbatim its four binders): the witness's
clocks, the local clocks below `k`, `iv` up to `k`, `mid` below `k`. The premises of `QULi.LocRestR` and of
`QUFinP.UnderLocRest` contain them (their `mid` goes up to `k`). -/
def PremAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j k : ℕ) : Prop :=
  (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') ∧
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') ∧
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) ∧
    (∀ k' < k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k')))

/-- **`PremAt` is exactly the premise list of `QULi.LocPassR`** (checked by Lean: the four binders fit the
anonymous constructor). A producer of `LocPassR` may take `PremAt` as one hypothesis. -/
theorem locPassR_of_prem {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (h : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      PremAt F par' γ K Km L e r ω H μ j k →
      QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k)
        (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k)) :
    QULi.LocPassR F par' γ K Km :=
  fun L e r ω H μ j hW hL0 k hk hw hl hiv hmid => h L e r ω H μ j hW hL0 k hk ⟨hw, hl, hiv, hmid⟩

/-- **The premises of `QUFinP.UnderLocRest` contain `PremAt`** (its `mid` up to `k` restricted below `k`). A producer
of `QULr.OutR` (= `UnderLocRest … OutAt`) may take `PremAt` as one hypothesis. -/
theorem underLocRest_of_prem {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    {Φ : (L : ℕ) → CD.Key → RowKey → Disorder → ℕ → ℕ → Prop}
    (h : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      PremAt F par' γ K Km L e r ω H μ j k → Φ L e r ω j k) :
    QUFinP.UnderLocRest F par' γ K Km Φ :=
  fun L e r ω H μ j hW hL0 k hk hw hl _ hiv hmid =>
    h L e r ω H μ j hW hL0 k hk ⟨hw, hl, hiv, fun k' hk' => hmid k' hk'.le⟩

/-- **(W-B) The tests below `k` at the sample from the T1 premises at clock `k`** (at `F3g Crec P qStar`, the
families `KBg`, `KmBg` at `c_p = 4000`, `r0 = 0`). Expected proof: `QULm.T1RunsWRp.two` at horizon `k` (the two runs
as `QULb.TwoRunsR … k` from the premises and the margins), `QULb.TwoRunsR.birthLoc` at the births of clocks `< k`
(`QULm.gateLocT1_ofG`, with the ghost case from the clock fields `interC`, the margin `QULm.gateMargin_inner`), then
the transfer of `QPRLVGate.tests_of`. -/
def TestsOfPremStmt (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    PremAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j k →
    TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e k

/-- **The operator clauses below the clock under the T1 premises** (the per-clock content the T1 chain reads). -/
def OpUnderPrem (P : DisorderLaw) (γ : ℝ) : Prop :=
  ∀ L e r ω H μ j, RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    ∀ k < j + 1,
    PremAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j k →
    (∀ t ≤ k, QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t) ∧
    (∀ t < k, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t)

/-- **(W-C) `LocPassR` and `OutR` at `(KBg, KmBg, KgBg)` (`c_p = 4000`, `r0 = 0`) from the operator clauses under the
premises.** Expected proof: `OutR` as in `QRD4S.t1ResBA_of_opInWg` (`QUSup.outF_of_opIn`, `QUSup.outC_of_opIn` at
clock `k`; `UnderLocRest`'s premises contain `PremAt`); `LocPassR` from `QULp.passL` restated with `LocSupp` cut at
`k` (start, `ClockLoc` below `k` by `QUSur.clockLoc_upto` with `M := k`, `FormalLoc` below `k`), i.e. the
induction lemmas `h1_wRunC`, `frameRes_wRunC`, `dtf_wRunC`, `suppF_run_o` called at horizon `k` instead of `jOf`,
then `QULp.locPassR_of` / `QUFinP.locPassR_F3Bg` with that `passL`. -/
def PassOutStmt (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → OpUnderPrem Crec P γ →
    QULi.LocPassR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
        (QUFinP.KmBg Crec P QUConst.qStar 4000 0) ∧
      QULr.OutR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
        (QUFinP.KmBg Crec P QUConst.qStar 4000 0) (QUFinP.KgBg Crec P QUConst.qStar 4000 0)

end Prem

end QFTyIPC
