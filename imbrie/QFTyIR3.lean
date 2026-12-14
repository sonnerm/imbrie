import imbrie.QFTyIAudit2Q
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFT2sAuditR2
import imbrie.QLRun
import imbrie.QPCyl
import imbrie.QPD4
import imbrie.QPD4Wit
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIR3 · Type I, round 3 (lead): the T1 pair at canonical witnesses with a principal

Log: `imbrie/QF_TYI_log_r3.md`. New file; nothing existing is edited.

**Decision D6 (lead, route).** The price chain reads `PrinLocT1''` and `GateLocT1` (the latter through
`QPRLVGate.tests_of`) only at `ω ∈ rowBaseC''`: `QPD4.mem_window_ofC`, `QPD4.mem_dStar_of_witnessC`,
`QPD4.rowsLate_of_radC`, and `QCCert.rowCert_first` (through `rowBaseC_sub`; the first-clock certificate can be taken
on `rowEvC''` directly). A point of `rowBaseC''` is the CANONICAL witness `(H, μ) = (QPD4.hR F γ ω L j,
SB.mask (F.n γ) ω)` and carries a principal (`PrincipalK''`). The pair is re-frozen at those witnesses:
`PrinLocT1W`, `GateLocT1W` at the witness predicate `CanonPrinW`. Consequences:
* a principal forces `KeyBdK` (`keyBdK_of_canonPrinW`, from `QRCSD.KeyB.keyBdK_of_boxG`), so degenerate keys and keys
  that stick out of the volume leave Type I (no `Clock0Deg*` leaf, no ghost case, no far-end pad leaf);
* Type I's need of the completed-run strip is the step-form strip at canonical witnesses with `KeyBdK`
  (`StripNeedC`), implied by geo's `QFT2sStepF.CollarStripPtS` (`stripNeedC_of_S`) and by the strip of record
  `QFT2sAuditR2.CollarStripPtSQ` (`stripNeedC_of_SQ`); at canonical witnesses Theorem NR holds
  (`QFT2sNR.noRef_wit_canon`), so the refusal form of scenario S1 is excluded for Type I too;
* the formal collar clause is needed only there (`FormLeafC`, implied by round 2's former `QFTyIAudit2Q.CollarOpInFLtQ`, removed as unused and now in the attic).

Contents:
* §1 `WPred`, `CanonPrinW`, `keyBdK_of_canonPrinW`.
* §2 `PrinLocT1W`, `GateLocT1W`, `TestsW` (the pair and the tests at the witnesses of a predicate).
* §3 consumer side: `CanonOK`, `canonOK_canonPrinW`, **`mem_window_ofW`** (canonical witnesses of rows lie in the
  window, from the restricted pair: the decisive step of the consumer port).
* §4 per-witness step statements: `LocPassAt`, `OutUnderAt` (bodies of `QULi.LocPassR`, `QULr.OutR`),
  `OpUnderPremAt` (body of `QFTyIPC.OpUnderPrem`), `StripAt`, `FormAt`.
* §5 Type I's T1 leaves: `StripNeedC` (from geo's strip), `FormLeafC` (OPEN).
  (The `Iff.rfl` checks, the `.of_full` lifts, `formLeafC_of_Q` and `priceIg_of_targets_S` were removed as unused
  in the restructure of 2026-12-11.)
* §6 worker targets (statements): `PriceOfT1WStmt` (A, consumer), `T1WOfAtStmt` (B, chain), `AtOfLeavesStmt`
  (C, per witness); **`priceIg_of_targets`**: `PriceIg` from A, B, C, `StripNeedC`, `FormLeafC`, `RadDLeaf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator

namespace QFTyIR3

/-! ## 1. Witness predicates -/

section Pred
open ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1 QPD4

/-- A predicate on row witnesses `(L, e, r, ω, H, μ, j)`. -/
abbrev WPred := ℕ → CD.Key → RowKey → Disorder → I1Hist.Hist → (ℤ → Bool) → ℕ → Prop

/-- **The canonical witnesses with a principal**: the rule's own history and mask, and a principal of the key
`e` (some grade) in the witness run at its clock `j`. -/
def CanonPrinW (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : WPred :=
  fun L e _ ω H μ j => H = hR F γ ω L j ∧ μ = SB.mask (F.n γ) ω ∧
    ∃ n i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i

/-- **A canonical witness with a principal has a key with `KeyBdK`** (positive volume). -/
theorem keyBdK_of_canonPrinW {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hL : 0 < L)
    (h : CanonPrinW F par' γ L e r ω H μ j) : QRCSD.KeyB.KeyBdK L e := by
  obtain ⟨-, -, n, i, -, -, hlo, hhi⟩ := h
  exact QRCSD.KeyB.keyBdK_of_boxG hL F.bp (F.Pr γ ω) _ _ i hlo hhi

end Pred

/-! ## 2. The pair at the witnesses of a predicate -/

section Pair
open MBL ImbrieModel PX PX.RS QPRun QPT1Def QPT1Price QPRLT1

/-- **`QPRLK.PrinLocT1''` at the witnesses of `Φ`** (`ex`, `val` verbatim with the premise `Φ`). -/
structure PrinLocT1W (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Φ : WPred) : Prop where
  ex : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∃ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' ∧
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book
  val : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ u v : Config L,
      (∀ c ∉ ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book,
        ∀ x ∈ (runT F par' γ L ω μ H j).Y.st.part.cell c, u x = v x) →
      labSet e u = r.2.2.1 → labSet e v = r.2.2.2 →
      ∀ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' →
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      dL F par' γ L e r (QPT2Moment.sample (coords e) ω) i' =
        PN.enear (runT F par' γ L ω μ H j).Y.st i u - PN.enear (runT F par' γ L ω μ H j).Y.st i v

/-- **`QPRLVGate.GateLocT1` at the witnesses of `Φ`** (`lam` verbatim with the premise `Φ`). -/
structure GateLocT1W (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Φ : WPred) : Prop where
  lam : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      I1WRun.lam (birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
            (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) =
        I1WRun.lam (birthOp (WT F par' γ ω).P
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
          (clip L β.B) (clip L β.S)

/-- **The birth tests of the local run at the witnesses of `Φ`** (`QPRLVGate.tests_of`'s conclusion). -/
def TestsW (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Φ : WPred) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j →
    BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e

end Pair

/-! ## 3. Consumer side -/

section Cons
open ImbrieModel PX QPCyl QPRun QPT1Def
open QPT1Price QPRLT1 QPRLK QPD4

/-- **`Φ` holds at the canonical witness of every canonical row** (what the price chain can supply: a point of
`rowBaseC''` is a `RowWit` at `(hR, SB.mask)` with a principal). -/
def CanonOK (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Φ : WPred) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (j : ℕ),
    RowWit F par' γ L e r ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j →
    (∃ i, IsPrin F γ ω e n (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y.st
      (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).F i) →
    Φ L e r ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j

/-- `CanonPrinW` satisfies `CanonOK`. -/
theorem canonOK_canonPrinW (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) :
    CanonOK F par' γ (CanonPrinW F par' γ) :=
  fun _ _ n _ _ _ _ ⟨i, hi⟩ => ⟨rfl, rfl, n, i, hi⟩

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The decisive consumer step** (`QPD4.mem_window_ofC` / `QRD4O.mem_window_ofG` at canonical witnesses): a point
of `rowBaseC''` lies in the local window over `Dr''`, from the pair and the tests at the witnesses of any `Φ`
that holds at canonical witnesses with a principal. -/
theorem mem_window_ofW {Φ : WPred} (hΦ : CanonOK F par' γ Φ) (Pr : PrinLocT1W F par' γ Φ)
    (tests : TestsW F par' γ Φ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {ω : Disorder}
    (hω : ω ∈ rowBaseC'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} := by
  obtain ⟨hu, j, hA, hB, hj, hk, hm, i, hi, hg, hlo, hhi, hbk, u, v, -, hoff, hlt, hu1, hv1⟩ := hω
  have hW : RowWit F par' γ L e r.1 ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j :=
    ⟨hu, hA, rfl, hB, hj, hk, hm⟩
  have hP : IsPrin F γ ω e n (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y.st
      (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).F i := ⟨hi, hg, hlo, hhi⟩
  have hφ := hΦ L e n r.1 ω j hW ⟨i, hP⟩
  obtain ⟨i', hi', hph⟩ := Pr.ex L e n r.1 ω _ _ j hW hφ i hP
  have hval := Pr.val L e n r.1 ω _ _ j hW hφ i hP u v hoff hu1 hv1 i' hi' hph
  have hi'' : IsPrin'' F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F r.2 i' := by
    refine ⟨hi', ?_⟩
    rw [← hbk]
    unfold bookZ
    rw [hph]
  have hbe := blockEq_ofBox e ω
  have hD : QPT2Moment.sample (coords e) ω ∈ Dr'' F par' γ L e n r := by
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, tests L e r.1 ω _ _ j hW hφ⟩, ⟨i', hi''⟩⟩
    · obtain ⟨e1, e2, e3⟩ := hbe y hy
      have hU := unitBox_blockUnit hu y
      exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
    · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
      rw [← e2, ← hm]
      simp only [maskQ, Finset.mem_filter, hy, true_and, PX.SB.mask,
        Birth.Stage.hardMask, decide_eq_true_eq]
  refine ⟨hD, ?_⟩
  rw [Fr''_eq_dL hi'', hval, sub_zero]
  exact hlt.le

end Cons

/-! ## 4. Per-witness step statements -/

section Steps
open ImbrieModel PX QPRun QLRun
open QPT1Def QPT1Price QPRLT1

/-- **The body of `QULi.LocPassR` at one witness** (the local pass of clock `k` from the premises at `k`). -/
def LocPassAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop :=
  ∀ k < j + 1,
    (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') →
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') →
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) →
    (∀ k' < k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)

/-- **The body of `QULr.OutR` at one witness** (`QUFinP.UnderLocRest` of `QULr.OutAt`). -/
def OutUnderAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop :=
  ∀ k < j + 1,
    (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') →
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') →
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k) →
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) →
    (∀ k' ≤ k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
    QULr.OutAt F par' γ Km A L e r ω j k

end Steps

section StepsQ
open ImbrieModel PX.RS I1OpRun I1OpStep I1WRun QPT1Def QPT1Price QPRLT1 QXFinal3
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The body of `QFTyIPC.OpUnderPrem` at one witness** (the operator clauses up to `k` under the premises at `k`). -/
def OpUnderPremAt (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ) : Prop :=
  ∀ k < j + 1,
    QFTyIPC.PremAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j k →
    (∀ t ≤ k, QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t) ∧
    (∀ t < k, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t)

/-- **The body of geo's step-form strip `QFT2sStepF.CollarStripPtS` at one witness** (`q = qStar`,
`par' = qStar.par1`). -/
def StripAt (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ) : Prop :=
  ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P QUConst.qStar).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r y t →
    QFT2sStepF.OpBelow Crec P QUConst.qStar QUConst.qStar.par1 γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
          (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P QUConst.qStar 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
              ((F3g Crec P QUConst.qStar).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            ((F3g Crec P QUConst.qStar).D L) y t).st.atom i).op

/-- **The body of the former `QFTyIAudit2Q.CollarOpInFLtQ` (removed as unused, now in the attic) at one witness** (the formal collar clause of clock `t < j` at the
witness sample, tests below `t` given). -/
def FormAt (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ) : Prop :=
  ∀ t < j, 1 ≤ t →
    QFTyIPC.TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L
      (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e t →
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

/-! ## 5. Type I's T1 leaves -/

/-- **Type I's need of the completed-run collar strip**: `StripAt` at every canonical witness with a principal
(positive volume). Implied by geo's strip (`stripNeedC_of_S`) and by the strip of record (`stripNeedC_of_SQ`). -/
def StripNeedC (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
    QFTyIR3.CanonPrinW (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    StripAt Crec P γ L e r ω H μ j

/-- **TYPE I'S FORMAL COLLAR LEAF (OPEN; replaces the former `QFTyIAudit2Q.CollarOpInFLtQ`, removed as unused, now in the attic)**: the formal collar clause at
every canonical witness with a principal (positive volume). -/
def FormLeafC (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
    QFTyIR3.CanonPrinW (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    FormAt Crec P γ L e r ω H μ j

variable {Crec}

/-- **geo's step-form strip gives Type I's need** (the principal gives `KeyBdK`). -/
theorem stripNeedC_of_S {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS Crec P QUConst.qStar QUConst.qStar.par1 γ) : StripNeedC Crec P :=
  fun γ hγ L e r ω H μ j hW hc hL0 => hs γ hγ L e r ω H μ j hW (keyBdK_of_canonPrinW hL0 hc)

/-- **The strip of record gives Type I's need.** -/
theorem stripNeedC_of_SQ {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFT2sAuditR2.CollarStripPtSQ Crec P QUConst.qStar QUConst.qStar.par1 γ) : StripNeedC Crec P :=
  stripNeedC_of_S fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ Crec (hs γ hγ)

/-! ## 6. Worker targets and the assembly -/

variable (Crec)

/-- **(A, consumer) TARGET.** `PriceIg` from the pair at the witnesses of any family `Φ γ` that holds at canonical
witnesses with a principal, and `RadDLeaf`. Expected proof: `QFTyIAudit2Q.priceIg_of_t1` with
`QFTyITop.rowsLateC_qStar_noChartg` / `QRD4.rows_of_lateCg` replaced by their ports to `PrinLocT1W`, `TestsW`
(bodies of `QRD4OCons`, `QRD4O.rows_of_lateCG`, `QRD4O.rowsLateC_qStarG`, with `mem_window_ofW`; the first-clock row
certified on `rowEvC''` by `QPD4.rowCert_of_freeC`), and `TestsW` from `GateLocT1W` (body of
`QRD4OChain.testsG_of`). -/
def PriceOfT1WStmt (P : DisorderLaw) : Prop :=
  ∀ Φ : ℝ → WPred,
    (∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      CanonOK (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ)) →
    (∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      PrinLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ) ∧
        GateLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ)) →
    QFTyITop.RadDLeaf Crec P → QFTyIAudit2Q.PriceIg Crec P

/-- **(B, chain) TARGET.** The restricted pair from the two per-witness step inputs at the witnesses of `Φ γ`
(families `KBg`, `KmBg`, `KgBg` at `c_p = 4000`, `r0 = 0`). Expected proof: the per-witness T1 chain of
`QRD4OChain` (`t1RunsKLp_wit` with `LocPassAt` given and the local rest from `OutUnderAt` as in
`QULr.locRestR_of_postAg` / `postPassRA_of_outg`; `runsAt_KB`; `prinG_of_runs`, `gateG_of_runs` with `Φ` for
`GoodG`) ported to `F3g` (`QUFinP.t1LocWRc_KBg` names the `F3g` ingredients). -/
def T1WOfAtStmt (P : DisorderLaw) : Prop :=
  ∀ Φ : ℝ → WPred,
    (∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → Φ γ L e r ω H μ j → 0 < L →
      LocPassAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
          (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j ∧
        OutUnderAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
          (QUFinP.KmBg Crec P QUConst.qStar 4000 0) (QUFinP.KgBg Crec P QUConst.qStar 4000 0) L e r ω H μ j) →
    ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      PrinLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ) ∧
        GateLocT1W (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (Φ γ)

/-- **(C, per witness) TARGET.** At one witness with `KeyBdK`, the two step inputs of the chain from the strip and
the formal clause at that witness. Expected proof: the bodies of the former `QFT2sAuditR2.opLocUpToQ_of_SQ`
(removed as unused, now in the attic),
the former `QFTyIAudit2Q.opFormUpToQ_of` (removed as unused, now in the attic), `QFTyIPCTop.opUnderPrem_of` (with `QFTyIZone.zoneLt`, `QFTyITest.testsOfPrem`) and
`QFTyIPass.passOut`, all at the one witness. -/
def AtOfLeavesStmt (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    QRCSD.KeyB.KeyBdK L e → StripAt Crec P γ L e r ω H μ j → FormAt Crec P γ L e r ω H μ j →
    LocPassAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
        (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j ∧
      OutUnderAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KBg Crec P QUConst.qStar 4000 0)
        (QUFinP.KmBg Crec P QUConst.qStar 4000 0) (QUFinP.KgBg Crec P QUConst.qStar 4000 0) L e r ω H μ j

variable {Crec}

/-- **ASSEMBLY (consumer check of the re-freeze).** The top's field `PriceIg` from the three targets, Type I's
strip need, its formal leaf and `RadDLeaf`, at `Φ γ := CanonPrinW (F3g Crec P qStar) qStar.par1 γ`. -/
theorem priceIg_of_targets {P : DisorderLaw} (hA : PriceOfT1WStmt Crec P) (hB : T1WOfAtStmt Crec P)
    (hC : AtOfLeavesStmt Crec P) (hs : StripNeedC Crec P) (hf : FormLeafC Crec P)
    (hrad : QFTyITop.RadDLeaf Crec P) : QFTyIAudit2Q.PriceIg Crec P :=
  hA (fun γ => CanonPrinW (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (fun γ _ => canonOK_canonPrinW _ _ γ)
    (hB _ (fun γ hγ L e r ω H μ j hW hc hL0 =>
      hC γ hγ L e r ω H μ j hW hL0 (keyBdK_of_canonPrinW hL0 hc) (hs γ hγ L e r ω H μ j hW hc hL0)
        (hf γ hγ L e r ω H μ j hW hc hL0)))
    hrad

end StepsQ

end QFTyIR3
