import imbrie.QPBXLabEnc
import imbrie.QUFinO
import imbrie.QPBXTCWeightDefs
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkFin
import imbrie.QPBXTCStopRule

/-! # QPBXLabAsm · LAB-RUN re-frozen over the two-pass encoder; the `bx` assembly over `toTermO`

Round of 2026-12-08, package **C9' LAB-RUN**; work order `BX_workorder7_lab.md`.

`QPBXTC.LabRunStmtC (YRuleF3CO γ) 75000` (`labHull (toL τ) ≤ K_w n`) is false at deep capped shells
(`QUNCLab.not_labRun_F3O`, conditional on a named witness), and the window bits of `toTermC` grow with
the nesting too (adjoint-oriented nested slots, `QPBXFlowCex`). This file re-states the `bx`
assembly over the two-pass encoder `QPBXLab.toTermO` (`QPBXLabEnc`), whose window bits are exactly
`2 · labO` (`win_toTermO`), and re-freezes LAB-RUN against `labO`.

* **§1 the expansion** `toLExpO Y`: the same labeled terms as `toLExpC Y` (so SUM, STRUCT, WEIGHT,
  BUDGET and every statement about `ltsC` are unchanged, by `rfl`), coded by `toTermO`. PIV (proved).
* **§2 frozen statements**: `LabRunStmtO` (the new LAB-RUN), `OpsCOStmt`, `BitsCOStmt` (term level,
  mechanical, as reductions to FLOW-D's functionals `opsB`, `bitsB`), `RecRowsOStmt` (REC-O,
  mechanical), `KeptOStmt`, `FiberSymOStmt` (FIBERSYM-O, mechanical), `DRPermStmt` (DR's certificate
  does not see the order of the kept rows, mechanical).
* **§3 transfers (proved)**: `labRunO_of_labRun` (old LAB-RUN at `K` gives the new one at `2K`),
  `keptFac_perm`, `keptO_of_kept` (KEPT-O from KEPT and REC-O), `rowsO_of_rows`, `drO_of_dr`
  (ROWS, DR at the new code from the old ones, REC-O and DR-PERM).
* **§4 FLOW-O and FIBER-O (proved from the parts)**: `flowStmt_of_partsO` (with
  `3 K_o ≤ c_O`, `2 K_b + K_o ≤ c_B`, `2 K_w ≤ c_W`, FLOW-D's run functionals unchanged),
  `fiber_of_splitO`, `bx_of_yruleO`.
* **WEIGHT round's change folded in**: colleagues ordered by (anchor, slot index) (`QPBXLabEnc.idxLe`);
  FIBERSYM is replaced by `CodeInjOStmt` (code injective on the root's labelings) ⇒ `FiberLenOStmt … 0`
  (`fiberLenO_of_inj`, proved), used with `QPBXTCWeight.WeightStmtC0` in `fiber_of_splitO0`. The
  `symW` route (`FiberSymOStmt`, `fiber_of_splitO`) is kept only for comparison.
* **§5 the field `bx`** at `YRuleF3CO` (`bx_F3_COLab`) and at `qStar` (`bx_nowLab`, the drop-in for
  `QUFinO.bx_nowO`): WEIGHT0, CODE-INJ-O, OPS-RUN at `600`, BITS-RUN at `45000` (old functionals),
  LAB-RUN-O at `75000`, REC-O, OPS-CO, BITS-CO, DR-PERM; TREE-LINK and SEL-CERT as before. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT

namespace QPBXLab

open QPBXTC CLEx

/-! ## 1. The expansion coded by `toTermO` -/

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The connector-exposing expansion of a rule, coded by the two-pass encoder.** -/
def toLExpO (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

/-- The surviving terms are those of `toLExpC` (definitional). -/
theorem ltsC_O (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpO Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

/-- **SUM (proved)**. -/
theorem sumBC_O (Y : YRuleC F γ) : SumBC (toLExpO Y) := sumBC_yrule Y

/-- **PIV (proved)**: the pivots of the two-pass codes pass `piv_ok` (as `pivBC_yrule`). -/
theorem pivBC_O (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpO Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  have hb' : b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (pivRC Y L ω j i t) := by
    have h := QUBxRowsRef.recSt_piv F γ L ω j i ((toLExpO Y).code L ω j i t τ)
    change b ∈ (QPBX.recSt F γ L ω j i _).piv at hb
    rw [h] at hb
    exact hb
  have hok : QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
    have := (List.mem_filter.mp hb').2
    simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hq' : q ∈ I1OpRun.birthsAt (locHist F γ L ω j (key F γ ω L j i)) b.k := by
    have := QUBxRowsRef.recSt_hist F γ L ω j i ((toLExpO Y).code L ω j i t τ)
    change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i _).hist b.k at hq
    rw [this] at hq
    exact hq
  rw [QUBxRowsRef.locBox_eq]
  exact hok q hq' hqB

end Exp

/-! ## 2. Frozen statements -/

section Frozen
variable {F : RuleFam} {γ : ℝ}

/-- **LAB-RUN-O** (the re-frozen LAB-RUN; the hard part, CP2-T §4.1 charge reconstruction and §7
port count): at every capped shell, every surviving term has `labO (toL τ) ≤ K_w n`, where `labO` is
the window of pass 1 of `toTermO` (residual adjustments of the orientation-aware threading, at Y's
per-node selection). Implied by the old LAB-RUN at `K_w / 2` (`labRunO_of_labRun`); unlike it, it
does not charge a cell once per nested stage: on a nested chain it is the terminal charge
(`QPBXLabChain.toTermO_win_chain`). -/
def LabRunStmtO (Y : YRuleC F γ) (Kw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpO Y) L ω j i t,
        (labO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤ Kw * grade F γ ω L j i

/-- **OPS-CO** (mechanical): `toTermO` has at most `4 + 3 · opsB τ` operations (each pass is the
shape of `toTermC` plus one 4-operation marker per adjoint slot; the rows are split between the
passes). -/
def OpsCOStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      (QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).length ≤ 4 + 3 * QPBXFlow.opsB τ

/-- **BITS-CO** (mechanical): the numeric bits of `toTermO` are at most `2 · bitsB τ q + opsB τ`
(each pass is bounded by `bitsB`, whose terms do not depend on the labels: offsets are bounded by
`|min W − c| + hull W`, the spine visits the anchors in sorted order; reversal keeps every offset;
one bit per marker). -/
def BitsCOStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      ((QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).map fbits).sum ≤
        2 * QPBXFlow.bitsB τ q + QPBXFlow.opsB τ

/-- **REC-O** (mechanical; the mirror of `QPBXTermsCRec.hRecRowsCC`): the kept rows of the record of
`toTermO` are a permutation of `keptRowsOf` (pass 1 reads the forward slots as `flC` does; pass 2 is
pass 1 replayed backwards, since all flips are XORs, so an adjoint slot is entered with its pass-1
exit label `z` and left with its entry label `z′`). -/
def RecRowsOStmt : Prop :=
  ∀ (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool),
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (QPBX.keptRows F γ L ω j i
          (toTermO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
            piv (toL τ))).Perm
        (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))

/-- **KEPT-O**: rows at most the kept factor of the NEW code times the erased factor (from KEPT and
REC-O: `keptO_of_kept`). -/
def KeptOStmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpO Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBX.keptFac F γ L ω j i ((toLExpO Y).code L ω j i t τ) * QPBXY.eFac F γ (ersYC Y L ω j i t τ)

/-- **FIBERSYM-O** (mechanical; the mirror of `QPBXTCFiber.fiberSym`): the symmetry weights of one
fiber of the two-pass code sum to at most `1`. Route: the code determines, slot by slot, the
orientation (marker), the oriented targets (ports and the running label) hence the label pair, and
the rows; colleagues are sorted by anchor then by the codes of both passes, so two terms with one
code differ by a permutation of colleagues, as for `toTermC`. -/
def FiberSymOStmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpO Y) L ω j i t,
        (((ltsC (toLExpO Y) L ω j i t).filter
          fun τ => decide ((toLExpO Y).code L ω j i t τ = T)).map fun τ => QPBXY.symW (toL τ)).sum ≤ 1

/-- **FIBER-LEN-O** (the WEIGHT round's replacement of FIBERSYM, at the two-pass code): every fiber
of a capped shell has at most `e^{C_f n}` terms. -/
def FiberLenOStmt (Y : YRuleC F γ) (Cf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpO Y) L ω j i t,
        ((((ltsC (toLExpO Y) L ω j i t).filter
          fun τ => decide ((toLExpO Y).code L ω j i t τ = T)).length : ℕ) : ℝ) ≤
          Real.exp (Cf * grade F γ ω L j i)

/-- **CODE-INJ-O** (mechanical; replaces FIBERSYM): at a capped shell, the labelings of the root are
pairwise distinct and the two-pass code is injective on them. Route (the decoder of
`QPBXTCFiber`, simplified): at one root every labeling has the same tree, the same cut notes and the
same colleague order (`idxLe` reads only plan sites); running the code reproduces the running label,
so the entry/exit ports and the marker give each slot's oriented targets, hence `tgt S z`, `tgt S z′`,
hence the pair on `S`. Gives FIBER-LEN-O at `C_f = 0` (`fiberLenO_of_inj`). -/
def CodeInjOStmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((toLExpO Y).lt L ω j i t).Nodup ∧
        ∀ τ ∈ (toLExpO Y).lt L ω j i t, ∀ τ' ∈ (toLExpO Y).lt L ω j i t,
          (toLExpO Y).code L ω j i t τ = (toLExpO Y).code L ω j i t τ' → τ = τ'

/-- **DR-PERM** (mechanical): DR's certificate property of a class does not see the order of its kept
rows (re-index `CertData` along the permutation). -/
def DRPermStmt : Prop :=
  ∀ (T2 : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c c' : T2Class),
    c.mask = c'.mask → c.hist = c'.hist → c.piv = c'.piv → c.rows.Perm c'.rows →
      QPDR.KeptRowsDR T2 F γ L e n c → QPDR.KeptRowsDR T2 F γ L e n c'

end Frozen

/-! ## 3. Transfers -/

section Transfer
variable {F : RuleFam} {γ : ℝ}

/-- **The old LAB-RUN at `K` gives LAB-RUN-O at `2K`** (`labO ≤ 2 labHull`). -/
theorem labRunO_of_labRun {Y : YRuleC F γ} {Kw : ℝ} (h : LabRunStmtC Y Kw) :
    LabRunStmtO Y (2 * Kw) := by
  intro L ω j i t hf τ hτ
  have h1 := labO_le_labHull (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (toL τ)
  have h2 := h L ω j i t hf τ hτ
  have h1' : (labO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤ 2 * (QPBXFlow.labHull (toL τ) : ℝ) := by
    exact_mod_cast h1
  linarith

/-- The kept factor depends only on the kept rows up to order. -/
theorem keptFac_perm {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {T T' : Term}
    (h : (QPBX.keptRows F γ L ω j i T).Perm (QPBX.keptRows F γ L ω j i T')) :
    QPBX.keptFac F γ L ω j i T = QPBX.keptFac F γ L ω j i T' := by
  unfold QPBX.keptFac
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem (QPBX.keptRows F γ L ω j i T)
      (fun r => max 1 |QPT2RL.actRow F γ L ω r|⁻¹),
    Fin.prod_univ_fun_getElem (QPBX.keptRows F γ L ω j i T')
      (fun r => max 1 |QPT2RL.actRow F γ L ω r|⁻¹)]
  exact (h.map _).prod_eq

/-- The record rows of the new and the old code of a term are permutations of each other. -/
theorem keptRows_perm_O (hR : RecRowsOStmt) (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpO Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpO Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h1 := hR F γ L ω j i t (Y.cut L ω j i t) (fun σ _ => Y.keep L ω j i t τ σ)
    (pivRC Y L ω j i t) τ hτl
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact h1.trans h2.symm

/-- **KEPT-O from KEPT and REC-O.** -/
theorem keptO_of_kept (hR : RecRowsOStmt) {Y : YRuleC F γ} (hK : KeptStmtC Y) : KeptOStmt Y := by
  intro L ω j i t hf τ hτ
  rw [keptFac_perm (keptRows_perm_O hR Y hτ)]
  exact hK L ω j i t hf τ hτ

/-- **ROWS at the new code from ROWS at the old one and REC-O.** -/
theorem rowsO_of_rows (hR : RecRowsOStmt) {Y : YRuleC F γ} (h : RowsStmtC Y) :
    RowsBC (toLExpO Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_O hR Y hτ).subset hr)

/-- **DR at the new code from DR at the old one, REC-O and DR-PERM.** -/
theorem drO_of_dr (hR : RecRowsOStmt) (hP : DRPermStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtC T2 Y) : DRBC T2 (toLExpO Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpO Y).code L ω j i t τ
  refine hP T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
    ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_O hR Y hτ).symm

/-- A duplicate-free list whose elements are pairwise equal has length at most `1`. -/
theorem length_le_one_of_eq {α : Type*} : ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: _, hn, he => by
      exfalso
      have hab := he a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hab
      exact (List.nodup_cons.mp hn).1 List.mem_cons_self

/-- **FIBER-LEN-O at `C_f = 0` from CODE-INJ-O.** -/
theorem fiberLenO_of_inj {Y : YRuleC F γ} (h : CodeInjOStmt Y) : FiberLenOStmt Y 0 := by
  intro L ω j i t hf T _
  obtain ⟨hnd, hinj⟩ := h L ω j i t hf
  rw [zero_mul, Real.exp_zero]
  have hle : ((ltsC (toLExpO Y) L ω j i t).filter
      fun τ => decide ((toLExpO Y).code L ω j i t τ = T)).length ≤ 1 := by
    refine length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have hca : (toLExpO Y).code L ω j i t a = T := by simpa using ha2
    have hcb : (toLExpO Y).code L ω j i t b = T := by simpa using hb2
    exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)
  exact_mod_cast hle

end Transfer

/-! ## 4. FLOW-O, FIBER-O and the assembly at a rule -/

section Asm
variable {F : RuleFam} {γ : ℝ}

/-- **FLOW at the two-pass code from the parts** (OPS-CO, BITS-CO term-level; FLOW-D's run
functionals; LAB-RUN-O; WIN-O proved). -/
theorem flowStmt_of_partsO {Y : YRuleC F γ} {c : QPBX.Consts} {Ko Kb Kw : ℝ}
    (hO : OpsCOStmt) (hB : BitsCOStmt) (hOR : OpsRunStmtC Y Ko) (hBR : BitsRunStmtC Y Kb)
    (hLR : LabRunStmtO Y Kw) (hKo : 3 * Ko ≤ c.cO) (hKb : 2 * Kb + Ko ≤ c.cB)
    (hKw : 2 * Kw ≤ c.cW) : FlowBC (toLExpO Y) c := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h2 := hOR L ω j i t hf τ hτ
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hO L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h1' : ((QPT2Code.compile ((toLExpO Y).code L ω j i t τ).flow).length : ℝ) ≤
        4 + 3 * (QPBXFlow.opsB (toL τ) : ℝ) := by exact_mod_cast h1
    have h2' : (4 : ℝ) + (QPBXFlow.opsB (toL τ) : ℝ) ≤ Ko * grade F γ ω L j i := by
      exact_mod_cast h2
    nlinarith
  · have h1 := hB L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hBR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpO Y).code L ω j i t τ).flow).map fbits).sum : ℕ) : ℝ) ≤
        2 * (QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) +
          (QPBXFlow.opsB (toL τ) : ℝ) := by exact_mod_cast h1
    have h2' : (4 : ℝ) + (QPBXFlow.opsB (toL τ) : ℝ) ≤ Ko * grade F γ ω L j i := by
      exact_mod_cast h2
    nlinarith
  · have h1 := win_toTermO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hLR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpO Y).code L ω j i t τ).flow).map wlen).sum : ℕ) : ℝ) =
        2 * (labO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) := by exact_mod_cast h1
    nlinarith

/-- **FIBER at the two-pass code from its split** (as `QPBXTC.fiber_of_splitC`; STRUCT, WEIGHT and
the budget are the statements of `toLExpC`, the terms being the same). -/
theorem fiber_of_splitO {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptOStmt Y) (hW : WeightStmtC Y K Cw ρw) (hF : FiberSymOStmt Y)
    (hB : BudgetStmtC Y c) (hCw : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberBC (toLExpO Y) c := by
  intro L ω j i t hf T hT
  set X := toLExpO Y
  set n := grade F γ ω L j i with hn
  set U := QPBXA.ubound (F := F) (γ := γ) c L ω j i t
  set kf := QPBX.keptFac F γ L ω j i T
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  set fl := (ltsC X L ω j i t).filter fun τ => decide (X.code L ω j i t τ = T)
  have hper : ∀ τ ∈ fl, ‖lEvalC τ‖ ≤ QPBXY.symW (toL τ) * (U * kf) := by
    intro τ hτ
    obtain ⟨hτl, hτc⟩ := List.mem_filter.mp hτ
    have hcode : X.code L ω j i t τ = T := by simpa using hτc
    set eF := QPBXY.eFac F γ (ersYC Y L ω j i t τ)
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτl
    have h2 := hK L ω j i t hf τ hτl
    rw [hcode] at h2
    have h3 := hW L ω j i t hf τ hτl
    have hwN := QPBXY.wN_nonneg hK0 (toL τ)
    have hsym := QPBXY.symW_pos (toL τ)
    have hexp := Real.exp_pos (Cw * n)
    have hεp := Real.rpow_pos_of_pos hε0 ((n : ℝ) - ρw * n)
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
      by_contra hneg
      rw [not_le] at hneg
      have : QPBXY.symW (toL τ) * Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
          (F.P γ).ε ^ ((n : ℝ) - ρw * n) < 0 := by
        have := mul_neg_of_pos_of_neg hsym hneg
        have := mul_neg_of_neg_of_pos this hexp
        exact mul_neg_of_neg_of_pos this hεp
      linarith
    have hub := QPBXA.perTerm_le_ubound (F := F) (γ := γ) c (L := L) (ω := ω) (j := j) (i := i)
      (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) (ersYC Y L ω j i t τ)
      (mul_le_mul_of_nonneg_right hρ hn0) (hB L ω j i t τ).1 (hB L ω j i t τ).2
    calc ‖lEvalC τ‖
        ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := h1
      _ ≤ QPBXY.wN K (toL τ) * (kf * eF) := mul_le_mul_of_nonneg_left h2 hwN
      _ ≤ (QPBXY.symW (toL τ) * Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n)) * (kf * eF) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hkf heF)
      _ = QPBXY.symW (toL τ) * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by ring
      _ ≤ QPBXY.symW (toL τ) * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by
          gcongr
      _ ≤ QPBXY.symW (toL τ) * (U * kf) := by
          gcongr
          exact hub
  have hsum : ((fl.map fun τ => ‖lEvalC τ‖)).sum ≤
      (fl.map fun τ => QPBXY.symW (toL τ) * (U * kf)).sum :=
    List.sum_le_sum fun τ hτ => hper τ hτ
  have hU : 0 ≤ U * kf := by
    obtain ⟨τ, hτ, hcode⟩ := mem_codesC X L ω j i t hT
    have hτf : τ ∈ fl := List.mem_filter.mpr ⟨hτ, by simpa using hcode⟩
    have h := (norm_nonneg _).trans (hper τ hτf)
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_pos_of_neg (QPBXY.symW_pos (toL τ)) hc
    linarith
  have hfac : (fl.map fun τ => QPBXY.symW (toL τ) * (U * kf)).sum =
      (fl.map fun τ => QPBXY.symW (toL τ)).sum * (U * kf) := by
    rw [List.sum_map_mul_right]
  calc ‖fiberC X L ω j i t T‖
      = ‖(fl.map lEvalC).sum‖ := rfl
    _ ≤ (fl.map fun τ => ‖lEvalC τ‖).sum := by
        have := QPBXY.norm_list_sum_le (fl.map lEvalC)
        simpa [List.map_map, Function.comp_def] using this
    _ ≤ (fl.map fun τ => QPBXY.symW (toL τ)).sum * (U * kf) := hsum.trans_eq hfac
    _ ≤ 1 * (U * kf) := mul_le_mul_of_nonneg_right (hF L ω j i t hf T hT) hU
    _ = U * kf := one_mul _

/-- **FIBER at the two-pass code from STRUCT, KEPT-O, WEIGHT0, FIBER-LEN-O and the budget** (as
`QPBXTCWeight.fiber_of_splitC0`: WEIGHT without `symW`). -/
theorem fiber_of_splitO0 {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw Cf ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptOStmt Y) (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw)
    (hF : FiberLenOStmt Y Cf) (hB : BudgetStmtC Y c) (hCw : Cw + Cf ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberBC (toLExpO Y) c := by
  intro L ω j i t hf T hT
  set X := toLExpO Y
  set n := grade F γ ω L j i with hn
  set U := QPBXA.ubound (F := F) (γ := γ) c L ω j i t
  set kf := QPBX.keptFac F γ L ω j i T
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  set fl := (ltsC X L ω j i t).filter fun τ => decide (X.code L ω j i t τ = T)
  set e := Real.exp (-(Cf * n)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hper : ∀ τ ∈ fl, ‖lEvalC τ‖ ≤ e * (U * kf) := by
    intro τ hτ
    obtain ⟨hτl, hτc⟩ := List.mem_filter.mp hτ
    have hcode : X.code L ω j i t τ = T := by simpa using hτc
    set eF := QPBXY.eFac F γ (ersYC Y L ω j i t τ)
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτl
    have h2 := hK L ω j i t hf τ hτl
    rw [hcode] at h2
    have h3 := hW L ω j i t hf τ hτl
    have hwN := QPBXY.wN_nonneg hK0 (toL τ)
    have hexp := Real.exp_pos (Cw * n)
    have hεp := Real.rpow_pos_of_pos hε0 ((n : ℝ) - ρw * n)
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
      by_contra hneg
      rw [not_le] at hneg
      have : Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
          (F.P γ).ε ^ ((n : ℝ) - ρw * n) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hexp) hεp
      linarith
    have hub := QPBXA.perTerm_le_ubound (F := F) (γ := γ) c (L := L) (ω := ω) (j := j) (i := i)
      (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) (ersYC Y L ω j i t τ)
      (mul_le_mul_of_nonneg_right hρ hn0) (hB L ω j i t τ).1 (hB L ω j i t τ).2
    have hsplit : Real.exp (Cw * n) = e * Real.exp ((Cw + Cf) * n) := by
      rw [he, ← Real.exp_add]; ring_nf
    calc ‖lEvalC τ‖
        ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := h1
      _ ≤ QPBXY.wN K (toL τ) * (kf * eF) := mul_le_mul_of_nonneg_left h2 hwN
      _ ≤ (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n)) * (kf * eF) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hkf heF)
      _ = e * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp ((Cw + Cf) * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by rw [hsplit]; ring
      _ ≤ e * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by
          gcongr
      _ ≤ e * (U * kf) := by
          gcongr
          exact hub
  have hU : 0 ≤ U * kf := by
    obtain ⟨τ, hτ, hcode⟩ := mem_codesC X L ω j i t hT
    have hτf : τ ∈ fl := List.mem_filter.mpr ⟨hτ, by simpa using hcode⟩
    have h := (norm_nonneg _).trans (hper τ hτf)
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_pos_of_neg he0 hc
    linarith
  have hsum : (fl.map fun τ => ‖lEvalC τ‖).sum ≤ (fl.map fun _ => e * (U * kf)).sum :=
    List.sum_le_sum fun τ hτ => hper τ hτ
  have hconst : (fl.map fun _ => e * (U * kf)).sum = (fl.length : ℝ) * (e * (U * kf)) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hlen : (fl.length : ℝ) ≤ Real.exp (Cf * n) := hF L ω j i t hf T hT
  have hee : Real.exp (Cf * n) * e = 1 := by
    rw [he, ← Real.exp_add]; simp
  calc ‖fiberC X L ω j i t T‖
      = ‖(fl.map lEvalC).sum‖ := rfl
    _ ≤ (fl.map fun τ => ‖lEvalC τ‖).sum := by
        have := QPBXY.norm_list_sum_le (fl.map lEvalC)
        simpa [List.map_map, Function.comp_def] using this
    _ ≤ (fl.length : ℝ) * (e * (U * kf)) := hsum.trans_eq hconst
    _ ≤ Real.exp (Cf * n) * (e * (U * kf)) :=
        mul_le_mul_of_nonneg_right hlen (mul_nonneg he0.le hU)
    _ = U * kf := by rw [← mul_assoc, hee, one_mul]

/-- **`BXTheorem` at a rule, over the two-pass code**, from FIBER-O, FLOW-O, ROWS-O, DR-O (CODE,
WORD-O, SUM and PIV proved). -/
theorem bx_of_yruleO {T2 : T2Par} {c : QPBX.Consts} (Y : YRuleC F γ) (hW : FiberBC (toLExpO Y) c)
    (hF : FlowBC (toLExpO Y) c) (hR : RowsBC (toLExpO Y)) (hD : DRBC T2 (toLExpO Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : QPBX.BXTheorem T2 F γ c :=
  bx_of_piecesC (sumBC_O Y) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermO _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_O T2 Y) hD hF hCE hV

end Asm

/-! ## 5. The field `bx` at `YRuleF3CO`, over the two-pass code -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink QPBXTCStop

/-- **`Remaining3.bx` at `YRuleF3CO` over `toTermO`**: as `QPBXTCLink.bx_F3_CO` with LAB-RUN-O in
place of LAB-RUN, FLOW-D's run functionals at `3 K_o ≤ c_O = 20000`, `2 K_b + K_o ≤ c_B = 50000`,
`2 K_w ≤ c_W = 70000` (`K_o = 600`, `K_b = 24700`, `K_w = 35000`; before the 2026-12-08 re-pin
`K_b = 45000`, `K_w = 75000` at `(2000, 10⁵, 1.5·10⁵)`, `QP_REPIN_log.md`), and the mechanical
REC-O, OPS-CO, BITS-CO, FIBERSYM-O, DR-PERM. -/
theorem bx_F3_COLab
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3CO (P := P) (q := q) γ) K ∧
      QPBXTCWeight.WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) K Cw ρw ∧
      CodeInjOStmt (YRuleF3CO (P := P) (q := q) γ))
    (hRec : RecRowsOStmt) (hPerm : DRPermStmt) (hO : OpsCOStmt) (hB : BitsCOStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3CO (P := P) (q := q) γ) 600 ∧
        BitsRunStmtC (YRuleF3CO (P := P) (q := q) γ) 24700 ∧
        LabRunStmtO (YRuleF3CO (P := P) (q := q) γ) 35000)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_new
  intro γ hγ
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hS, hWt, hFS⟩ := hW γ hγ
  obtain ⟨hOR, hBR, hLR⟩ := hRun γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpO (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitO0 hK0 hS (keptO_of_kept hRec (kept_F3O hγ)) hWt (fiberLenO_of_inj hFS)
      (budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) (by rw [add_zero]; exact hCw)
      hρ hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpO (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    flowStmt_of_partsO hO hB hOR hBR hLR (by show 3 * (600 : ℝ) ≤ q.cO; rw [hq.1]; norm_num)
      (by show 2 * (24700 : ℝ) + 600 ≤ q.cB; rw [hq.2.1]; norm_num)
      (by show 2 * (35000 : ℝ) ≤ q.cW; rw [hq.2.2]; norm_num)
  have hsel := rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))
  refine bx_of_yruleO (YRuleF3CO (P := P) (q := q) γ) hfib hflow (rowsO_of_rows hRec hsel.1)
    (drO_of_dr hRec hPerm hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end F3

section Now
variable {P : DisorderLaw}

/-- **The drop-in for `QUFinO.bx_nowO`**: the field `bx` at `qStar`, with LAB-RUN-O (`35000`) in place
of LAB-RUN, OPS-RUN at `600`, BITS-RUN at `24700` (FLOW-D's functionals at the re-pinned
`(20000, 50000, 70000)`; before 2026-12-08: `45000`, `75000`), TREE-LINK (`SpineStmt`,
`CoincStmt`) and SEL-CERT as before, and the mechanical REC-O, OPS-CO, BITS-CO, FIBERSYM-O, DR-PERM. -/
theorem bx_nowLab
    (hW : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ → ∃ Cw ρw : ℝ, Cw ≤ QPConstEx.CT2 / 2 ∧
      ρw ≤ QPConstEx.ρT2 ∧
      QPBXTCWeight.WeightStmtC0 (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ)
        QPBXTCStruct.Kst Cw ρw)
    (hFS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      CodeInjOStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ))
    (hRec : RecRowsOStmt) (hPerm : DRPermStmt) (hO : OpsCOStmt) (hB : BitsCOStmt)
    (hOR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 600)
    (hBR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 24700)
    (hLR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      LabRunStmtO (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 35000)
    (hSp : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    (hS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ
        (QXFinal3.cBX QUConst.qStar) :=
  bx_F3_COLab (P := P) (q := QUConst.qStar)
    (fun γ hγ => by
      obtain ⟨Cw, ρw, hCw, hρ, hW'⟩ := hW γ hγ
      exact ⟨QPBXTCStruct.Kst, Cw, ρw, QPBXTCStruct.Kst_nonneg, hCw, hρ,
        QPBXTCStruct.struct_rule P QUConst.qStar γ hγ _, hW', hFS γ hγ⟩)
    hRec hPerm hO hB (fun γ hγ => ⟨hOR γ hγ, hBR γ hγ, hLR γ hγ⟩)
    (fun γ hγ => QUFinO.drSel_F3O hγ (hSp γ hγ) (hC γ hγ) (hS γ hγ))
    (QUConst.condQ_qStar P).flow_eq

end Now

end QPBXLab
