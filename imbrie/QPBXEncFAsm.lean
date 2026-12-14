import imbrie.QPBXEncFRun
import imbrie.QPBXLabAsm
import imbrie.QPBXMEx
import imbrie.QPBXRec
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QPBXEncFAsm · the `bx` assembly over the charge-flow code `toTermF`

Round of 2026-12-08, package **ENC-CF**; work order `BX_workorder11_enccf.md` §6. The clone of
`QPBXLab` §§2–5 (`QPBXLabAsm.lean`) with `toTermF` in place of `toTermO`. No existing file is edited.

* **§1 frozen mechanical statements**: `OpsCFStmt` (`≤ 4 + 3 opsB + 8 portF`), `BitsCFStmt`
  (`≤ 2 bitsF + opsB`), `RecRowsFStmt` (REC-F),
  `KeptFStmt`, `FiberLenFStmt`, `CodeInjFStmt` (CODE-INJ-F). `QPBXLab.DRPermStmt` is reused.
* **§2 transfers (proved)**: `keptF_of_kept`, `rowsF_of_rows`, `drF_of_dr`, `fiberLenF_of_inj`.
* **§3 (proved)**: `flowStmt_of_partsF` (thresholds `3 K_o + 8 K_p ≤ c_O`, `2 K_f + K_o ≤ c_B`,
  `2 K_w ≤ c_W`), `fiber_of_splitF0`, `bx_of_yruleF` (CODE via `wordFlow_toTermF`, PIV, SUM).
* **§4 (proved)**: `bx_F3_F` at `YRuleF3CO`, `bx_nowF` at `qStar` (OPS-RUN at `151`, PORT-RUN at
  `Kp ≤ 193`, BITS-RUN-F at `Kf ≤ 24924`, LAB-RUN-F at `35000`; at the pre-2026-12-08 pin
  `Kf ≤ 49924`, `75000`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT

namespace QPBXEncF

open QPBXTC CLEx

/-! ## 1. Frozen mechanical statements -/

section Frozen
variable {F : RuleFam} {γ : ℝ}

/-- **OPS-CF** (mechanical): the skeleton of `toTermO` (`≤ 4 + 3 opsB`) plus four operations per
extra port in each pass (`portF`: one per opaque leaf, the `conj` ports, `3 m + 1` per word). -/
def OpsCFStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      (QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).length ≤
        4 + 3 * QPBXFlow.opsB τ + 8 * portF (usubF τ) τ

/-- **BITS-CF** (mechanical): each pass has at most `bitsF` numeric bits (`bitsF` follows the
cursors of `flF` and bounds every port by its guide-free carrier: the slot sites, the leaf
footprint, the run of `ndS T`, the colleague's tracked sites); one bit per orientation marker. -/
def BitsCFStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map fbits).sum ≤
        2 * bitsF (usubF τ) τ q + QPBXFlow.opsB τ

/-- **REC-F** (mechanical): the kept rows of the record of `toTermF` are a permutation of
`keptRowsOf` (the rows sit on the slot nodes exactly as in `toTermO`, the orientation choosing the
pass; ports carry no rows). -/
def RecRowsFStmt : Prop :=
  ∀ (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool),
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (QPBX.keptRows F γ L ω j i
          (toTermF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
            piv (toL τ))).Perm
        (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))

/-- **KEPT-F**: as `QPBXLab.KeptOStmt` at the new code. -/
def KeptFStmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBX.keptFac F γ L ω j i ((toLExpF Y).code L ω j i t τ) * QPBXY.eFac F γ (ersYC Y L ω j i t τ)

/-- **FIBER-LEN-F**. -/
def FiberLenFStmt (Y : YRuleC F γ) (Cf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpF Y) L ω j i t,
        ((((ltsC (toLExpF Y) L ω j i t).filter
          fun τ => decide ((toLExpF Y).code L ω j i t τ = T)).length : ℕ) : ℝ) ≤
          Real.exp (Cf * grade F γ ω L j i)

/-- **CODE-INJ-F** (mechanical; decoder in the work order §3.4): at a capped shell the labelings of
the root are pairwise distinct and `toTermF` is injective on them, whatever guide each one uses.
The node skeleton does not depend on the labels (tree, cut, `usubF`, `reachF`, anchors are
labeling-free; the visiting order is read from the side header); the running label at the entry
and the exit of each slot node is the XOR of all earlier ports, and equals the oriented targets
there (the marker `mkO` gives the orientation); so `tgt S z`, `tgt S z′` are read off. -/
def CodeInjFStmt (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((toLExpF Y).lt L ω j i t).Nodup ∧
        ∀ τ ∈ (toLExpF Y).lt L ω j i t, ∀ τ' ∈ (toLExpF Y).lt L ω j i t,
          (toLExpF Y).code L ω j i t τ = (toLExpF Y).code L ω j i t τ' → τ = τ'

end Frozen

/-! ## 2. Transfers -/

section Transfer
variable {F : RuleFam} {γ : ℝ}

theorem keptRows_perm_F (hR : RecRowsFStmt) (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpF Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h1 := hR F γ L ω j i t (Y.cut L ω j i t) (fun σ _ => Y.keep L ω j i t τ σ)
    (pivRC Y L ω j i t) τ hτl
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact h1.trans h2.symm

/-- **KEPT-F from KEPT and REC-F.** -/
theorem keptF_of_kept (hR : RecRowsFStmt) {Y : YRuleC F γ} (hK : KeptStmtC Y) : KeptFStmt Y := by
  intro L ω j i t hf τ hτ
  rw [QPBXLab.keptFac_perm (keptRows_perm_F hR Y hτ)]
  exact hK L ω j i t hf τ hτ

/-- **ROWS at the new code.** -/
theorem rowsF_of_rows (hR : RecRowsFStmt) {Y : YRuleC F γ} (h : RowsStmtC Y) :
    RowsBC (toLExpF Y) := by
  intro L ω j i t hf τ hτ r hr
  exact h L ω j i t hf τ hτ r ((keptRows_perm_F hR Y hτ).subset hr)

/-- **DR at the new code.** -/
theorem drF_of_dr (hR : RecRowsFStmt) (hP : QPBXLab.DRPermStmt) {T2 : T2Par} {Y : YRuleC F γ}
    (h : DRStmtC T2 Y) : DRBC T2 (toLExpF Y) := by
  intro L ω j i t hf τ hτ
  have h0 := h L ω j i t hf τ hτ
  set T := (toLExpC Y).code L ω j i t τ
  set T' := (toLExpF Y).code L ω j i t τ
  refine hP T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T)) (toClass (QPBX.recSt F γ L ω j i T'))
    ?_ ?_ ?_ ?_ h0
  · show (QPBX.recSt F γ L ω j i T).mask = (QPBX.recSt F γ L ω j i T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · show (QPBX.recSt F γ L ω j i T).hist = (QPBX.recSt F γ L ω j i T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · show (QPBX.recSt F γ L ω j i T).piv = (QPBX.recSt F γ L ω j i T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl
  · exact (keptRows_perm_F hR Y hτ).symm

/-- **FIBER-LEN-F at `C_f = 0` from CODE-INJ-F.** -/
theorem fiberLenF_of_inj {Y : YRuleC F γ} (h : CodeInjFStmt Y) : FiberLenFStmt Y 0 := by
  intro L ω j i t hf T _
  obtain ⟨hnd, hinj⟩ := h L ω j i t hf
  rw [zero_mul, Real.exp_zero]
  have hle : ((ltsC (toLExpF Y) L ω j i t).filter
      fun τ => decide ((toLExpF Y).code L ω j i t τ = T)).length ≤ 1 := by
    refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have hca : (toLExpF Y).code L ω j i t a = T := by simpa using ha2
    have hcb : (toLExpF Y).code L ω j i t b = T := by simpa using hb2
    exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)
  exact_mod_cast hle

end Transfer

/-! ## 3. FLOW-F, FIBER-F and the assembly at a rule -/

section Asm
variable {F : RuleFam} {γ : ℝ}

/-- **PIV (proved)** for the charge-flow code (as `QPBXLab.pivBC_O`). -/
theorem pivBC_F (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpF Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  have hb' : b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (pivRC Y L ω j i t) := by
    have h := QUBxRowsRef.recSt_piv F γ L ω j i ((toLExpF Y).code L ω j i t τ)
    change b ∈ (QPBX.recSt F γ L ω j i _).piv at hb
    rw [h] at hb
    exact hb
  have hok : QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
    have := (List.mem_filter.mp hb').2
    simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hq' : q ∈ I1OpRun.birthsAt (locHist F γ L ω j (key F γ ω L j i)) b.k := by
    have := QUBxRowsRef.recSt_hist F γ L ω j i ((toLExpF Y).code L ω j i t τ)
    change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i _).hist b.k at hq
    rw [this] at hq
    exact hq
  rw [QUBxRowsRef.locBox_eq]
  exact hok q hq' hqB

/-- **FLOW at the charge-flow code from the parts** (explicit thresholds). -/
theorem flowStmt_of_partsF {Y : YRuleC F γ} {c : QPBX.Consts} {Ko Kp Kf Kw : ℝ}
    (hO : OpsCFStmt) (hB : BitsCFStmt) (hOR : OpsRunStmtC Y Ko) (hPR : PortRunStmt Y Kp)
    (hBR : BitsRunFStmt Y Kf) (hLR : LabRunStmtF Y Kw)
    (hKo : 3 * Ko + 8 * Kp ≤ c.cO) (hKb : 2 * Kf + Ko ≤ c.cB) (hKw : 2 * Kw ≤ c.cW) :
    FlowBC (toLExpF Y) c := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h2 := hOR L ω j i t hf τ hτ
  have h2' : (4 : ℝ) + (QPBXFlow.opsB (toL τ) : ℝ) ≤ Ko * grade F γ ω L j i := by
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hO L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h1' : ((QPT2Code.compile ((toLExpF Y).code L ω j i t τ).flow).length : ℝ) ≤
        4 + 3 * (QPBXFlow.opsB (toL τ) : ℝ) + 8 * (portF (usubF (toL τ)) (toL τ) : ℝ) := by
      exact_mod_cast h1
    have h3 := hPR L ω j i t hf τ hτ
    linarith only [h1', h2', h3, mul_le_mul_of_nonneg_right hKo hn]
  · have h1 := hB L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hBR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpF Y).code L ω j i t τ).flow).map fbits).sum : ℕ) : ℝ) ≤
        2 * (bitsF (usubF (toL τ)) (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) +
          (QPBXFlow.opsB (toL τ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h1', h2', h3, mul_le_mul_of_nonneg_right hKb hn]
  · have h1 := win_toTermF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hLR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpF Y).code L ω j i t τ).flow).map wlen).sum : ℕ) : ℝ) =
        2 * (labF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) := by exact_mod_cast h1
    linarith only [h1', h3, mul_le_mul_of_nonneg_right hKw hn]

/-- **FIBER at the charge-flow code** (as `QPBXLab.fiber_of_splitO0`). -/
theorem fiber_of_splitF0 {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw Cf ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptFStmt Y) (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw)
    (hF : FiberLenFStmt Y Cf) (hB : BudgetStmtC Y c) (hCw : Cw + Cf ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberBC (toLExpF Y) c := by
  intro L ω j i t hf T hT
  set X := toLExpF Y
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
      exact (not_lt_of_ge (hwN.trans h3)) this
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
    exact nonneg_of_mul_nonneg_right h he0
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

/-- **SUM (proved)**. -/
theorem sumBC_F (Y : YRuleC F γ) : SumBC (toLExpF Y) := sumBC_yrule Y

/-- **`BXTheorem` at a rule, over the charge-flow code** (CODE via WORD-F, SUM, PIV proved). -/
theorem bx_of_yruleF {T2 : T2Par} {c : QPBX.Consts} (Y : YRuleC F γ) (hW : FiberBC (toLExpF Y) c)
    (hF : FlowBC (toLExpF Y) c) (hR : RowsBC (toLExpF Y)) (hD : DRBC T2 (toLExpF Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : QPBX.BXTheorem T2 F γ c :=
  bx_of_piecesC (sumBC_F Y) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_F T2 Y) hD hF hCE hV

end Asm

/-! ## 4. The field `bx` at `YRuleF3CO` and at `qStar` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}
open QPBXTCLink QPBXTCStop

/-- **`Remaining3.bx` at `YRuleF3CO` over `toTermF`**, with the run constants as parameters and
the thresholds of `flowStmt_of_partsF` at `c_O = 20000`, `c_B = 50000`, `c_W = 70000` (re-pinned
2026-12-08 from `(2000, 10⁵, 150000)`, `QP_REPIN_log.md`). -/
theorem bx_F3_F {Ko Kp Kf Kw : ℝ}
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3CO (P := P) (q := q) γ) K ∧
      QPBXTCWeight.WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) K Cw ρw ∧
      CodeInjFStmt (YRuleF3CO (P := P) (q := q) γ))
    (hRec : RecRowsFStmt) (hPerm : QPBXLab.DRPermStmt) (hO : OpsCFStmt) (hB : BitsCFStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3CO (P := P) (q := q) γ) Ko ∧
        PortRunStmt (YRuleF3CO (P := P) (q := q) γ) Kp ∧
        BitsRunFStmt (YRuleF3CO (P := P) (q := q) γ) Kf ∧
        LabRunStmtF (YRuleF3CO (P := P) (q := q) γ) Kw)
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      DRSelStmtCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
        (QXFinal3.cBX q))
    (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000)
    (hKo : 3 * Ko + 8 * Kp ≤ 20000) (hKb : 2 * Kf + Ko ≤ 50000) (hKw : 2 * Kw ≤ 70000) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_new
  intro γ hγ
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hS, hWt, hFS⟩ := hW γ hγ
  obtain ⟨hOR, hPR, hBR, hLR⟩ := hRun γ hγ
  have hε := QXFinal.eps_X hγ
  have hfib : FiberBC (toLExpF (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    fiber_of_splitF0 hK0 hS (keptF_of_kept hRec (kept_F3O hγ)) hWt (fiberLenF_of_inj hFS)
      (budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
        (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) (by rw [add_zero]; exact hCw)
      hρ hε.1 hε.2
      (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le
  have hflow : FlowBC (toLExpF (YRuleF3CO (P := P) (q := q) γ)) (QXFinal3.cBX q) :=
    flowStmt_of_partsF hO hB hOR hPR hBR hLR
      (by show 3 * Ko + 8 * Kp ≤ q.cO; rw [hq.1]; exact hKo)
      (by show 2 * Kf + Ko ≤ q.cB; rw [hq.2.1]; exact hKb)
      (by show 2 * Kw ≤ q.cW; rw [hq.2.2]; exact hKw)
  have hsel := rows_dr_of_selCx _ _ _ _ _ (sel_of_splitCx _ _ _ _ _ (rowsAll_F3O γ hγ) (hD γ hγ))
  refine bx_of_yruleF (YRuleF3CO (P := P) (q := q) γ) hfib hflow (rowsF_of_rows hRec hsel.1)
    (drF_of_dr hRec hPerm hsel.2) (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end F3

section Now
variable {P : DisorderLaw}

/-- **The drop-in for `QPBXLab.bx_nowLab` over `toTermF`**: OPS-RUN at `151` (reduced to TREE-LINK
elsewhere, `QPBXRunOps.opsRun_F3O_K`), PORT-RUN at `Kp ≤ 193`, BITS-RUN-F at `Kf ≤ 24924`,
LAB-RUN-F at `35000` (re-pinned 2026-12-08 with `qStar`'s `(20000, 50000, 70000)`; before:
`Kf ≤ 49924`, LAB-RUN-F at `75000`, reduced to its split by `labRunF_75000`). -/
theorem bx_nowF {Kp Kf : ℝ} (hKp : Kp ≤ 193) (hKf : Kf ≤ 24924)
    (hW : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ → ∃ Cw ρw : ℝ, Cw ≤ QPConstEx.CT2 / 2 ∧
      ρw ≤ QPConstEx.ρT2 ∧
      QPBXTCWeight.WeightStmtC0 (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ)
        QPBXTCStruct.Kst Cw ρw)
    (hFS : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      CodeInjFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ))
    (hRec : RecRowsFStmt) (hPerm : QPBXLab.DRPermStmt) (hO : OpsCFStmt) (hB : BitsCFStmt)
    (hOR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      OpsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 151)
    (hPR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      PortRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kp)
    (hBR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      BitsRunFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      LabRunStmtF (QPBXTCLink.YRuleF3CO (P := P) (q := QUConst.qStar) γ) 35000)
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
  bx_F3_F (P := P) (q := QUConst.qStar) (Ko := 151) (Kp := Kp) (Kf := Kf) (Kw := 35000)
    (fun γ hγ => by
      obtain ⟨Cw, ρw, hCw, hρ, hW'⟩ := hW γ hγ
      exact ⟨QPBXTCStruct.Kst, Cw, ρw, QPBXTCStruct.Kst_nonneg, hCw, hρ,
        QPBXTCStruct.struct_rule P QUConst.qStar γ hγ _, hW', hFS γ hγ⟩)
    hRec hPerm hO hB (fun γ hγ => ⟨hOR γ hγ, hPR γ hγ, hBR γ hγ, hLR γ hγ⟩)
    (fun γ hγ => QUFinO.drSel_F3O hγ (hSp γ hγ) (hC γ hγ) (hS γ hγ))
    (QUConst.condQ_qStar P).flow_eq (by linarith) (by linarith) (by norm_num)

end Now

end QPBXEncF
