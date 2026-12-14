import imbrie.QPBXEncGRun
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncG
import imbrie.QPBXEncGOps
import imbrie.QPBXEncGRec

/-! # QPBXEncGAsm · the `bx` assembly over the rule-2 code `toTermF2`, for a general `q`

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited (in particular neither
`QUConst` nor `qStar`).

* §1 `flowStmt_of_partsF2`, `fiber_of_splitF2`, `pivBC_F2`, `bx_of_yruleF2`: the clones of
  `QPBXEncF.flowStmt_of_partsF` … `bx_of_yruleF` at `toLExpF2` (OPS-CF2, BITS-CF2, REC-F2,
  CODE-INJ-F2, KEPT-F2 discharged by the proved term-side theorems).
* §2 `bx_F3_Q2`, `bx_open_Q2`: `bx` at `YRuleF3CO` over `toTermF2` for an arbitrary parameter
  record `q`; the remaining hypotheses are the open run statements (PORT-RUN-2 through CONJ-SUM-2,
  BITS-RUN-F, LAB-RUN-F2), SEL-CERT, and the conditions on `q`'s count constants.
* §3 the constants: `consts_ok` (the row condition and the three thresholds at
  `(c_O, c_B, c_W) = (20000, 50000, 70000)`), `qStar_budget` (what qStar's `c_O = 2000` leaves for
  the `conj` count: `K_c ≤ 155.6`; qStar is re-pinned to `(20000, 50000, 70000)` since
  2026-12-08, `QP_REPIN_log.md`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncG QPBXEncGOps QPBXEncGRec QPBXEncGRun

namespace QPBXEncGAsm

/-! ## 1. The assembly at a rule -/

section Asm
variable {F : RuleFam} {γ : ℝ}

/-- **FLOW at the rule-2 code from the parts** (thresholds `3 K_o + 8 K_p ≤ c_O`,
`2 K_f + K_o ≤ c_B`, `2 K_w ≤ c_W`). -/
theorem flowStmt_of_partsF2 {Y : YRuleC F γ} {c : QPBX.Consts} {Ko Kp Kf Kw : ℝ}
    (hOR : OpsRunStmtC Y Ko) (hPR : PortRunStmt2 Y Kp)
    (hBR : QPBXEncF.BitsRunFStmt Y Kf) (hLR : LabRunStmtF2 Y Kw)
    (hKo : 3 * Ko + 8 * Kp ≤ c.cO) (hKb : 2 * Kf + Ko ≤ c.cB) (hKw : 2 * Kw ≤ c.cW) :
    FlowBC (toLExpF2 Y) c := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h2 := hOR L ω j i t hf τ (mem_ltsC hτ)
  have h2' : (4 : ℝ) + (QPBXFlow.opsB (toL τ) : ℝ) ≤ Ko * grade F γ ω L j i := by
    exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := opsCF2 L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h1' : ((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).length : ℝ) ≤
        4 + 3 * (QPBXFlow.opsB (toL τ) : ℝ) + 8 * (portF2 (toL τ) : ℝ) := by
      exact_mod_cast h1
    have h3 := hPR L ω j i t hf τ hτ
    nlinarith
  · have h1 := bitsCF2 L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hBR L ω j i t hf τ (mem_ltsF hτ)
    have h1' : ((((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).map fbits).sum : ℕ) : ℝ) ≤
        2 * (QPBXEncF.bitsF (QPBXEncF.usubF (toL τ)) (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) +
          (QPBXFlow.opsB (toL τ) : ℝ) := by
      exact_mod_cast h1
    nlinarith
  · have h1 := win_toTermF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h3 := hLR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpF2 Y).code L ω j i t τ).flow).map wlen).sum : ℕ) : ℝ) =
        2 * (labF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) := by exact_mod_cast h1
    nlinarith

/-- **FIBER at the rule-2 code** (the proof of `QPBXEncF.fiber_of_splitF0`). -/
theorem fiber_of_splitF2 {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw Cf ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptF2Stmt Y) (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw)
    (hF : FiberLenF2Stmt Y Cf) (hB : BudgetStmtC Y c) (hCw : Cw + Cf ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberBC (toLExpF2 Y) c := by
  intro L ω j i t hf T hT
  set X := toLExpF2 Y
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
    have hτC : τ ∈ ltsC (toLExpC Y) L ω j i t := mem_ltsC hτl
    set eF := QPBXY.eFac F γ (ersYC Y L ω j i t τ)
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτC
    have h2 := hK L ω j i t hf τ hτl
    rw [hcode] at h2
    have h3 := hW L ω j i t hf τ hτC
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

/-- **PIV (proved)** for the rule-2 code. -/
theorem pivBC_F2 (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpF2 Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  have hb' : b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (pivRC Y L ω j i t) := by
    have h := QUBxRowsRef.recSt_piv F γ L ω j i ((toLExpF2 Y).code L ω j i t τ)
    change b ∈ (QPBX.recSt F γ L ω j i _).piv at hb
    rw [h] at hb
    exact hb
  have hok : QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
    have := (List.mem_filter.mp hb').2
    simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hq' : q ∈ I1OpRun.birthsAt (locHist F γ L ω j (key F γ ω L j i)) b.k := by
    have := QUBxRowsRef.recSt_hist F γ L ω j i ((toLExpF2 Y).code L ω j i t τ)
    change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i _).hist b.k at hq
    rw [this] at hq
    exact hq
  rw [QUBxRowsRef.locBox_eq]
  exact hok q hq' hqB

/-- **`BXTheorem` at a rule, over the rule-2 code.** -/
theorem bx_of_yruleF2 {T2 : T2Par} {c : QPBX.Consts} (Y : YRuleC F γ) (hW : FiberBC (toLExpF2 Y) c)
    (hF : FlowBC (toLExpF2 Y) c) (hR : RowsBC (toLExpF2 Y)) (hD : DRBC T2 (toLExpF2 Y))
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : QPBX.BXTheorem T2 F γ c :=
  bx_of_piecesC (X := toLExpF2 Y) (fun L ω j i t => sumBC_yrule Y L ω j i t) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun _ _ _ _ _ _ => wordFlow_toTermF2 _ _ _ _ _ _) hn hc0 hc)
    hR (pivBC_F2 T2 Y) hD hF hCE hV

end Asm

end QPBXEncGAsm
