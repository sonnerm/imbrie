import imbrie.QPCodexCellRuleRun
import imbrie.QPGateCAsm
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QXFinal3

/-! # Physical weights and row certificates for the third encoder -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPGateC QPCodex.CellRule

namespace QPCodex.CellAsm

section Pieces
variable {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ}

/-- Each code of a surviving term has exactly that term in its fiber. -/
theorem fiber_eq_eval {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {T : Term} (hT : T ∈ codesC (toLExpF3 Y) L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpF3 Y) L ω j i t)
    (hc : (toLExpF3 Y).code L ω j i t τ = T) :
    fiberC (toLExpF3 Y) L ω j i t T = lEvalC τ := by
  let ts := (ltsC (toLExpF3 Y) L ω j i t).filter fun a => decide ((toLExpF3 Y).code L ω j i t a = T)
  have hm : τ ∈ ts := List.mem_filter.mpr ⟨hτ, decide_eq_true hc⟩
  have hlen := fiberLenF3 Y L ω j i t hf T hT
  rw [zero_mul, Real.exp_zero] at hlen
  have hle : ts.length ≤ 1 := by exact_mod_cast hlen
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (le_antisymm hle (List.length_pos_of_mem hm))
  have hat : τ = a := by simpa [ha] using hm
  change (ts.map lEvalC).sum = _
  simp [ha, hat]

/-- The physical per-term weight bounds the whole fiber because the code is injective. -/
theorem fiber_of_physical_weights {c : QPBX.Consts} {K Cw ρw : ℝ}
    (hK : 0 ≤ K) (hS : StructStmtC Y K) (hR : KeptStmtC Y)
    (hW : QPBXTCWeight.WeightStmtC0 Y K Cw ρw) (hB : BudgetStmtC Y c)
    (hC : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    FiberBC (toLExpF3 Y) c := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, hc⟩ := mem_codesC _ _ _ _ _ _ hT
  rw [fiber_eq_eval hf hT hτ hc]
  let n : ℝ := grade F γ ω L j i
  let M := Weak.tM (F.Pr γ ω) (St F γ ω L j) i t
  let E := (F.P γ).ε ^ (n - ρw * n)
  let ers := ersYC Y L ω j i t τ
  let kf := QPBX.keptFac F γ L ω j i T
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hE : 0 < E := Real.rpow_pos_of_pos hε0 _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  have her : 0 ≤ QPBXY.eFac F γ ers := QPBXY.eFac_nonneg hε0 hτ0 _
  have hrow := keptF3_of_kept hR L ω j i t hf τ hτ
  rw [hc] at hrow
  have hw0 := QPBXY.wN_nonneg hK (toL τ)
  have hw : QPBXY.wN K (toL τ) ≤ M * Real.exp (Cw * n) * E := hW L ω j i t hf τ hτ
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (hw0.trans hw) hE) (Real.exp_pos _)
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hn)
  have hmajor := hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) hE.le)
  have hub := QPBXA.perTerm_le_ubound c (i := i) (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) ers
    (mul_le_mul_of_nonneg_right hρ hn) (hB L ω j i t τ).1 (hB L ω j i t τ).2
  calc
    ‖lEvalC τ‖ ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (toL τ) := hS L ω j i t hf τ hτ
    _ ≤ QPBXY.wN K (toL τ) * (kf * QPBXY.eFac F γ ers) := mul_le_mul_of_nonneg_left hrow hw0
    _ ≤ (M * Real.exp (c.Cbx * n) * E) * (kf * QPBXY.eFac F γ ers) :=
      mul_le_mul_of_nonneg_right hmajor (mul_nonneg hkf her)
    _ = (M * Real.exp (c.Cbx * n) * E * QPBXY.eFac F γ ers) * kf := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hub hkf

/-- Certificate transfer on the gap domain uses equality of the history and pivot,
and the permutation of decoded rows. -/
theorem dr_of_reference {T2 : T2Par} (h : DRStmtCG T2 Y) : DRBCG T2 (toLExpF3 Y) := by
  intro L ω j i t hf τ hτ
  let T := (toLExpC Y).code L ω j i t τ
  let T' := (toLExpF3 Y).code L ω j i t τ
  refine drPermG T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_F3 Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

/-- Reading the pivot from the third code gives its original box certificate. -/
theorem pivots (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpF3 Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  let T := (toLExpF3 Y).code L ω j i t τ
  change b ∈ (QPBX.recSt F γ L ω j i T).piv at hb
  rw [QUBxRowsRef.recSt_piv] at hb
  have hb' : (pivRC Y L ω j i t b) = true := (List.mem_filter.mp hb).2
  simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at hb'
  change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i T).hist b.k at hq
  rw [QUBxRowsRef.recSt_hist] at hq
  rw [QUBxRowsRef.locBox_eq]
  exact hb'.2 q hq hqB

end Pieces

open QXFinal3
/-- The physical weight theorem for the selected expansion has only the coupling-range premise. -/
theorem fiber_at_qStar {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    FiberBC (toLExpF3 (YRuleF3COG (P := P) (q := QUConst.qStar) γ)) (cBX QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weights QPBXTCStruct.Kst_nonneg (QPBXTCStruct.struct_rule P _ γ hγ _)
    (kept_F3OG hγ) (QPBXF.weight0_ofCut (yRuleF3COG_cut γ)
      (QPBXTCWeightCore.weight0_F3O γ hγ (QPBXTCCresFin.spine_F3 hγ) (QPBXTCCresFin.coinc_F3 hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3 hγ) (QPBXTCWeightLeaf.prefixSharp_F3 hγ)))
    (budget_YRuleYCxG _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

end QPCodex.CellAsm
