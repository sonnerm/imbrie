import imbrie.QREBRotCAsm
import imbrie.QREBRotCInj2
import imbrie.QREBRotCSp
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXEncF
import imbrie.QPBXEncFInj
import imbrie.QPCodexCellRule
import imbrie.QPCodexGuideRows
import imbrie.QPBXFlowBits
import imbrie.QREBRot
import imbrie.QREBRotAsm
import imbrie.QREBAnc
import imbrie.QPBXLabEnc
import imbrie.QPBXR1
import imbrie.QPBXWO3

/-! # QREBRotCAsm2 · W1-M: operations, bits, rows, word-only flows and injectivity of `toTermPC pw` -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncF QPBXEncFInj QPCodex.CellRule QPBXFlowBits

namespace QREBRotC
open QREBRot QREBAnc

variable {L : ℕ}

section Term
variable (pw : Wr) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
  (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L)

/-- **OPS-QC**: the merged code has at most twice the operations of `toTermF3`. -/
theorem opsQC_le_two (hC : CostEqStmt) (hB : BitsCEqStmt) :
    (QPT2Code.compile (toTermPC chainP cells plusAt val keep q piv τ).flow).length ≤
      2 * (QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).length := by
  have hl : ∀ T : Term, (QPT2Code.compile T.flow).length =
      ((QPT2Code.compile T.flow).map fun _ => 1).sum := fun T => by simp
  have hlen := (hB L cells plusAt val keep q piv τ).1
  rw [← toTermPC_ports cells plusAt val keep q piv τ hC] at hlen
  rw [← hlen, hl, hl]
  have e := stat_exchangeC chainP cells plusAt val keep q piv τ portsG (fun _ => 1) val keep
  have hw : rotR (fun c A a => st (fun _ => 1) (chainP c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      2 * rotR (fun c A a => st (fun _ => 1) (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 2 (fun c A a ha => by rw [st_len, st_len, lenL_chainP ha]) _ _ _ _ _ _ _ _ _
  obtain ⟨z1, z2⟩ := flPC_st (fun _ => 1) portsG (fun _ _ _ => []) (rfC cells (usubF τ)) plusAt val val
    keep keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false)
  have h0 : rotR (fun c A a => st (fun _ => 1) (([] : List Flow))) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      0 * rotR (fun c A a => st (fun _ => 1) (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 0 (fun c A a _ => by simp [st_nil]) _ _ _ _ _ _ _ _ _
  rw [zero_mul] at h0
  have hF := stat_toTermPC portsG cells plusAt val keep q piv τ (fun _ => 1)
  simp only at h0 z1 z2 hF
  rw [h0] at z1 z2
  rw [hw] at e
  omega

/-- **BITS-QC (exchange)**. -/
theorem bitsQC_exchange (v : KRow → ℝ) (k : SInfo L → KRow → Bool) :
    ((QPT2Code.compile (toTermPC chainP cells plusAt val keep q piv τ).flow).map fbits).sum +
        2 * rotR (fun c A a => bitsL (portsG c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      ((QPT2Code.compile (toTermPC portsG cells plusAt val keep q piv τ).flow).map fbits).sum +
        2 * rotR (fun c A a => bitsL (chainP c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
  stat_exchangeC chainP cells plusAt val keep q piv τ portsG fbits v k

end Term

/-- With the canonical guide, all rows maximise the numeric bits of the merged code. -/
theorem bitsQC_le_allRows (hC : CostEqStmt) (hB : BitsCEqStmt) (cells : Cells L)
    (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv piv' : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermPC chainP cells plusAt val keep q piv τ).flow).map fbits).sum ≤
      ((QPT2Code.compile (toTermPC chainP cells plusAt val (fun _ _ => true) q piv' τ).flow).map
        fbits).sum := by
  have e1 := bitsQC_exchange cells plusAt val keep q piv τ val (fun _ _ => true)
  have e2 := bitsQC_exchange cells plusAt val (fun _ _ => true) q piv' τ val (fun _ _ => true)
  have hg : gOpt3 cells plusAt val keep q τ = gOpt3 cells plusAt val (fun _ _ => true) q τ :=
    gOpt3_rows_eq cells plusAt val val keep (fun _ _ => true) q τ
  have hg' : guideQ cells plusAt val keep q τ = guideQ cells plusAt val (fun _ _ => true) q τ := by
    unfold guideQ; rw [hg]
  rw [hg'] at e1
  have b1 := (hB L cells plusAt val keep q piv τ).2
  have b2 := (hB L cells plusAt val (fun _ _ => true) q piv' τ).2
  rw [hg] at b1
  have hw := writtenBits_le_allRows cells plusAt val keep q piv τ piv'
  rw [toTermPC_ports cells plusAt val keep q piv τ hC] at e1
  rw [toTermPC_ports cells plusAt val (fun _ _ => true) q piv' τ hC] at e2
  omega

/-- **WORD-QC.** -/
theorem wordFlow_toTermPC (pw : Wr) (hW : WrOK pw) (cells : Cells L) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    QPBXW3.WordFlow (toTermPC pw cells plusAt val keep q piv τ).flow := by
  unfold toTermPC
  refine QPBXW3.WordFlow.node _ _ _ ?_
  have h := flPC_w pw (rfC cells (usubF τ)) hW plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ
    [] q fun _ => false
  exact allW_append h.1 (QPBXLab.wf_revL _ h.2)

/-- **CODE-INJ (term level)**: two labellings of one shadow with equal codes, along the same cell map
and any row selections, are equal. -/
theorem toTermPC_inj (pw : Wr) (hW : WrOK pw) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep keep' : SInfo L → KRow → Bool) (q : ℤ) (piv piv' : PX.FH.BirthRec → Bool)
    (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e)
    (h : toTermPC pw cells plusAt val keep q piv (toL τ) = toTermPC pw cells plusAt val keep' q piv' (toL τ')) :
    τ = τ' := by
  have h1 := congrArg Term.flow h
  simp only [toTermPC] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := usubF_labelingsC _ _ τ' hτ' τ hτ
  rw [hU] at h2
  exact injPC_any pw (rfC cells (usubF (toL τ))) hW plusAt val keep keep' pl (rfOK_C cells _) e τ τ' hτ hτ'
    _ _ _ _ h2

/-! ## Rows of the code -/

section Rec
open PX.PW PX.RS PX.RP QPBXLab QPBXR1 QPBXW3

/-- **REC-Q**: whatever the cells, the kept rows of the revised code are a permutation of
`keptRowsOf` (copy of `QPBXEncFRec.recRowsG` at `flQ`). -/
theorem recRowsPC_root (pw : Wr) (hW : WrOK pw) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)
    (cells : Cells L) (keep : SInfo L → KRow → Bool) (piv : PX.FH.BirthRec → Bool) (τ : CLEx L)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i
        (toTermPC pw cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
          piv (toL τ))).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ)) := by
  have hl : LOK τ.toL := QPBXTC.lok_toL τ (QPBXTC.clok_labelingsC_root cut F γ ω j i t τ hτ)
  set plusAt := plusRun F γ ω L with hplus
  set val := QPT2RL.actRow F γ L ω with hval
  set e := key F γ ω L j i with he
  set q := CD.lo e + 1 with hq
  set H := locHist F γ L ω j e with hH
  set b := maskBits (F.n γ).τ0 ω q (mQ e) with hb
  set U := usubF τ.toL with hU
  set g := guideQ cells plusAt val keep q τ.toL with hg
  let T : Term := toTermPC pw cells plusAt val keep q piv τ.toL
  have hprog : prog F γ L ω j e T = [.push] ++ histOps T.piv q H ++ [.pop, .mask b] ++
      compile T.flow := rfl
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps T.piv H q s0 rfl
  have hr1 : s1.rows = [] := (rows_histOps T.piv H q s0 s1 h1).trans rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [.pop, .mask b] s1 = some s2 := by
    simp [execOps, QPT2Cat.step, k1, s0, s2]
  obtain ⟨X1, X2, hXp, hk1, hk2⟩ := flPC_spec pw (rfC cells U) hW plusAt val keep U g τ.toL hl [] q (fun _ => false)
    (fun _ _ => rfl)
  have hk : FSpec ((flPC pw (rfC cells U) plusAt val keep U g τ.toL [] q fun _ => false).1 ++
      revL (flPC pw (rfC cells U) plusAt val keep U g τ.toL [] q fun _ => false).2.1) (q + 0) (fun _ => false)
      (fun _ => false) (X1 ++ X2) := by
    rw [add_zero]; exact FSpec_append hk1 hk2
  have hn := FSpec_node 0 _ [] q (fun _ => false) _ _ [] hk (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word
        ((flPC pw (rfC cells U) plusAt val keep U g τ.toL [] q fun _ => false).1 ++
          revL (flPC pw (rfC cells U) plusAt val keep U g τ.toL [] q fun _ => false).2.1) []] =
        compile T.flow := by simp [compileL, T, toTermPC, hU, hg]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa using hXp


end Rec

end QREBRotC
