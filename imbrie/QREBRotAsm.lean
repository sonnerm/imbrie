import imbrie.QREBRotInj
import imbrie.QPCodexWrittenBits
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
import imbrie.QPBXLabEnc
import imbrie.QPBXR1
import imbrie.QPBXWO3

/-! # QREBRotAsm · W1: the gap-chained code, its readouts and its counts

Round of 2026-12-09, item W1 of `QREB_workorder.md`. New file only.

**The revised code** `toTermQ`: the root word node over pass 1 and reversed pass 2 of
`flQ = flP chainP`, along the SAME restricted guide as `QPCodex.CellRule.toTermF3`
(`restrictGuide cells (usubF τ) τ (gOpt3 …)`).

Term level (every labelled term, every cell map):
* `toTermQ_inj`, `recRowsQ_root`, `wordFlow_toTermQ`: decoding, kept rows, word-only;
* `win_toTermQ`: window bits `= 2 · labF3` (exactly those of `toTermF3`);
* `opsQ_le_two`: operations `≤ 2 ·` those of `toTermF3`;
* `bitsQ_exchange`: numeric bits `+ 2·rot(portsG) = ` bits of `toTermF3` `+ 2·rot(chain)`;
* `bitsQ_le_allRows`: any row selection writes at most the all-rows bits. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncF QPBXEncFInj QPCodex.CellRule
open QPBXFlowBits

namespace QREBRot

variable {L : ℕ}

/-! ## 1. The revised code -/

section Term
variable (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
  (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L)

/-- The guide of the revised code: the guide of `toTermF3`, restricted to the cells. -/
def guideQ : Gd := restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt val keep q τ)

/-- **The gap-chained code of a labelled term.** -/
def toTermQ : Term :=
  ⟨.node 0 .word
      ((flQ plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q fun _ => false).1 ++
        QPBXLab.revL
          (flQ plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q fun _ => false).2.1) [],
    piv⟩

/-- A statistic of a root word node over two passes. -/
theorem st_root (h : QPT2Cat.Op → ℕ) (x : Pass) :
    ((QPT2Code.compile (.node 0 .word (x.1 ++ QPBXLab.revL x.2.1) [])).map h).sum =
      (h .push + h (.move 0) + h .copyRL + h .ret) + st h x.1 + st h x.2.1 := by
  have e : ((QPT2Code.compile (.node 0 .word (x.1 ++ QPBXLab.revL x.2.1) [])).map h).sum =
      st h [.node 0 .word (x.1 ++ QPBXLab.revL x.2.1) []] := by simp [st, compileL]
  rw [e, st_node, st_append]
  have hr : st h (QPBXLab.revL x.2.1) = st h x.2.1 := QPBXLabCO.mL_revL h x.2.1
  rw [hr]
  simp [rowOps]
  ring

theorem stat_toTermQ (h : QPT2Cat.Op → ℕ) :
    ((QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).map h).sum =
      (h .push + h (.move 0) + h .copyRL + h .ret) +
        st h (flQ plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q fun _ => false).1 +
        st h (flQ plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q fun _ => false).2.1 :=
  st_root h _

theorem stat_toTermF3 (h : QPT2Cat.Op → ℕ) :
    ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map h).sum =
      (h .push + h (.move 0) + h .copyRL + h .ret) +
        st h (flP portsG plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q
          fun _ => false).1 +
        st h (flP portsG plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q
          fun _ => false).2.1 := by
  rw [toTermF3_eq_G]
  simp only [flP_portsG]
  exact st_root h _

/-- **EXCHANGE at the root**: for every per-operation statistic, the revised code and `toTermF3`
differ by twice the rotation functionals (rotation functional read at any row data `v`, `k`). -/
theorem stat_exchange (h : QPT2Cat.Op → ℕ) (v : KRow → ℝ) (k : SInfo L → KRow → Bool) :
    ((QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).map h).sum +
        2 * rotR (fun c A a => st h (portsG c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map h).sum +
        2 * rotR (fun c A a => st h (chainP c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) := by
  rw [stat_toTermQ, stat_toTermF3]
  obtain ⟨h1, h2⟩ := flP_st h chainP portsG plusAt val v keep k (usubF τ)
    (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false)
  rw [flQ] at *
  omega

/-- **WIN-Q**: the window bits of the revised code are those of `toTermF3`, i.e. `2 · labF3`. -/
theorem win_toTermQ :
    ((QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF3 cells plusAt val keep q τ := by
  have e := stat_exchange cells plusAt val keep q piv τ wlen val keep
  have hw : rotR (fun c A a => st wlen (chainP c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      1 * rotR (fun c A a => st wlen (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 1 (fun c A a ha => by rw [st_win, st_win, winL_chainP ha, one_mul]) _ _ _ _ _ _ _ _ _
  rw [hw, one_mul] at e
  rw [← win_toTermF3 plusAt val keep cells q piv τ]
  omega

/-- **OPS-Q**: the revised code has at most twice the operations of `toTermF3`. -/
theorem opsQ_le_two :
    (QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).length ≤
      2 * (QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).length := by
  have hl : ∀ T : Term, (QPT2Code.compile T.flow).length =
      ((QPT2Code.compile T.flow).map fun _ => 1).sum := fun T => by simp
  rw [hl, hl]
  have e := stat_exchange cells plusAt val keep q piv τ (fun _ => 1) val keep
  have hw : rotR (fun c A a => st (fun _ => 1) (chainP c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      2 * rotR (fun c A a => st (fun _ => 1) (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 2 (fun c A a ha => by rw [st_len, st_len, lenL_chainP ha]) _ _ _ _ _ _ _ _ _
  -- the old rotation operations are part of the old code (exchange against the empty writer)
  obtain ⟨z1, z2⟩ := flP_st (fun _ => 1) portsG (fun _ _ _ => []) plusAt val val keep keep (usubF τ)
    (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false)
  have h0 : rotR (fun c A a => st (fun _ => 1) (([] : List Flow))) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      0 * rotR (fun c A a => st (fun _ => 1) (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 0 (fun c A a _ => by simp [st_nil]) _ _ _ _ _ _ _ _ _
  rw [zero_mul] at h0
  have hF := stat_toTermF3 cells plusAt val keep q piv τ (fun _ => 1)
  simp only at h0 z1 z2 hF
  rw [h0] at z1 z2
  rw [hw] at e
  omega

/-- **BITS-Q (exchange)**: the numeric bits of the revised code plus twice the old rotation bits
equal those of `toTermF3` plus twice the chain bits. -/
theorem bitsQ_exchange (v : KRow → ℝ) (k : SInfo L → KRow → Bool) :
    ((QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).map fbits).sum +
        2 * rotR (fun c A a => bitsL (portsG c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map fbits).sum +
        2 * rotR (fun c A a => bitsL (chainP c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
  stat_exchange cells plusAt val keep q piv τ fbits v k

/-- **WORD-Q.** -/
theorem wordFlow_toTermQ : QPBXW3.WordFlow (toTermQ cells plusAt val keep q piv τ).flow := by
  unfold toTermQ
  refine QPBXW3.WordFlow.node _ _ _ ?_
  have h := flQ_w plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q fun _ => false
  exact allW_append h.1 (QPBXLab.wf_revL _ h.2)

end Term

/-- With the canonical guide, all rows maximise the numeric bits of the revised code. -/
theorem bitsQ_le_allRows (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv piv' : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermQ cells plusAt val keep q piv τ).flow).map fbits).sum ≤
      ((QPT2Code.compile (toTermQ cells plusAt val (fun _ _ => true) q piv' τ).flow).map fbits).sum := by
  have e1 := bitsQ_exchange cells plusAt val keep q piv τ val (fun _ _ => true)
  have e2 := bitsQ_exchange cells plusAt val (fun _ _ => true) q piv' τ val (fun _ _ => true)
  have hg : guideQ cells plusAt val keep q τ = guideQ cells plusAt val (fun _ _ => true) q τ := by
    unfold guideQ
    rw [gOpt3_rows_eq cells plusAt val val keep (fun _ _ => true) q τ]
  rw [hg] at e1
  have hw := writtenBits_le_allRows cells plusAt val keep q piv τ piv'
  omega

/-- **CODE-INJ-Q (term level)**: two labellings of one shadow with equal revised codes, along any
cell maps and row selections, are equal. -/
theorem toTermQ_inj (cells cells' : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep keep' : SInfo L → KRow → Bool) (q : ℤ) (piv piv' : PX.FH.BirthRec → Bool)
    (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e)
    (h : toTermQ cells plusAt val keep q piv (toL τ) = toTermQ cells' plusAt val keep' q piv' (toL τ')) :
    τ = τ' := by
  have h1 := congrArg Term.flow h
  simp only [toTermQ] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := usubF_labelingsC _ _ τ' hτ' τ hτ
  rw [hU] at h2
  exact injQ_any plusAt val keep keep' pl e τ τ' hτ hτ' _ _ _ _ h2

/-! ## 2. Rows of the revised code -/

section Rec
open PX.PW PX.RS PX.RP QPBXLab QPBXR1 QPBXW3

/-- **REC-Q**: whatever the cells, the kept rows of the revised code are a permutation of
`keptRowsOf` (copy of `QPBXEncFRec.recRowsG` at `flQ`). -/
theorem recRowsQ_root (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)
    (cells : Cells L) (keep : SInfo L → KRow → Bool) (piv : PX.FH.BirthRec → Bool) (τ : CLEx L)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i
        (toTermQ cells (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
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
  let T : Term := toTermQ cells plusAt val keep q piv τ.toL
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
  obtain ⟨X1, X2, hXp, hk1, hk2⟩ := flQ_spec plusAt val keep U g τ.toL hl [] q (fun _ => false)
    (fun _ _ => rfl)
  have hk : FSpec ((flQ plusAt val keep U g τ.toL [] q fun _ => false).1 ++
      revL (flQ plusAt val keep U g τ.toL [] q fun _ => false).2.1) (q + 0) (fun _ => false)
      (fun _ => false) (X1 ++ X2) := by
    rw [add_zero]; exact FSpec_append hk1 hk2
  have hn := FSpec_node 0 _ [] q (fun _ => false) _ _ [] hk (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word
        ((flQ plusAt val keep U g τ.toL [] q fun _ => false).1 ++
          revL (flQ plusAt val keep U g τ.toL [] q fun _ => false).2.1) []] =
        compile T.flow := by simp [compileL, T, toTermQ, hU, hg]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa using hXp

end Rec

end QREBRot
