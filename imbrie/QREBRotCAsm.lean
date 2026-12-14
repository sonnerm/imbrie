import imbrie.QREBRotCEx
import imbrie.QREBRotCBr
import imbrie.QREBRotAsm
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPBXEncG
import imbrie.QREBAnc

/-! # QREBRotCAsm · W1-M: the code `toTermPC pw`, windows, exchange, bridge to `toTermF3C`

`toTermPC pw cells ..` is the root word node over pass 1 and reversed pass 2 of `flPC pw (rfC cells U)`
along the guide `QREBRot.guideQ` (restricted `gOpt3`). `pw = portsG` is `toTermF3C` (`toTermPC_ports`);
`pw = chainP` is the merged code `toTermQC`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXEncF QPCodex.CellRule QPBXEncG

namespace QREBRotC
open QREBRot QREBAnc

variable {L : ℕ}

/-! ## 1. Both passes have the same window -/

theorem winL_conjP_eq (pw : Wr) (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → QREBRot.Pass)
    (h : ∀ r, QPBXFlow.winL (slot r).2.1 = QPBXFlow.winL (slot r).1) :
    QPBXFlow.winL (conjP pw T U chI chO c r slot).2.1 = QPBXFlow.winL (conjP pw T U chI chO c r slot).1 := by
  unfold conjP
  simp only
  rw [QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append, h]

theorem winL_unP_eq (pw : Wr) (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → QREBRot.Pass)
    (h : ∀ r, QPBXFlow.winL (slot r).2.1 = QPBXFlow.winL (slot r).1) :
    QPBXFlow.winL (unP pw k U chI chO c r slot).2.1 = QPBXFlow.winL (unP pw k U chI chO c r slot).1 := by
  cases k with
  | conj T => exact winL_conjP_eq pw T U chI chO c r slot h
  | _ => exact h r

theorem winL_flPC_eq (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flPC pw rf plusAt val keep U g τ pos c r).2.1 =
        QPBXFlow.winL (flPC pw rf plusAt val keep U g τ pos c r).1
  | .opq _, _, _, _ => by rw [flPC]
  | .un k S z z' a, pos, c, r => by
      rw [flPC]
      exact winL_unP_eq pw _ _ _ _ _ _ _ fun r0 =>
        winL_slotF_eq _ _ _ _ _ _ _ _ fun c' r' => winL_flPC_eq pw rf plusAt val keep U g a _ c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flPC_word]
      simp only
      rw [QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXLab.winL_spineO_eq]
      intro j c' r'
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [facPC, Fin.cases_zero]
        exact winL_slotF_eq _ _ _ _ _ _ _ _ fun c'' r'' => winL_flPC_eq pw rf plusAt val keep U g a0 _ c'' r''
      · simp only [facPC, Fin.cases_succ]
        exact winL_collF_eq _ _ _ _ _ _ _ _ fun c'' r'' =>
          winL_flPC_eq pw rf plusAt val keep U g (as k) _ c'' r''

/-! ## 2. The code -/

section Term
variable (pw : Wr) (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
  (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L)

/-- **The code of a labelled term with the writer `pw` and the restricted contact order.** -/
def toTermPC : Term :=
  ⟨.node 0 .word
      ((flPC pw (rfC cells (usubF τ)) plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ [] q
          fun _ => false).1 ++
        QPBXLab.revL
          (flPC pw (rfC cells (usubF τ)) plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ []
            q fun _ => false).2.1) [],
    piv⟩

theorem stat_toTermPC (h : QPT2Cat.Op → ℕ) :
    ((QPT2Code.compile (toTermPC pw cells plusAt val keep q piv τ).flow).map h).sum =
      (h .push + h (.move 0) + h .copyRL + h .ret) +
        st h (flPC pw (rfC cells (usubF τ)) plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ
          [] q fun _ => false).1 +
        st h (flPC pw (rfC cells (usubF τ)) plusAt val keep (usubF τ) (guideQ cells plusAt val keep q τ) τ
          [] q fun _ => false).2.1 :=
  st_root h _

/-- **EXCHANGE at the root** (two writers, same contact order). -/
theorem stat_exchangeC (pw' : Wr) (h : QPT2Cat.Op → ℕ) (v : KRow → ℝ) (k : SInfo L → KRow → Bool) :
    ((QPT2Code.compile (toTermPC pw cells plusAt val keep q piv τ).flow).map h).sum +
        2 * rotR (fun c A a => st h (pw' c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      ((QPT2Code.compile (toTermPC pw' cells plusAt val keep q piv τ).flow).map h).sum +
        2 * rotR (fun c A a => st h (pw c A a)) plusAt v k (usubF τ)
          (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) := by
  rw [stat_toTermPC, stat_toTermPC]
  obtain ⟨h1, h2⟩ := flPC_st h pw pw' (rfC cells (usubF τ)) plusAt val v keep k (usubF τ)
    (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false)
  omega

/-- **WIN**: the window bits of the code are twice the pass-1 window. -/
theorem win_toTermPC :
    ((QPT2Code.compile (toTermPC pw cells plusAt val keep q piv τ).flow).map wlen).sum =
      2 * QPBXFlow.winL (flPC pw (rfC cells (usubF τ)) plusAt val keep (usubF τ)
        (guideQ cells plusAt val keep q τ) τ [] q fun _ => false).1 := by
  have h : ((QPT2Code.compile (toTermPC pw cells plusAt val keep q piv τ).flow).map wlen).sum =
      QPBXFlow.winF (toTermPC pw cells plusAt val keep q piv τ).flow := rfl
  rw [h, toTermPC]
  simp only
  rw [QPBXLab.winF_node, QPBXFlow.winL_append, QPBXLab.winL_revL,
    winL_flPC_eq pw (rfC cells (usubF τ)) plusAt val keep (usubF τ) _ τ [] q (fun _ => false)]
  ring

/-- **The old writer on the restricted contact order is `toTermF3C`.** -/
theorem toTermPC_ports (hC : CostEqStmt) :
    toTermPC portsG cells plusAt val keep q piv τ = toTermF3C cells plusAt val keep q piv τ := by
  unfold toTermPC toTermF3C guideQ
  rw [gOpt3C_eq hC, ← flF3C_eq_sub plusAt val keep cells (usubF τ) (gOpt3 cells plusAt val keep q τ) τ τ
    [] q (fun _ => false) (atP_nil τ)]

/-- The window of the old writer on the restricted order is `2 · labF3`. -/
theorem win_ports (hC : CostEqStmt) :
    ((QPT2Code.compile (toTermPC portsG cells plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF3 cells plusAt val keep q τ := by
  rw [win_toTermPC]
  unfold guideQ
  rw [← flF3C_eq_sub plusAt val keep cells (usubF τ) (gOpt3 cells plusAt val keep q τ) τ τ
    [] q (fun _ => false) (atP_nil τ)]
  have e : QPBXFlow.winL (flF3C cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q
      fun _ => false).1 = costF3C cells plusAt val keep q τ (gOpt3 cells plusAt val keep q τ) := rfl
  rw [e, hC L cells plusAt val keep q τ, costF3_gOpt3]

/-- **WIN-QC**: the window bits of the merged code are `2 · labF3`. -/
theorem win_toTermQC (hC : CostEqStmt) :
    ((QPT2Code.compile (toTermPC chainP cells plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF3 cells plusAt val keep q τ := by
  have e := stat_exchangeC chainP cells plusAt val keep q piv τ portsG wlen val keep
  have hw : rotR (fun c A a => st wlen (chainP c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) =
      1 * rotR (fun c A a => st wlen (portsG c A a)) plusAt val keep (usubF τ)
      (guideQ cells plusAt val keep q τ) τ [] q (fun _ => false) :=
    rotR_mul _ _ 1 (fun c A a ha => by rw [st_win, st_win, winL_chainP ha, one_mul]) _ _ _ _ _ _ _ _ _
  rw [hw, one_mul] at e
  rw [← win_ports cells plusAt val keep q piv τ hC]
  omega

end Term

end QREBRotC
