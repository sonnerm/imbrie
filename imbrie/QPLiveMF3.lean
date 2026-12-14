import imbrie.QPLiveMRed
import imbrie.QPBXTCLinkF3
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncFChkFix

/-! # QPLiveMF3 · LIVE-MASS-R at `F3`: the scale piece and the numeric instance

Roadmap leaf M2, log `QP_LIVEM_log.md`. No existing file is edited.

* `scaleR_F3`: `a_j ≤ (10/17) · n` at every capped shell of `F3` (`a_{j+1} ≤ n`,
  `QPT2Cover.scale_le_grade`, and `q₋ a_j ≤ a_{j+1}` with `q₋ = 17/10`).
* `liveMassR_mono`: `LiveMassRStmt` is monotone in the constant.
* **`liveMassR_F3_618`**: at `YRuleF3CO γ` (every `q`, every `γ` in range), the four open run pieces
  `LiveChronR`, `LiveInRootR`, `LivePlyR … 2`, `BornRunR … 525 10^{-12}` and `RootWinR … 10^6`
  give `LiveMassRStmt (YRuleF3CO γ) 618`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover

namespace QPLiveM

open QPBXTC QPBXEncFChk

/-- `LiveMassRStmt` is monotone in the constant. -/
theorem liveMassR_mono {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ} {K K' : ℝ} (h : LiveMassRStmt Y K)
    (hK : K ≤ K') : LiveMassRStmt Y K' := by
  intro L ω j i t hf
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  exact (h L ω j i t hf).trans (mul_le_mul_of_nonneg_right hK hn)

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **The scale piece at `F3`**: `a_j ≤ (10/17) n`. -/
theorem scaleR_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    ScaleR (QXFinal3.F3 P q) γ (10 / 17) := by
  intro L ω j i t hf
  have h := QXFinal.legal_X P.densityBound hγ
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key (QXFinal3.F3 P q) γ ω L j i) = ((QXFinal3.F3 P q).P γ).a (j + 1) := rfl
  rw [he, h.sched.a] at hgr
  have hr := (QXFinal3.F3 P q).par.lo_ratio j
  have hqm : (QXFinal3.F3 P q).par.qm = 17 / 10 := QPConstEx.parT_qm
  rw [hqm] at hr
  have h2 : (((QXFinal3.F3 P q).par.a (j + 1) : ℕ) : ℝ) ≤ (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := by
    exact_mod_cast hgr
  linarith

/-- **LIVE-MASS-R at `F3`, `Kl = 618`, from the open run pieces.** -/
theorem liveMassR_F3_618 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (hC : LiveChronR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ))
    (hR : LiveInRootR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ))
    (hP : LivePlyR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 2)
    (hB : BornRunR (QXFinal3.F3 P q) γ 525 (1 / 10 ^ 12))
    (hW : RootWinR (QXFinal3.F3 P q) γ (10 ^ 6)) :
    LiveMassRStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 618 := by
  refine liveMassR_mono (liveMassR_of_pieces (by norm_num) (by norm_num) hC hR hP hB hW
    (scaleR_F3 hγ)) ?_
  norm_num

end F3

end QPLiveM

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPLiveM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTC QPBXEncFChk
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem scaleR_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    ScaleR (QXFinal3.F3g Crec P q) γ (10 / 17) := by
  intro L ω j i t hf
  have h := QXFinal.legal_X P.densityBound hγ
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key (QXFinal3.F3g Crec P q) γ ω L j i) = ((QXFinal3.F3g Crec P q).P γ).a (j + 1) := rfl
  rw [he, h.sched.a] at hgr
  have hr := (QXFinal3.F3g Crec P q).par.lo_ratio j
  have hqm : (QXFinal3.F3g Crec P q).par.qm = 17 / 10 := QPConstEx.parT_qm
  rw [hqm] at hr
  have h2 : (((QXFinal3.F3g Crec P q).par.a (j + 1) : ℕ) : ℝ) ≤ (grade (QXFinal3.F3g Crec P q) γ ω L j i : ℝ) := by
    exact_mod_cast hgr
  linarith

end QPLiveM
