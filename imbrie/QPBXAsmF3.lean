import imbrie.QUWt
import imbrie.QPT2Cover

/-! # QPBXAsmF3 · grade floor `n ≥ 1` at capped shells of `F3` / `F3g`

Provides `grade_one_F3` and `grade_one_F3g` (`1 ≤ grade` at capped shells, from `QUWt.grade_ge_F3`
and `QUWt.grade_ge_F3g`). -/

set_option autoImplicit false

noncomputable section
open ImbrieModel PX QPT2Cover

namespace QPBXW3

variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- `n ≥ 1` at every capped shell of `F3`. -/
theorem grade_one_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        1 ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
  intro L ω j i _ hf
  have h := QUWt.grade_ge_F3 hγ hf.1 L j i
  have h' : (1 : ℝ) ≤ (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := le_trans (by norm_num) h
  exact_mod_cast h'

end QPBXW3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXW3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem grade_one_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        1 ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  intro L ω j i _ hf
  have h := QUWt.grade_ge_F3g hγ hf.1 L j i
  have h' : (1 : ℝ) ≤ (grade (QXFinal3.F3g Crec P q) γ ω L j i : ℝ) := le_trans (by norm_num) h
  exact_mod_cast h'

end QPBXW3
