import imbrie.QPCBox
import imbrie.QPConstExCut
import imbrie.QXFinal

/-! # QPCBoxEx · package CBOX at CONST's family (T\*)

Log: `QP_CBOX_log.md`. The two constant conditions of `QPCBox` at T\* (`q_- = 17/10`, `q_+ = 19/10`,
`G = 216`, `C_inv = 210`, `K_cmp = 12145`):

* (R1) `(4/3)(3·19/10 + 24 + 216/(17/10)) = 209.01… ≤ 210` (`r1_c`; tight);
* the seed condition `210 + 2·12358/(7/10) + 2 = 35520.57… ≤ 144978` (`seed_c`).

Hence, on the range of `FTc ρ0 εx` (so also of CONST's `FP ρ0 = FTc ρ0 (e26 ρ0)`): FIN's
`QXFinal.CtxAll` (`ctxAll_fin`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPCBoxEx

open QPConstEx

/-- (R1) at T\*. -/
theorem r1_c (ρ0 : ℝ≥0) (εx : ℝ) :
    4 / 3 * (3 * (FTc ρ0 εx).par.qp + 24 + (FTc ρ0 εx).par.G / (FTc ρ0 εx).par.qm) ≤
      ((FTc ρ0 εx).bp.Cinv : ℝ) := by
  show 4 / 3 * (3 * (19 / 10 : ℝ) + 24 + 216 / (17 / 10)) ≤ ((210 : ℕ) : ℝ)
  norm_num

/-- The seed condition at T\*, `C_seed = 144978`. -/
theorem seed_c (ρ0 : ℝ≥0) (εx : ℝ) :
    ((FTc ρ0 εx).bp.Cinv : ℝ) +
        2 * (((FTc ρ0 εx).bp.Cinv + (FTc ρ0 εx).bp.Kcmp + 3 : ℕ) : ℝ) / ((FTc ρ0 εx).par.qm - 1) +
        2 ≤ ((144978 : ℕ) : ℝ) := by
  show ((210 : ℕ) : ℝ) + 2 * ((210 + 12145 + 3 : ℕ) : ℝ) / ((17 / 10 : ℝ) - 1) + 2 ≤
    ((144978 : ℕ) : ℝ)
  norm_num

/-- **FIN's `CtxAll`** on the range of CONST's family. -/
theorem ctxAll_fin (ρ0 : ℝ≥0) {εx γ : ℝ} (hγ : (FTc ρ0 εx).InRange γ) :
    QXFinal.CtxAll (FTc ρ0 εx) γ :=
  QPCBox.ctxAll (legal_inRange_c ρ0 hγ) (r1_c ρ0 εx)

end QPCBoxEx
