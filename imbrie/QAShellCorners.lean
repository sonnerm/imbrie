import imbrie.QAShellKernel
import imbrie.PZT2g
import imbrie.QPS2Shell

/-! # The six physical shell formulas as moving Schur multipliers -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel.Birth.Stage PX PZ QPS2

namespace QAShell
variable {L : ℕ} (χ : Cutoff) (δ : ℝ) (X : PX.State L) (i : X.ord.idx)

theorem ad_base :
    Ad χ δ X i .base =
      antisym (s0 (χ.fδ δ) (gVal X i 0 0)
        (Weak.goff X i)) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.base, PV.Frame.phi, Transfer.pull_ofScalar_lift, gap_enc,
    s0, Matrix.of_apply]

theorem ad_oneL (l : ℕ) (j : X.aIdx) :
    Ad χ δ X i (.oneL l j) =
      antisym (s1 (χ.fδ δ) (gVal X i (l+1) 0) (gVal X i l 0)
        (dMul (deVal X i j l 0) (Weak.goff X i))) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.oneL, Transfer.pull_ofScalar_lift, eI_enc, gap_enc,
    s1, dMul, Matrix.of_apply]
  push_cast
  ring

theorem ad_oneR (r : ℕ) (j : X.aIdx) :
    Ad χ δ X i (.oneR r j) =
      antisym (s1 (χ.fδ δ) (gVal X i 0 (r+1)) (gVal X i 0 r)
        (dMul (dbVal X i j 0 r) (Weak.goff X i))) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.oneR, Transfer.pull_ofScalar_lift, bI_enc, gap_enc,
    s1, dMul, Matrix.of_apply]
  push_cast
  ring

theorem ad_mixD (l r : ℕ) (j : X.aIdx) :
    Ad χ δ X i (.mixD l r j) =
      antisym (s1 (χ.fδ δ) (gVal X i (l+1) (r+1)) (gVal X i (l+1) r)
        (dMul (ddVal X i j l r) (Weak.goff X i))) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.mixD, Transfer.pull_ofScalar_lift, dI_enc, gap_enc,
    s1, dMul, Matrix.of_apply]
  push_cast
  ring

theorem ad_mixBC (l r : ℕ) (j k : X.aIdx) :
    Ad χ δ X i (.mixBC l r j k) =
      antisym (s2 (χ.fδ δ) (gVal X i (l+1) (r+1)) (gVal X i l r) (gVal X i l (r+1))
        (dMul (dbVal X i j l r) (dMul (dcVal X i k l r) (Weak.goff X i)))) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.mixBC, Transfer.pull_ofScalar_lift, bI_enc, cI_enc, gap_enc,
    s2, dMul, Matrix.of_apply]
  push_cast
  ring

theorem ad_mixBE (l r : ℕ) (j k : X.aIdx) :
    Ad χ δ X i (.mixBE l r j k) =
      antisym (s2 (χ.fδ δ) (gVal X i (l+1) r) (gVal X i (l+1) (r+1)) (gVal X i l r)
        (dMul (dbVal X i j l r) (dMul (deVal X i k l r) (Weak.goff X i)))) := by
  unfold Ad
  congr 1
  ext u v
  simp only [ShellIx.pv, PV.Frame.mixBE, Transfer.pull_ofScalar_lift, bI_enc, eI_enc, gap_enc,
    s2, dMul, Matrix.of_apply]
  push_cast
  ring

end QAShell
