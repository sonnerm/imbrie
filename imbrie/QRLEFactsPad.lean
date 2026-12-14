import imbrie.QRLEFactsR
import imbrie.QPRun

/-! # QRLEFactsPad · `PadArith` at `F3g` / `F3` -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX.RP QPRun

namespace QRLE

theorem aT_mono_pad : Monotone QPConstEx.aT := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp [QPConstEx.aT_zero, QPConstEx.aT_one]
  | succ n => rw [QPConstEx.aT_succ_succ]; omega

/-- Abstract form: schedule `aT`, box parameters `⟨12145, 210, _, _, 1⟩`, guard `216 aT`. -/
theorem padArith_of_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) : PadArith F γ := by
  intro j k hjk
  unfold padB
  rw [ha, hK, hC, hg]
  have hr : reach F.bp (F.P γ) (j + 1 + 1) ≤ reach F.bp (F.P γ) (k + 1) := by
    unfold reach
    rw [ha, hk0]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
  have hr2 : reach F.bp (F.P γ) (j + 1 + 1) = reach F.bp (F.P γ) (j + 1) + (210 + 12145 + 3) * QPConstEx.aT (j + 1) := by
    unfold reach
    rw [ha, hk0, hC, hK, Finset.sum_Ico_succ_top (by omega)]
  have hm : QPConstEx.aT (j + 1) ≤ QPConstEx.aT (k + 1) := aT_mono_pad (by omega)
  have := Nat.mul_le_mul_left 210 hm
  have := Nat.mul_le_mul_left 12145 hm
  omega

theorem padArith_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    PadArith (QXFinal3.F3g Crec P q) γ :=
  padArith_of_aT _ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k)

theorem padArith_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    PadArith (QXFinal3.F3 P q) γ :=
  padArith_of_aT _ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k)

end QRLE
