import imbrie.QRLEFactsBox
import imbrie.QRLEFactsPad
import imbrie.QPRun

/-! # QRLEFactsBoxPad · `BoxArith` at `F3g` / `F3` -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX.RP QPRun

namespace QRLE

/-- Abstract form: schedule `aT`, box parameters `⟨12145, 210, _, _, 1⟩`, guard `216 aT`. -/
theorem boxArith_of_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) : BoxArith F γ := by
  have hpa := padArith_of_aT F γ ha hK hC hk0 hg
  intro b j m hm hj
  have hP := hpa j b.k (by omega)
  have hmono : ∀ {x y : ℕ}, x ≤ y → QPConstEx.aT x ≤ QPConstEx.aT y := fun h => aT_mono_pad h
  have hjm := hmono (show j ≤ j + 1 by omega)
  have hmm := hmono (show m ≤ j + 1 by omega)
  have hmm1 := hmono (show m + 1 ≤ j + 1 by omega)
  have hmj := hmono hm
  have hpB : ∀ n, padB F γ n = 12145 * QPConstEx.aT n + (reach F.bp (F.P γ) n + 210 * QPConstEx.aT n + 3) := by
    intro n; unfold padB; rw [ha, hK, hC]
  have hpB1 := hpB (j + 1)
  rw [hpB] at hP
  rw [hg] at hP
  have hrK : ∀ n, rK F γ b (n + 1) = padB F γ (b.k + 1) - padB F γ (n + 1) - QUGSep.gk F.par n := fun n => rfl
  rw [hrK]
  unfold rKm
  rw [hg, hK, ha]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have h1 := hmono (show 1 ≤ j + 1 by omega)
    have : rK F γ b 0 = padB F γ (b.k + 1) := rfl
    rw [this]
    omega
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hrK]
    rw [hg]
    have hr : ∀ n, reach F.bp (F.P γ) (n + 1) ≤ reach F.bp (F.P γ) (n + 2) := by
      intro n
      unfold reach
      rw [ha, hk0]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
    have hr2 : ∀ n, reach F.bp (F.P γ) (n + 2) =
        reach F.bp (F.P γ) (n + 1) + (210 + 12145 + 3) * QPConstEx.aT (n + 1) := by
      intro n
      unfold reach
      rw [ha, hk0, hC, hK, Finset.sum_Ico_succ_top (by omega)]
    have hrm : ∀ x y, 1 ≤ x → x ≤ y → reach F.bp (F.P γ) x ≤ reach F.bp (F.P γ) y := by
      intro x y hx hxy
      unfold reach
      rw [ha, hk0]
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hxy)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have e1 : reach F.bp (F.P γ) (j' + 1 + 1) =
        reach F.bp (F.P γ) (j' + 1) + (210 + 12145 + 3) * QPConstEx.aT (j' + 1) := hr2 j'
    have e2 := hrm (m' + 1) (j' + 1) (by omega) hm
    have e3 := hpB (m' + 1)
    have e4 := hmono (show m' + 1 ≤ j' + 1 + 1 by omega)
    have e5 := hmono (show j' + 1 ≤ j' + 1 + 1 by omega)
    have e6 := hmono (show m' + 1 + 1 ≤ j' + 1 + 1 by omega)
    omega

theorem boxArith_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    BoxArith (QXFinal3.F3g Crec P q) γ :=
  boxArith_of_aT _ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k)

end QRLE
