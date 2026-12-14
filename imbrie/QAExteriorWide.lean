import imbrie.QRLEFactsBox
import imbrie.QRLEFactsPad

/-! # Extra space for atom bookings, following QRLEFactsBoxPad -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX.RP QRLE

namespace QAExterior

/-- Fit two guard lengths and the support of an assigned atom into the pass box. -/
def Wide (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∀ (b : PX.FH.BirthRec) (j m : ℕ), m ≤ j → j + 1 ≤ b.k →
    rK F γ b (j + 1) + 2 * (3 * QUGSep.gk F.par j) ≤ rKm F γ b m

/-- Abstract form: schedule `aT`, box parameters `⟨12145, 210, _, _, 1⟩`, guard `216 aT`. -/
theorem wide_of_aT (F : QPRun.RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) : Wide F γ := by
  have hpa := padArith_of_aT F γ ha hK hC hk0 hg
  intro b j m hm hj
  have hP := hpa j b.k (by omega)
  have hmono : ∀ {x y : ℕ}, x ≤ y → QPConstEx.aT x ≤ QPConstEx.aT y := fun h => aT_mono_pad h
  have hmm1 := hmono (show m + 1 ≤ j + 1 by omega)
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
    have e7 : QPConstEx.aT (m' + 1) ≤ QPConstEx.aT (j' + 1) := aT_mono_pad hm
    have e6 := hmono (show m' + 1 + 1 ≤ j' + 1 + 1 by omega)
    omega

theorem wide_margin {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} (hba : Wide F γ) (b : PX.FH.BirthRec)
    (hh : 0 ≤ b.S.hi) (j : ℕ) (hj : j + 1 ≤ b.k) :
    QUGSep.Margin (KR F γ L b (j + 1)) (KmR F γ L b j) (3 * QUGSep.gk F.par j) := by
  intro x hx y hy1 hy2
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨-, hx1, hx2⟩ := hx
  have hxb := hx1 (j + 1) le_rfl
  have hyb : y ∈ ballS L b.S (rK F γ b (j + 1) + 2 * (3 * QUGSep.gk F.par j)) :=
    ballS_grow b.S hh hxb (by omega) (by omega)
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by omega, fun m hm => ?_, fun m hm => ?_⟩
  · refine ballS_mono b.S ?_ hyb
    have := hba b j m hm hj
    have h2 : rKm F γ b m ≤ rK F γ b m := by unfold rKm; omega
    omega
  · exact ballS_mono b.S (hba b j m hm hj) hyb

end QAExterior
