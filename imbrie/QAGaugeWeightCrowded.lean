import imbrie.QAGaugeWeightDiscount
import imbrie.QAGaugeWindowLowFee

/-! # Crowded cutoff terms, including the second sample's off-diagonal reference -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel Birth.Stage

namespace QAGauge.Budget

variable {ε : ℝ} {n : ℕ} {χ : Cutoff} {D R w w' v a da r dr t : ℝ}

structure Coeff (χ : Cutoff) (D : ℝ) : Prop where
  cost : AHMultiplier.cost (AHMultiplier.residualBump χ) ≤ D
  motion : bumpPrice (AHMultiplier.residualBump χ) ≤ D
  inverse : PZ.c0 χ ≤ D

theorem Constants.coeff (hc : Constants ε) (h : QAShell.Tiny ε) (hs : ε ≤ QPConstEx.δT) (hn : 40 ≤ n) :
    Coeff Cutoff.witness (discount ε n) := by
  have he := h.pos
  have h1 : ε⁻¹ ≤ discount ε n := by
    refine le_trans ?_ (discount_big h hn)
    exact (le_mul_of_one_le_left (inv_pos.2 he).le (by norm_num : (1:ℝ) ≤ 10^24)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  have h2 : max (PZ.c0 Cutoff.witness) (bumpPrice (AHMultiplier.residualBump Cutoff.witness)) ≤ ε⁻¹ := by
    rw [←one_div,le_div_iff₀ he,mul_comm]
    exact hc
  refine ⟨le_trans ?_ h1, (le_max_right _ _).trans (h2.trans h1),(le_max_left _ _).trans (h2.trans h1)⟩
  have h3 : AHMultiplier.cost (AHMultiplier.residualBump Cutoff.witness)/16 ≤ QPConstEx.CresT := le_max_right _ _
  have h4 := Triangle.raw_factor_small he hs
  have h5 := mul_le_mul_of_nonneg_right h3 he.le
  unfold rawFactor at h4
  rw [←one_div,le_div_iff₀ he]
  linarith only [h4,h5,he]

theorem gap_price (hD : 1 ≤ D) (hw : QAShell.Width w w' R v) (hR : R ≤ D)
    (ha : 0 ≤ a) (hda : 0 ≤ da) (_hr : 0 ≤ r) (_hdr : 0 ≤ dr)
    (hu : r ≤ D) (h1 : a * dr ≤ da) (h2 : a * v ≤ da) :
    a * gapFee r dr w w' ≤ 2 * D^3 * da := by
  have h0 := zero_le_one.trans hD
  have hv := (abs_nonneg _).trans hw.move
  have h3 := (inv_pos.2 hw.right).le
  have h4 := hw.inv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans hw.one) hR 2) hv)
  have h5 := mul_le_mul h1 (hw.hi.trans hR) h3 hda
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul hu h4 (abs_nonneg _) h0) ha
  have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ D^3 by positivity)
  have h8 := mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide : (3:ℕ) ≠ 0)) hda
  rw [gapFee,abs_of_nonneg h3]
  linarith only [h5,h6,h7,h8]

theorem low_price (hD : 1 ≤ D) (hc : Coeff χ D) (hw : QAShell.Width w w' R v) (hR : R ≤ D)
    (ha : 0 ≤ a) (hda : 0 ≤ da) (hr : 0 ≤ r) (hdr : 0 ≤ dr) (ht : 0 ≤ t)
    (hu : r ≤ D) (ht' : t ≤ D) (h1 : a * dr ≤ da) (h2 : a * v ≤ da) (h3 : a * t ≤ 2 * da) :
    lowFee χ w w' a da r dr t ≤ 20 * D^4 * da := by
  have h0 := zero_le_one.trans hD
  have h4 := gap_price hD hw hR ha hda hr hdr hu h1 h2
  have h5 := mul_le_mul_of_nonneg_right (add_le_add hc.cost hD) (mul_nonneg zero_le_two hda)
  have h6 := mul_le_mul hc.motion h4
    (mul_nonneg ha (by unfold gapFee; positivity)) h0
  have h7 : (da + a) * t ≤ 3 * D * da := by
    linarith only [h3,mul_le_mul_of_nonneg_left ht' hda,mul_le_mul_of_nonneg_right hD hda]
  have h8 := mul_le_mul (mul_le_mul hc.inverse (hw.hi.trans hR) (inv_pos.2 hw.right).le h0)
    h7 (mul_nonneg (add_nonneg hda ha) ht) (mul_nonneg h0 h0)
  have h9 := mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide : (4:ℕ) ≠ 0)) hda
  have h10 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by decide : 3 ≤ 4)) hda
  unfold lowFee
  linarith only [h5,h6,h8,h9,h10]

end QAGauge.Budget
