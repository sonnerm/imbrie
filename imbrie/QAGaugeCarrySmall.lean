import imbrie.QPBXTCCresFin
import imbrie.QPConstExCI
import imbrie.QPConstExRule

/-! # Smallness of the space-time sum

The factor from the pending register is absorbed by the explicit
cutoff for the counting constants. This preserves the same exponent
margin as for the terminal positive readout.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPConstEx QPConstExCI
namespace QAGauge.Track

def Dcost := 4 * CresT * (32 * DsT)

theorem Dcost_one : 1 ≤ Dcost := by
  have hc := CresT_ge_two
  have hd := one_le_DsT
  unfold Dcost
  nlinarith

theorem Dcost_le {ε : ℝ} (hε : ε ≤ δT) : 4 * Dcost * ε ≤ 4 := by
  have hK := PX.SL.four_lt_KshS
  have hC : CresT ≤ MresT := QPBXTCCresFin.CresT_le
  have hM := CresT_ge_two
  have hD := one_le_DsT
  have hθ : θT ≤ 1 / (32 * PX.SL.KshS * MresT) := QPBXTCCresFin.θT_le_θc
  have hT : θT * (32 * PX.SL.KshS * MresT) ≤ 1 :=
    (le_div_iff₀ (by have : 0 < MresT := by linarith
                     positivity)).1 hθ
  have hd : 0 < Dcost := zero_lt_one.trans_le Dcost_one
  refine (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 4 * Dcost)).trans ?_
  have he : δT = θT * DsT⁻¹ := by unfold δT DsT; rw [Real.exp_neg]
  have hθ0 := θT_pos
  rw [Dcost,he]
  calc
    _ = 4 * (θT * (32 * 4 * CresT)) := by field_simp
    _ ≤ 4 * (θT * (32 * PX.SL.KshS * MresT)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) hC (by linarith) (by positivity)) hθ0.le) (by norm_num)
    _ ≤ 4 := by linarith

variable {ε us a : ℝ}

theorem cost_ratio (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^12)
    (hD : 4 * Dcost * ε ≤ 4) (ha : 0 ≤ a) (hus : a + 2 ≤ us) :
    4 * Dcost * ε ^ us ≤ 4 * ε ^ (a + 1) ∧ 4 * Dcost * ε ^ us ≤ 4 * ε := by
  have hε1 : ε ≤ 1 := by linarith
  have hd := Dcost_one
  have hq : 4 * Dcost * ε ^ us ≤ 4 * ε ^ (a + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hε hε1 hus
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * Dcost)).trans ?_
    rw [show a + 2 = 1 + (a + 1) by ring,Real.rpow_add hε,Real.rpow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hε.le _)
  exact ⟨hq,hq.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hε hε1
    (show 1 ≤ a + 1 by linarith)).trans_eq (Real.rpow_one _)) (by norm_num))⟩

end QAGauge.Track
