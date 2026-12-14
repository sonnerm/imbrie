import imbrie.PRCodeCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Geometric ranges for the PR code count. -/

noncomputable section
namespace ImbrieModel.CD

open Real

/-- Numerical ranges for leaves, placements and birth labels. -/
def bounds (C α : ℝ) : PR.Bounds where
  Lb := fun W => ⌈exp (C * W)⌉₊ + 1
  Pb := fun u v => ⌈exp (C * ((min u v : ℕ) : ℝ) ^ α)⌉₊ + 1
  Bb := fun W => ⌈exp (C * (W : ℝ) ^ α)⌉₊ + 1
  Ks := fun W => ⌈C * (W : ℝ) ^ α⌉₊ + 1

lemma bounds_Ks_mono {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) :
    Monotone (bounds C α).Ks := by
  intro a b hab
  simp only [bounds]
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow (Nat.cast_nonneg a) _ hα
  exact_mod_cast hab

lemma bounds_Bb_mono {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) :
    Monotone (bounds C α).Bb := by
  intro a b hab
  simp only [bounds]
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow (Nat.cast_nonneg a) _ hα
  exact_mod_cast hab

lemma exp_three_ge_five : (7 : ℝ) ≤ exp 3 := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have h2 : (4 : ℝ) ≤ exp 2 := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ exp 1 * exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  have h3 : exp 3 = exp 1 * exp 2 := by rw [← Real.exp_add]; norm_num
  rw [h3]
  calc (7 : ℝ) ≤ 2 * 4 := by norm_num
    _ ≤ exp 1 * exp 2 := mul_le_mul (by linarith) h2 (by norm_num) (Real.exp_pos 1).le

lemma ceil_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    2 * ((⌈exp x⌉₊ + 1 : ℕ) : ℝ) + 1 ≤ exp (x + 3) := by
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ exp x by positivity)).le
  have he : 1 ≤ exp x := Real.one_le_exp hx
  have h5 := mul_le_mul_of_nonneg_left exp_three_ge_five (Real.exp_pos x).le
  rw [Real.exp_add]
  push_cast
  linarith

lemma ceil_linear_bound {x : ℝ} (hx : 0 ≤ x) :
    ((⌈x⌉₊ + 1 + 1 : ℕ) : ℝ) ≤ x + 3 := by
  have hc := (Nat.ceil_lt_add_one hx).le
  push_cast
  linarith

lemma rpow_one_le {α : ℝ} (hα : 0 ≤ α) {W : ℕ} (hW : 1 ≤ W) :
    (1 : ℝ) ≤ (W : ℝ) ^ α := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hw hα

lemma birth_price {C α : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α) {W : ℕ} (hW : 1 ≤ W) :
    (2 * ((bounds C α).Bb W : ℝ) + 1) ^ ((bounds C α).Ks W + 1) ≤
      exp ((C + 3)^2 * ((W : ℝ) ^ α)^2) := by
  let t : ℝ := (W : ℝ) ^ α
  have ht : 1 ≤ t := rpow_one_le hα hW
  have hb : 2 * ((bounds C α).Bb W : ℝ) + 1 ≤ exp ((C + 3) * t) := by
    calc _ ≤ exp (C * t + 3) := ceil_exp_bound (by positivity)
      _ ≤ _ := by apply exp_le_exp.mpr; linarith
  have hk : (((bounds C α).Ks W + 1 : ℕ) : ℝ) ≤ (C + 3) * t := by
    have h := ceil_linear_bound (x := C * t) (by positivity)
    change ((⌈C * t⌉₊ + 1 + 1 : ℕ) : ℝ) ≤ (C + 3) * t
    linarith
  calc _ ≤ exp ((C + 3) * t) ^ ((bounds C α).Ks W + 1) := by
        gcongr
    _ = exp (((bounds C α).Ks W + 1 : ℕ) * ((C + 3) * t)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      calc (((bounds C α).Ks W + 1 : ℕ) : ℝ) * ((C + 3) * t)
          ≤ ((C + 3) * t) * ((C + 3) * t) :=
            mul_le_mul_of_nonneg_right hk (show 0 ≤ (C + 3) * t by positivity)
        _ = (C + 3)^2 * t^2 := by ring

lemma rpow_sq {α : ℝ} {W : ℕ} (hW : 1 ≤ W) :
    ((W : ℝ) ^ α)^2 = (W : ℝ) ^ (2 * α) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  rw [pow_two, ← Real.rpow_add hw]
  congr 1
  ring

lemma node_price {C α : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * ((bounds C α).Pb a b : ℝ) + 1) *
      (2 * ((bounds C α).Bb (min a b) : ℝ) + 1) ^ ((bounds C α).Ks (min a b) + 1) ≤
      exp (((C + 3)^2 + C + 3) * (1 + ((min a b : ℕ) : ℝ) ^ (2 * α))) := by
  let w := min a b
  have hw : 1 ≤ w := le_min ha hb
  let t : ℝ := (w : ℝ) ^ α
  have ht : 1 ≤ t := rpow_one_le hα hw
  have hp : 2 * ((bounds C α).Pb a b : ℝ) + 1 ≤ exp ((C + 3) * t) := by
    calc _ ≤ exp (C * t + 3) := ceil_exp_bound (by positivity)
      _ ≤ _ := by apply exp_le_exp.mpr; linarith
  have hb' := birth_price hC hα hw
  change (2 * ((bounds C α).Bb w : ℝ) + 1) ^ ((bounds C α).Ks w + 1) ≤
    exp ((C + 3)^2 * t^2) at hb'
  calc _ ≤ exp ((C + 3) * t) * exp ((C + 3)^2 * t^2) := by gcongr
    _ = exp ((C + 3) * t + (C + 3)^2 * t^2) := by rw [Real.exp_add]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      change (C + 3) * t + (C + 3)^2 * t^2 ≤
        ((C + 3)^2 + C + 3) * (1 + (w : ℝ) ^ (2 * α))
      rw [← rpow_sq hw]
      have ht2 : t ≤ t^2 := by simpa [sq] using le_mul_of_one_le_right (by linarith) ht
      have hp' := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ C + 3 by linarith)
      have hp'' : 0 ≤ (C + 3)^2 + C + 3 := by positivity
      linarith

end ImbrieModel.CD
