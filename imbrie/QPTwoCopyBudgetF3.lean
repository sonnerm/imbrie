import imbrie.QPTwoCopyBudget
import imbrie.QUConst

/-! Actual existing F3 cuts absorb the fixed-witness c3 contribution, including cap factor two.
Only new proofs are supplied; all upstream definitions and hypotheses remain unchanged. -/


noncomputable section

namespace TwoCopyBudget

/-- The real-variable implication of the original CI and prefix cuts. The exponent 200000
is exactly kappaT inverse. No extra small-epsilon hypothesis is introduced. -/
theorem third_moment_component_arithmetic_margin {D ε τ y c : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hτ : 0 < τ)
    (hy0 : 0 ≤ y) (hyτ : y ≤ τ) (hy44 : y ≤ 1 / 44)
    (hCI : D ^ 4 * ε ≤ 1) (hpre : ε ≤ y ^ (200000 : ℕ))
    (hc0 : 0 ≤ c) (hc : c ≤ (10 : ℝ) ^ 20) :
    (128 * D) * (16 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ) ≤ (95367431640625 : ℝ) / 344447997405470724710912 := by
  have hy1 : y ≤ 1 := hy44.trans (by norm_num)
  have hε96 : ε ≤ y ^ (96 : ℕ) :=
    hpre.trans (pow_le_pow_of_le_one hy0 hy1 (by norm_num : 96 ≤ 200000))
  have hroot : ε ^ (1 / 4 : ℝ) ≤ y ^ (24 : ℕ) := by
    have h := Real.rpow_le_rpow hε.le hε96 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have he : (y ^ (96 : ℕ)) ^ (1 / 4 : ℝ) = y ^ (24 : ℕ) := by
      rw [← Real.rpow_natCast y 96, ← Real.rpow_mul hy0]
      norm_num [Real.rpow_natCast]
    exact h.trans_eq he
  have hroot4 : (ε ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ε := by
    rw [← Real.rpow_mul_natCast hε.le]
    norm_num
  have hroot2 : ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) = ε ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hε]
    norm_num
  have hDr : D * ε ^ (1 / 4 : ℝ) ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (by positivity : 0 ≤ D * ε ^ (1 / 4 : ℝ))
      (by norm_num : (4 : ℕ) ≠ 0)).mp
    rw [mul_pow, hroot4]
    exact hCI
  have hy24 : y ^ (24 : ℕ) ≤ τ ^ (4 : ℕ) * (1 / 44 : ℝ) ^ (20 : ℕ) := by
    calc
      y ^ (24 : ℕ) = y ^ (4 : ℕ) * y ^ (20 : ℕ) := by ring
      _ ≤ τ ^ (4 : ℕ) * (1 / 44 : ℝ) ^ (20 : ℕ) :=
        mul_le_mul (pow_le_pow_left₀ hy0 hyτ 4) (pow_le_pow_left₀ hy0 hy44 20)
          (pow_nonneg hy0 20) (pow_nonneg hτ.le 4)
  have hf : (τ⁻¹) ^ 4 * ε ^ (1 / 4 : ℝ) ≤ (1 / 44 : ℝ) ^ (20 : ℕ) := by
    calc
      _ ≤ (τ⁻¹) ^ 4 * (τ ^ (4 : ℕ) * (1 / 44 : ℝ) ^ (20 : ℕ)) :=
        mul_le_mul_of_nonneg_left (hroot.trans hy24) (by positivity)
      _ = (1 / 44 : ℝ) ^ (20 : ℕ) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_mul]
  calc
    (128 * D) * (16 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ) =
        (D * ε ^ (1 / 4 : ℝ)) *
          (2048 * c * ((τ⁻¹) ^ 4 * ε ^ (1 / 4 : ℝ))) := by
      rw [← hroot2]
      ring
    _ ≤ 1 * (2048 * (10 : ℝ) ^ 20 * (1 / 44 : ℝ) ^ (20 : ℕ)) := by gcongr
    _ = (95367431640625 : ℝ) / 344447997405470724710912 := by norm_num

theorem third_moment_component_arithmetic {D ε τ y c : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hτ : 0 < τ)
    (hy0 : 0 ≤ y) (hyτ : y ≤ τ) (hy44 : y ≤ 1 / 44)
    (hCI : D ^ 4 * ε ≤ 1) (hpre : ε ≤ y ^ (200000 : ℕ))
    (hc0 : 0 ≤ c) (hc : c ≤ (10 : ℝ) ^ 20) :
    (128 * D) * (16 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ) ≤ 1 :=
  (third_moment_component_arithmetic_margin hD hε hτ hy0 hyτ hy44 hCI hpre hc0 hc).trans (by norm_num)

/-- The same fixed-cut arithmetic includes the actual cap factor two. -/
theorem third_moment_capped_component_arithmetic {D ε τ y c : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) (hτ : 0 < τ)
    (hy0 : 0 ≤ y) (hyτ : y ≤ τ) (hy44 : y ≤ 1 / 44)
    (hCI : D ^ 4 * ε ≤ 1) (hpre : ε ≤ y ^ (200000 : ℕ))
    (hc0 : 0 ≤ c) (hc : c ≤ (10 : ℝ) ^ 20) :
    (128 * D) * (32 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ) ≤ 1 := by
  have h := third_moment_component_arithmetic_margin hD hε hτ hy0 hyτ hy44 hCI hpre hc0 hc
  calc
    (128 * D) * (32 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ) =
        2 * ((128 * D) * (16 * c) * (τ⁻¹) ^ 4 * ε ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * ((95367431640625 : ℝ) / 344447997405470724710912) :=
      mul_le_mul_of_nonneg_left h zero_le_two
    _ ≤ 1 := by norm_num

#print axioms third_moment_component_arithmetic_margin
#print axioms third_moment_component_arithmetic
#print axioms third_moment_capped_component_arithmetic
end TwoCopyBudget


noncomputable section
open scoped NNReal

namespace TwoCopyBudget
open ImbrieModel ImbrieModel.Birth.Stage QPRun QPConstEx QXFinal QXFinal3 QPConstExCI

/-- The prefix cutoff already present in F3 is below tau/11. -/
theorem y26_le_tau_div (ρ0 : ℝ≥0) : y26 ρ0 ≤ τT ρ0 / 11 := by
  unfold y26 E26 τT
  rw [div_div]
  have hden : 4 * ((ρ0 : ℝ) + 1) * 11 = 44 * ((ρ0 : ℝ) + 1) := by ring
  rw [hden]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
  have hN : (0 : ℝ) ≤ (QPPre.Npre 40 : ℝ) := Nat.cast_nonneg _
  have hρ := ρ0.2
  nlinarith

theorem y26_le_tau (ρ0 : ℝ≥0) : y26 ρ0 ≤ τT ρ0 := by
  have hτ := τT_pos ρ0
  have h := y26_le_tau_div ρ0
  linarith

theorem y26_le_one_div_44 (ρ0 : ℝ≥0) : y26 ρ0 ≤ 1 / 44 := by
  have h := y26_le_tau_div ρ0
  have hτ := τT_le ρ0
  linarith

/-- Exact conversion of the existing real-power cutoff, without changing its exponent. -/
theorem e26_eq_nat_power (ρ0 : ℝ≥0) : e26 ρ0 = y26 ρ0 ^ (200000 : ℕ) := by
  unfold e26 κT
  norm_num [Real.rpow_natCast]

/-- The newly needed third-moment contribution fits the unchanged F3 range.
This is one concrete contribution, not a theorem about the complete unresolved CF expression. -/
theorem third_moment_component_f3_margin (P : DisorderLaw) (q : QXFinal3.Par)
    (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    (128 * DsT) * (16 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
      (epsOf γ) ^ (1 / 2 : ℝ) ≤ (95367431640625 : ℝ) / 344447997405470724710912 := by
  have hε : 0 < epsOf γ := epsOf_pos hγ.1
  have hcut : epsOf γ < min (e26 P.densityBound) (εX3 P q) :=
    eps_lt_x (FX_pos (εX3_pos P q hS)) hγ
  have hpre : epsOf γ ≤ y26 P.densityBound ^ (200000 : ℕ) := by
    rw [← e26_eq_nat_power]
    exact hcut.le.trans (min_le_left _ _)
  have hCI : epsOf γ ≤ 1 / CnormT := by
    have hc : epsOf γ ≤ εCI q.S QPCI.Reg.CremX :=
      (hcut.le.trans (min_le_right _ _)).trans (εX3_le_CI P q)
    exact hc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hDε : DsT ^ 4 * epsOf γ ≤ 1 := by
    have he : epsOf γ * CnormT ≤ 1 := (le_div_iff₀ CnormT_pos).mp hCI
    calc
      DsT ^ 4 * epsOf γ ≤ CnormT * epsOf γ :=
        mul_le_mul_of_nonneg_right CnormT_ge_D.2 hε.le
      _ ≤ 1 := by nlinarith
  exact third_moment_component_arithmetic_margin (by linarith [one_le_DsT]) hε
    (τT_pos P.densityBound) (y26_pos P.densityBound).le
    (y26_le_tau P.densityBound) (y26_le_one_div_44 P.densityBound)
    hDε hpre (PZ.c3_nonneg Cutoff.witness) PZ.c3_witness_le

theorem third_moment_component_f3 (P : DisorderLaw) (q : QXFinal3.Par)
    (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    (128 * DsT) * (16 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
      (epsOf γ) ^ (1 / 2 : ℝ) ≤ 1 :=
  (third_moment_component_f3_margin P q hS hγ).trans (by norm_num)

/-- Includes the actual completed-cap factor two, still only this c3 component. -/
theorem third_moment_capped_component_f3 (P : DisorderLaw) (q : QXFinal3.Par)
    (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    (128 * DsT) * (32 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
      (epsOf γ) ^ (1 / 2 : ℝ) ≤ 1 := by
  have h := third_moment_component_f3_margin P q hS hγ
  calc
    (128 * DsT) * (32 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
        (epsOf γ) ^ (1 / 2 : ℝ) =
      2 * ((128 * DsT) * (16 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
        (epsOf γ) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 2 * ((95367431640625 : ℝ) / 344447997405470724710912) :=
      mul_le_mul_of_nonneg_left h zero_le_two
    _ ≤ 1 := by norm_num

/-- Specialization to the frozen literal qStar, with no parameter side condition. -/
theorem third_moment_component_qStar (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3 P QUConst.qStar).InRange γ) :
    (128 * DsT) * (16 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
      (epsOf γ) ^ (1 / 2 : ℝ) ≤ 1 :=
  third_moment_component_f3 P QUConst.qStar (by norm_num [QUConst.qStar]) hγ

/-- Frozen literal qStar specialization including the actual cap factor two. -/
theorem third_moment_capped_component_qStar (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3 P QUConst.qStar).InRange γ) :
    (128 * DsT) * (32 * PZ.c3 Cutoff.witness) * ((τT P.densityBound)⁻¹) ^ 4 *
      (epsOf γ) ^ (1 / 2 : ℝ) ≤ 1 :=
  third_moment_capped_component_f3 P QUConst.qStar (by norm_num [QUConst.qStar]) hγ

#print axioms third_moment_component_f3_margin
#print axioms third_moment_component_f3
#print axioms third_moment_component_qStar
#print axioms third_moment_capped_component_f3
#print axioms third_moment_capped_component_qStar
end TwoCopyBudget
