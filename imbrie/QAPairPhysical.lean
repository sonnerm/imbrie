import imbrie.QAPairColumn
import imbrie.QAJetBase
import imbrie.QAJetBudget
import imbrie.QAJetConstant
import imbrie.QAJetPhysical

/-! # Uniform estimates for a single coordinate at the physical coupling -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.SB
open ImbrieModel.Birth.Stage (Numerics)

namespace QAPair
variable {P : PX.Params} {n : Numerics} {o : ℤ} (A : Move (QUJetPref.setup P n o))

theorem small_budget {ε c : ℝ} (he : 0 < ε) (hu : ε ≤ 1/64)
    (hc : c ≤ 98) (hB : I1YInvR.Dpre P ≤ (ε ^ 2)⁻¹)
    (hq : base (QUJetPref.setup P n o) ≤ ε ^ 159) :
    budget A (I1YInvR.Dpre P) c ≤ ε ^ 155 := by
  let T := QUJetPref.setup P n o
  have h0 := zero_le_one.trans (I1YInvR.Dpre_one_le P)
  obtain ⟨hr, ht⟩ := QAJet.small_ratio he (hu.trans (by norm_num)) hq h0 hB
  have hk := A.kp
  have hp : 0 ≤ base T * I1YInvR.Dpre P := by unfold base T; positivity
  have hb : (1 - base T * I1YInvR.Dpre P)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  have h1 : 2 * ((m T)⁻¹ * (K T)⁻¹ * c) ≤ 3 := by
    have hm : 0 < m T := A.mp
    unfold K
    field_simp
    linarith
  calc
    _ ≤ 3 * ε ^ 157 * 2 := mul_le_mul (mul_le_mul h1 hr hp (by norm_num)) hb
      (inv_nonneg.mpr (by linarith)) (by positivity)
    _ = ε ^ 155 * (6 * ε ^ 2) := by ring
    _ ≤ ε ^ 155 := mul_le_of_le_one_right (by positivity) (by linarith [pow_le_pow_left₀ he.le hu 2])

theorem physical (hK : SB.K P = 39)
    (hγ : |P.γ| = n.ε ^ 162)
    (hε : 0 < n.ε) (he : n.ε ≤ n.ε ^ n.κpre)
    (hpre : n.ε ≤ (n.τ0 / (8 * Prefix.Inventory.growth 1 ^ 40)) ^ 2) :
    Bounds A 2 n.ε 159 (QAJet.prefixSec n.ε) := by
  obtain ⟨hu, ht8, hg⟩ := QAJet.regime hε (show 0 < n.τ0 from A.τ0) A.τ1 growth_one_ge hpre
  have hB := QAJet.dpre_le P hK hε hg
  let T := QUJetPref.setup P n o
  have hm : 0 < m T := A.mp
  have hm8 : 8 * n.ε ^ 2 ≤ m T := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul ht8 he hε.le A.τ0.le
  have hg' : base T ≤ n.ε ^ 159 := by
    change 2 * |P.γ| * (75 / m T) ≤ _
    rw [hγ, ← mul_div_assoc, div_le_iff₀ hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm8 (pow_nonneg hε.le 159))
    have hh := mul_le_mul_of_nonneg_right hu (pow_nonneg hε.le 161)
    have h161 : 0 ≤ n.ε ^ 161 := pow_nonneg hε.le 161
    calc 2 * n.ε ^ 162 * 75 = 150 * (n.ε * n.ε ^ 161) := by ring
      _ ≤ 8 * n.ε ^ 161 := by linarith
      _ = n.ε ^ 159 * (8 * n.ε ^ 2) := by ring
  have ht := (QAJet.small_ratio hε (hu.trans (by norm_num)) hg'
    (zero_le_one.trans (I1YInvR.Dpre_one_le P)) hB).2
  have h1 : ∀ c : ℝ, c ≤ 98 → (m T)⁻¹ * (K T)⁻¹ * c ≤ 2 := by
    intro c hc
    unfold K
    field_simp
    linarith
  have h2 := small_budget A hε hu (by norm_num : (1:ℝ) ≤ 98) hB hg'
  refine ⟨by norm_num, hε, h1 1 (by norm_num), h1 98 le_rfl, ?_,
    ht.trans_lt (by norm_num), h2, h2, small_budget A hε hu le_rfl hB hg'⟩
  rw [show (159:ℝ) = ((159:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hg'

end QAPair
