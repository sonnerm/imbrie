import imbrie.QAGaugeInventory
import imbrie.QPConstExCI
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # Physical-constant bounds for the raw cost recursion

On a guard of tag p, the number of pass states to consider is at most
p, the guard has at most 216 p sites, and all grades counted by the
scalar recursion are below 2 p. The fourth-power cut in Cnorm absorbs
the resulting growth, leaving one power of inverse ε per tag.
-/

set_option autoImplicit false
noncomputable section
open ImbrieModel PX

namespace QAGauge
open QPConstEx QPConstExCI QXFinal3

def rawFactor (C : ℝ) : ℝ := 648 + 864 * C

theorem raw_cost_bound {L : ℕ} {V : Finset (Fin L)} {C D ε : ℝ} {k p : ℕ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hε : 0 < ε) (hsmall : 8 * D ^ 2 * ε ≤ 1)
    (hk : k ≤ p) (hV : V.card ≤ 216 * p) :
    (k : ℝ) * (3 * (V.card : ℝ) + 2 * cohort V (2*p) C D) ≤
      rawFactor C * ε ^ (-(1 * (p : ℝ))) := by
  have hbase : 8 * D ^ 2 ≤ ε⁻¹ := by rw [← one_div,le_div_iff₀ hε]; exact hsmall
  have h2 : (p : ℝ) ≤ 2 ^ p := by
    have hp : (p : ℝ) + 1 ≤ 2 ^ p := by exact_mod_cast I1G1Aux.succ_le_two_pow p
    linarith
  have hk' : (k : ℝ) ≤ 2 ^ p := (Nat.cast_le.2 hk).trans h2
  have hv : (V.card : ℝ) ≤ 216 * (2 ^ p) :=
    (show (V.card : ℝ) ≤ 216 * p by exact_mod_cast hV).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h1 : 1 ≤ (2 : ℝ) ^ p * D ^ (2*p) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hD)
  have hc : 3 * (V.card : ℝ) ≤ 3 * (216 * (2 : ℝ) ^ p) * (2 ^ p * D ^ (2*p)) :=
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) h1)
  unfold cohort
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ p * (3 * (216 * (2 : ℝ) ^ p) * (2 ^ p * D ^ (2*p)) +
          2 * ((216 * 2 ^ p) * (2 * 2 ^ p) * (C * D ^ (2*p)))) := by
      refine mul_le_mul hk' (add_le_add hc ?_) (by positivity) (by positivity)
      gcongr
    _ = rawFactor C * (8 * D ^ 2) ^ p := by
      rw [mul_pow,show (8 : ℝ) = 2 ^ 3 by norm_num,← pow_mul,← pow_mul]
      unfold rawFactor
      ring
    _ ≤ rawFactor C * (ε⁻¹) ^ p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase _) (by unfold rawFactor; positivity)
    _ = _ := by rw [one_mul,Real.rpow_neg hε.le,Real.rpow_natCast,inv_pow]

variable {Crec : QRPC.ConstRec}

theorem raw_small (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) :
    8 * (32 * DsT) ^ 2 * ((F3g Crec P q).P γ).ε ≤ 1 := by
  let ε := epsOf γ
  have hε : 0 < ε := epsOf_pos hγ.1
  have hεb : ε ≤ εb P.densityBound := (eps_of_inRange (QXFinal.inRange_T hγ)).2.le
  have hs : ε ≤ 1 / 10 ^ 12 :=
    hεb.trans ((εb_le_δT _).trans (δT_le_θT.trans θT_le_small))
  have hx : ε ≤ εX3g Crec P q :=
    (eps_lt_x (QXFinal.FX_pos (εX3g_pos P q hS)) hγ).le.trans (min_le_right _ _)
  have hN : ε ≤ 1 / CnormT := hx.trans ((εX3g_le_CI P q).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have he : DsT ^ 4 * ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right CnormT_ge_D.2 hε.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ CnormT_pos).1 hN
  change 8 * (32 * DsT) ^ 2 * ε ≤ 1
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num)
  calc
    _ = 67108864 * ((DsT ^ 4 * ε) * ε) := by ring
    _ ≤ 67108864 * (1 * (1 / 10 ^ 12)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul he hs hε.le zero_le_one) (by norm_num)
    _ ≤ _ := by norm_num

theorem dprev_bound (P : DisorderLaw) (q : Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (k : ℕ) :
    ((F3g Crec P q).P γ).Dprev k ≤ DsT := by
  have h := QXFinal.legal_X P.densityBound hγ
  refine (Params.Dprev_le_star θT KT h.valid h.small_θ h.compat k).trans_eq ?_
  change Real.exp ((PT (epsOf γ)).Cinvt * (PT (epsOf γ)).Λ) = _
  rw [PT_Λ]
  rfl

end QAGauge
