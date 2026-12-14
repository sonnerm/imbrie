import imbrie.FullVolumeScalarFees

/-! # Source-response closure for the full epoch schedule -/

noncomputable section

namespace ImbrieModel.Multiscale.FullVolume
open LogPower FiniteOrder

/-- The response of the exact inverse grows by at most an eighth of the
epoch exponent, including the absolute cost of the pivot neighborhood. -/
theorem inverse_response_price {t η ξ : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) {R : ℕ}
    (centers : (2*(R:ℝ)+1) ≤ Real.exp (fullExponent t j/16))
    (η0 : 0 ≤ η) (ξ0 : 0 ≤ ξ) (diag : η+ξ ≤ 4) :
    (2*Real.exp (2*fullMiddleWeight t j*(fullCutRadius t j:ℝ))*(18/nearFloor t j))*
      (2*allowance t j+(4*(18/nearFloor t j)*(η+ξ))*((2*(R:ℝ)+1)*(2*Real.exp (-fullExponent t j)))) ≤
        Real.exp (fullExponent t j/8) := by
  let A := fullExponent t j
  let F := fullGapExponent t j
  let v := fullMiddleWeight t j
  let r : ℝ := fullCutRadius t j
  let b := allowance t j
  let n : ℝ := 2*(R:ℝ)+1
  let G := nearFloor t j
  have g0 : 0 < G := nearFloor_pos t j
  have n0 : 0 ≤ n := by dsimp [n]; positivity
  have cold := full_t_lower ht
  have large : t ≤ A := fullExponent_ge_t ht j
  have Fsmall : F ≤ A/4096 := fullGapExponent_le t j
  have grow (c : ℝ) (hc : c ≤ 576) : c ≤ Real.exp (A/100) := by
    linarith only [Real.add_one_le_exp (A/100),hc,cold,large]
  have g18 : 18/G = 36*Real.exp F := by
    change 18/nearFloor t j = _
    rw [div_nearFloor]
    norm_num [F]
  have c0 : 0 ≤ 2*Real.exp (2*v*r)*(18/G) := by positivity
  have cBound : 2*Real.exp (2*v*r)*(18/G) ≤ Real.exp (A/16) := by
    rw [g18,show 2*Real.exp (2*v*r)*(36*Real.exp F) = 72*(Real.exp (2*v*r)*Real.exp F) by ring]
    refine (mul_le_mul (grow 72 (by norm_num))
      (mul_le_mul_of_nonneg_right (middle_collar_price ht hj) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [Fsmall,large,cold]
  have d0 : 0 ≤ 4*(18/G)*(η+ξ) := by positivity
  have dBound : 4*(18/G)*(η+ξ) ≤ Real.exp (A/64) := by
    rw [g18]
    refine (mul_le_mul_of_nonneg_left diag (by positivity : 0 ≤ 4*(36*Real.exp F))).trans ?_
    rw [show 4*(36*Real.exp F)*4=576*Real.exp F by ring]
    refine (mul_le_mul_of_nonneg_right (grow 576 le_rfl) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [Fsmall,large,cold]
  have main : (2:ℝ)*Real.exp (-A) ≤ Real.exp (-A/2) := by
    have two : (2:ℝ) ≤ Real.exp (A/2) := by linarith only [Real.add_one_le_exp (A/2),large,cold]
    refine (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have far : (4*(18/G)*(η+ξ))*(n*(2*Real.exp (-A))) ≤ 1 := by
    refine (mul_le_mul dBound (mul_le_mul centers main (by positivity) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    linarith only [large,cold]
  have b1 : b ≤ 1/2 := (allowance_room ht hj).2
  have total : 2*b+(4*(18/G)*(η+ξ))*(n*(2*Real.exp (-A))) ≤ 2 := by linarith only [b1,far]
  have two : (2:ℝ) ≤ Real.exp (A/16) := by linarith only [Real.add_one_le_exp (A/16),large,cold]
  change (2*Real.exp (2*v*r)*(18/G))*(2*b+(4*(18/G)*(η+ξ))*(n*(2*Real.exp (-A)))) ≤ _
  refine (mul_le_mul cBound (total.trans two) (by dsimp [b,allowance]; positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

/-- The response of the Lie correction fits within one incoming source
allowance, even using the nominal bound for the generator secant. -/
theorem full_correction_slope_price {t G : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j < fullDepth t) (_G0 : 0 ≤ G) (Gmax : G ≤ Real.exp (fullExponent t j/8)) :
    correctionSlope (fullLieRatio t j) (Real.exp (-fullExponent t j)) (2*Real.exp (-fullExponent t j))
      (G/fullGeneratorMass t j) (allowance t j) (2*allowance t j) ≤ allowance t j := by
  let A := fullExponent t j
  let p := fullGeneratorMass t j
  let q := fullLieRatio t j
  let b := allowance t j
  have large : t ≤ A := fullExponent_ge_t ht j
  have cold := full_t_lower ht
  have q0 : 0 ≤ q := by
    unfold q fullLieRatio
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le)
      (Real.exp_pos (-(7/8)*A)).le) (sub_nonneg.mpr (full_rotation_room ht hj).loss.le)
  have p0 : 0 < p := Real.exp_pos _
  have b0 : 0 ≤ b := by unfold b allowance; positivity
  have qexp : q ≤ Real.exp (-(3/4)*A) := (full_rotation_room ht hj).ratio
  have qhalf : q ≤ 1/2 := by
    apply qexp.trans
    rw [show -(3/4:ℝ)*A = -((3/4)*A) by ring,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    linarith only [Real.add_one_le_exp ((3/4)*A),large,cold]
  have den : 0 < 1-q := by linarith only [qhalf]
  have recip : q/(1-q) ≤ 2*q := by
    apply (div_le_iff₀ den).mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1-q) by linarith only [qhalf]) q0
    nlinarith only [h]
  have recipSq : q/(1-q)^2 ≤ 4*q := by
    apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show (1/2:ℝ) ≤ 1-q by linarith only [qhalf]) 2
    have r := mul_le_mul_of_nonneg_right h q0
    nlinarith only [r]
  have relative : G/p ≤ Real.exp A := by
    refine (div_le_div_of_nonneg_right Gmax p0.le).trans_eq ?_
    change Real.exp (A/8)/Real.exp (-(7/8)*A) = _
    rw [← Real.exp_sub]
    congr 1
    ring
  have gmass : (G/p)*(Real.exp (-A)+2*(2*Real.exp (-A))) ≤ 5 := by
    refine (mul_le_mul_of_nonneg_right relative (by positivity)).trans_eq ?_
    rw [show Real.exp A*(Real.exp (-A)+2*(2*Real.exp (-A))) =
      5*(Real.exp A*Real.exp (-A)) by ring,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have bmass : b+2*(2*b) ≤ 5/2 := by
    linarith only [(allowance_room ht hj.le).2]
  have first := mul_le_mul gmass recipSq (by positivity) (by norm_num : (0:ℝ)≤5)
  have next : (b+2*(2*b))*q/(1-q) ≤ 5*q := by
    rw [mul_div_assoc]
    exact (mul_le_mul bmass recip (by positivity) (by norm_num)).trans_eq (by ring)
  have sum : correctionSlope q (Real.exp (-A)) (2*Real.exp (-A)) (G/p) b (2*b) ≤ 25*q := by
    unfold correctionSlope
    nlinarith only [first,next]
  refine sum.trans ((mul_le_mul_of_nonneg_left qexp (by norm_num)).trans ?_)
  have c25 : (25:ℝ) ≤ Real.exp (A/8) := by linarith only [Real.add_one_le_exp (A/8),large,cold]
  refine (mul_le_mul_of_nonneg_right c25 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith only [large,cold])).trans (allowance_lower t j)

end ImbrieModel.Multiscale.FullVolume
