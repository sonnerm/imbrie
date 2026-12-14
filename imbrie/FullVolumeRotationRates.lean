import imbrie.FullVolumeScheduleRoom

/-! # Lie correction and observable transport prices for one rotation -/

noncomputable section
open Filter

namespace ImbrieModel.Multiscale.LogPower

def fullMiddleWeight (t : ℝ) (j : ℕ) : ℝ := fullWeight t j-fullWeightLoss t/2

def fullGeneratorMass (t : ℝ) (j : ℕ) : ℝ := Real.exp (-(7/8)*fullExponent t j)

def fullLieRatio (t : ℝ) (j : ℕ) : ℝ :=
  4*Real.exp 1*fullGeneratorMass t j/(fullMiddleWeight t j-fullWeight t (j+1))

structure FullRotationRoom (t : ℝ) (j : ℕ) : Prop where
  middle : fullMiddleWeight t j ≤ fullWeight t j
  warm : 2 ≤ fullWeight t (j+1)
  loss : fullWeight t (j+1) < fullMiddleWeight t j
  slots : 2*fullGeneratorMass t j ≤ 1/(((2:ℕ)^(j+2):ℕ)+1:ℝ)
  ratio : fullLieRatio t j ≤ Real.exp (-(3/4)*fullExponent t j)
  half : fullLieRatio t j < 1
  price : Real.exp (-(fullWeight t j-fullWeight t (j+1))*fullWindow t j)*
      Real.exp (-fullExponent t j) +
    (Real.exp (-fullExponent t j)+2*(2*Real.exp (-fullExponent t j)))*fullLieRatio t j/
      (1-fullLieRatio t j) ≤ Real.exp (-fullExponent t (j+1))

theorem full_rotation_room {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) {j : ℕ}
    (hj : j < fullDepth t) : FullRotationRoom t j := by
  let A := fullExponent t j
  let δ := fullWeightLoss t
  let v := fullMiddleWeight t j
  let p := fullGeneratorMass t j
  let q := fullLieRatio t j
  have h := full_schedule_room ht hj.le
  have tPos := Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])
  have tBig : 10000000*Real.sqrt t ≤ t := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t),Real.sq_sqrt tPos.le]
  have tLarge : 100000000000000 ≤ t := by linarith only [ht,tBig]
  have large : t ≤ A := by
    change t ≤ fullExponent t j
    linarith only [h.gapLarge,h.gapSmall,tPos.le]
  have dcold : 2 ≤ δ := by linarith only [fullWeightLoss_lower ht,ht]
  have low : 2 ≤ fullWeight t (j+1) := by
    have b := (fullWeight_bounds tPos.le (Nat.succ_le_of_lt hj)).1
    rw [fullWeight0_eq] at b
    linarith only [b,tLarge]
  have vEq : v-fullWeight t (j+1) = δ/2 := by
    dsimp only [v,fullMiddleWeight,δ]
    rw [fullWeight_succ]
    ring
  have qEq : q = 4*Real.exp 1*p/(δ/2) := by
    change 4*Real.exp 1*p/(v-fullWeight t (j+1)) = _
    rw [vEq]
  have p0 : 0 < p := Real.exp_pos _
  have q0 : 0 ≤ q := by rw [qEq]; positivity
  have qBound : q ≤ Real.exp (-(3/4)*A) := by
    rw [qEq]
    refine (div_le_self (by positivity) (by linarith only [dcold])).trans ?_
    have c : (4:ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4:ℝ)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (Real.exp_pos 1).le) p0.le).trans ?_
    change Real.exp 4*Real.exp 1*Real.exp (-(7/8)*A) ≤ _
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [large,tLarge]
  have qhalf : q ≤ 1/2 := by
    refine qBound.trans ?_
    rw [show -(3/4:ℝ)*A = -((3/4)*A) by ring,Real.exp_neg]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    linarith only [Real.add_one_le_exp ((3/4)*A),large,tLarge]
  have transport : 2*p ≤ 1/(((2:ℕ)^(j+2):ℕ)+1:ℝ) := by
    let n : ℝ := (2:ℝ)^(j+2)
    have n1 : 1 ≤ n := one_le_pow₀ (by norm_num)
    have n0 : 0 ≤ n := zero_le_one.trans n1
    have jfit : (j:ℝ) ≤ Real.sqrt t/10000000 := (Nat.cast_le.mpr hj.le).trans (fullDepth_le t)
    have cap : (j:ℝ)+3 ≤ A/4 := by
      linarith only [jfit,tBig,large,tLarge]
    have ln2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have ncap : 2*n ≤ Real.exp ((j:ℝ)+3) := by
      have hLn := mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg (α:=ℝ) (j+3))
      dsimp only [n]
      rw [← pow_succ',← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast at *
      linarith only [hLn]
    have two : (2:ℝ) ≤ Real.exp (5*A/8) := by
      linarith only [Real.add_one_le_exp (5*A/8),large,tLarge]
    have ps : 2*p ≤ Real.exp (-A/4) := by
      refine (mul_le_mul_of_nonneg_right two p0.le).trans ?_
      change Real.exp (5*A/8)*Real.exp (-(7/8)*A) ≤ _
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    push_cast
    change 2*p ≤ 1/(n+1)
    apply (le_div_iff₀ (by positivity)).mpr
    have b : n+1 ≤ Real.exp (A/4) :=
      (show n+1 ≤ 2*n by linarith only [n1]).trans (ncap.trans (Real.exp_le_exp.mpr cap))
    refine (mul_le_mul ps b (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show -A/4+A/4 = 0 by ring,Real.exp_zero]
  have transportCut : Real.exp (-(fullWeight t j-fullWeight t (j+1))*fullWindow t j)*
      Real.exp (-A) ≤ Real.exp (-(7/4)*A) := by
    rw [← Real.exp_add,Real.exp_le_exp,fullWeight_succ]
    have cut := h.windowTail
    change 16*A ≤ δ*(fullWindow t j:ℝ) at cut
    change -(fullWeight t j-(fullWeight t j-δ))*fullWindow t j + -A ≤ _
    nlinarith only [cut,large,tLarge]
  have cor : (Real.exp (-A)+2*(2*Real.exp (-A)))*q/(1-q) ≤ 10*Real.exp (-(7/4)*A) := by
    have den : 0 < 1-q := by linarith only [qhalf]
    have qratio : q/(1-q) ≤ 2*q := by
      apply (div_le_iff₀ den).mpr
      have c := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1-q) by linarith only [qhalf]) q0
      nlinarith only [c]
    calc
      _ = (5*Real.exp (-A))*(q/(1-q)) := by ring
      _ ≤ (5*Real.exp (-A))*(2*Real.exp (-(3/4)*A)) :=
        mul_le_mul_of_nonneg_left (qratio.trans (mul_le_mul_of_nonneg_left qBound (by norm_num))) (by positivity)
      _ = 10*Real.exp (-(7/4)*A) := by
        rw [show (5:ℝ)*Real.exp (-A)*(2*Real.exp (-(3/4)*A)) =
          10*(Real.exp (-A)*Real.exp (-(3/4)*A)) by ring,← Real.exp_add]
        congr 2
        ring
  have addPrice : 11*Real.exp (-(7/4)*A) ≤ Real.exp (-fullExponent t (j+1)) := by
    have bill : (11:ℝ) ≤ Real.exp (A/4) := by
      linarith only [Real.add_one_le_exp (A/4),large,tLarge]
    refine (mul_le_mul_of_nonneg_right bill (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,fullExponent_succ,Real.exp_le_exp]
    change A/4 + -(7/4)*A ≤ -((3/2)*A)
    linarith
  refine ⟨?_,low,?_,transport,qBound,(lt_of_le_of_lt qhalf (by norm_num)),?_⟩
  · change fullWeight t j-δ/2 ≤ fullWeight t j
    linarith only [dcold]
  · change fullWeight t (j+1) < v
    linarith only [vEq,dcold]
  · exact (add_le_add transportCut cor).trans ((show Real.exp (-(7/4)*A)+10*Real.exp (-(7/4)*A) =
      11*Real.exp (-(7/4)*A) by ring) ▸ addPrice)

theorem eventually_full_rotation_room : ∀ᶠ t : ℝ in atTop, ∀ j < fullDepth t, FullRotationRoom t j := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (10000000:ℝ)] with t ht
  exact fun _ hj => full_rotation_room ht hj

end ImbrieModel.Multiscale.LogPower
