import imbrie.FullVolumeFamily
import imbrie.FullVolumeRotationRates

/-! # Scalar fees for the exact inverse and its field response -/

noncomputable section
open Filter

namespace ImbrieModel.Multiscale.FullVolume
open LogPower FiniteOrder

/-- The true rejection floor is twice the floor used by the short inverse. -/
def nearFloor (t : ℝ) (j : ℕ) : ℝ := fullGap t j/2

theorem nearFloor_pos (t : ℝ) (j : ℕ) : 0 < nearFloor t j :=
  div_pos (Real.exp_pos _) (by norm_num)

theorem twice_nearFloor (t : ℝ) (j : ℕ) : 2*nearFloor t j = fullGap t j := by
  unfold nearFloor
  ring

theorem div_nearFloor (c t : ℝ) (j : ℕ) :
    c/nearFloor t j = (2*c)*Real.exp (fullGapExponent t j) := by
  unfold nearFloor fullGap
  rw [Real.exp_neg,div_div_eq_mul_div,div_inv_eq_mul]
  ring

private theorem pow_two_le_exp (j : ℕ) : (2:ℝ)^j ≤ Real.exp (j:ℝ) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  refine (pow_le_pow_left₀ (by norm_num) h j).trans_eq ?_
  rw [← Real.exp_nat_mul,mul_one]

theorem allowance_lower (t : ℝ) (j : ℕ) : Real.exp (-t/8) ≤ allowance t j := by
  unfold allowance
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^j) (Real.exp_pos (-t/8)).le

theorem allowance_succ (t : ℝ) (j : ℕ) : allowance t (j+1) = 2*allowance t j := by
  unfold allowance
  rw [pow_succ']
  ring

theorem allowance_le_exp_sixteenth {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) {j : ℕ} (hj : j ≤ fullDepth t) :
    allowance t j ≤ Real.exp (-t/16) := by
  have cold := full_t_lower ht
  have t0 : 0 ≤ t := by linarith only [cold]
  have fit : (j:ℝ) ≤ Real.sqrt t/10000000 := (Nat.cast_le.mpr hj).trans (fullDepth_le t)
  have prod := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
  have depth : (j:ℝ) ≤ t/16 := by nlinarith only [fit,prod,Real.sq_sqrt t0,cold]
  have b := mul_le_mul_of_nonneg_right ((pow_two_le_exp j).trans (Real.exp_le_exp.mpr depth))
    (Real.exp_pos (-t/8)).le
  refine b.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem allowance_le_sixth {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) {j : ℕ} (hj : j ≤ fullDepth t) :
    allowance t j ≤ 1/6 := by
  have cold := full_t_lower ht
  apply (allowance_le_exp_sixteenth ht hj).trans
  rw [show -t/16 = -(t/16) by ring,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6)
  linarith only [Real.add_one_le_exp (t/16),cold]

theorem allowance_room {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) {j : ℕ} (hj : j ≤ fullDepth t) :
    Real.exp (-fullExponent t j) ≤ allowance t j ∧ allowance t j ≤ 1/2 := by
  refine ⟨(Real.exp_le_exp.mpr (by linarith only [fullExponent_ge_t ht j,full_t_lower ht])).trans
    (allowance_lower t j), (allowance_le_sixth ht hj).trans (by norm_num)⟩

private theorem middle_loss {t : ℝ} (j : ℕ) :
    fullWeight t j-fullMiddleWeight t j = fullWeightLoss t/2 := by
  unfold fullMiddleWeight
  ring

/-- A bound on the absolute weighted mass of all long diagonal terms
meeting a source support of width at most the epoch window. -/
def inverseFarMass (t : ℝ) (j : ℕ) : ℝ :=
  (fullWindow t j:ℝ) * Real.exp (-(fullWeight t j-fullMiddleWeight t j)*(fullCutRadius t j:ℝ)) *
    allowance t j

theorem inverseFarMass_pos {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) : 0 < inverseFarMass t j := by
  have w : 0 < fullWindow t j :=
    Nat.lt_of_lt_of_le ((full_schedule_room ht hj).cutPositive) (full_schedule_room ht hj).cutWindow
  have wpos : 0 < (fullWindow t j:ℝ) := by exact_mod_cast w
  unfold inverseFarMass allowance
  positivity

theorem inverse_far_small {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) :
    2*inverseFarMass t j*(18/nearFloor t j) ≤ 1/2 := by
  let F := fullGapExponent t j
  let W : ℝ := fullWindow t j
  have fees := full_schedule_room ht hj
  have cold : 144 ≤ F := by linarith only [fees.gapLarge,full_t_lower ht]
  have pow : Real.exp (-(fullWeightLoss t/2)*(fullCutRadius t j:ℝ)) ≤ Real.exp (-4*F) := by
    simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg fees.inverseTail)
  have mass : inverseFarMass t j ≤ W*Real.exp (-4*F) := by
    unfold inverseFarMass
    rw [middle_loss]
    have b1 : allowance t j ≤ 1 := (allowance_room ht hj).2.trans (by norm_num)
    simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left
      pow (show 0 ≤ W from Nat.cast_nonneg _))
      b1 (by unfold allowance; positivity) (by positivity)
  have bound : W ≤ Real.exp F := by
    linarith only [fees.windowUpper,Real.add_one_le_exp F]
  have factor : (72:ℝ) ≤ Real.exp F := by linarith only [Real.add_one_le_exp F,cold]
  have g18 : 18/nearFloor t j = 36*Real.exp F := by rw [div_nearFloor]; norm_num; rfl
  rw [g18]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass (by norm_num))
    (by positivity)).trans ?_
  calc
    _ = 72*W*Real.exp (-4*F)*Real.exp F := by ring
    _ ≤ Real.exp F*Real.exp F*Real.exp (-4*F)*Real.exp F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul factor bound (show 0 ≤ W from Nat.cast_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (-F) := by simp only [← Real.exp_add]; congr 1; ring
    _ ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
      linarith only [Real.add_one_le_exp F,cold]

theorem middle_collar_price {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) :
    Real.exp (2*fullMiddleWeight t j*(fullCutRadius t j:ℝ)) ≤ Real.exp (fullExponent t j/50) := by
  have δ : 0 ≤ fullWeightLoss t := by linarith only [fullWeightLoss_lower ht,ht]
  have order : fullMiddleWeight t j ≤ fullWeight t j := by unfold fullMiddleWeight; linarith only [δ]
  apply Real.exp_le_exp.mpr
  have rent := mul_le_mul_of_nonneg_right order (Nat.cast_nonneg (α:=ℝ) (fullCutRadius t j))
  linarith only [rent,(full_schedule_room ht hj).collarCut]

/-- All active flip cores contribute a single weighted nominal generator
bound, using the near collar and the small long-diagonal series. -/
theorem inverse_nominal_price {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) {d : ℕ} (dd : d ≤ fullWindow t j) :
    (((2*max (fullCutRadius t j) d+1:ℕ):ℝ))*
      Real.exp (2*fullMiddleWeight t j*(fullCutRadius t j:ℝ))*
      (8/nearFloor t j)*(2*Real.exp (-fullExponent t j)) ≤ fullGeneratorMass t j := by
  let A := fullExponent t j
  let F := fullGapExponent t j
  have fees := full_schedule_room ht hj
  have large := fullExponent_ge_t ht j
  have cold := full_t_lower ht
  have center : (((2*max (fullCutRadius t j) d+1:ℕ):ℝ)) ≤ Real.exp (A/100) := by
    have fit : ((max (fullCutRadius t j) d:ℕ):ℝ) ≤ (fullWindow t j:ℝ) :=
      Nat.cast_le.mpr (max_le fees.cutWindow dd)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    linarith only [fit,fees.windowUpper,fees.gapSmall,Real.add_one_le_exp (A/100),large,cold]
  have h8 : 8/nearFloor t j = 16*Real.exp F := by rw [div_nearFloor]; norm_num; rfl
  have c32 : (32:ℝ) ≤ Real.exp (A/100) := by linarith only [Real.add_one_le_exp (A/100),large,cold]
  rw [h8]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul center (middle_collar_price ht hj) (by positivity)
      (Real.exp_pos _).le) (by positivity)) (by positivity)).trans ?_
  change Real.exp (A/100)*Real.exp (A/50)*(16*Real.exp F)*(2*Real.exp (-A)) ≤ Real.exp (-(7/8)*A)
  calc
    _ = 32*(Real.exp (A/100)*Real.exp (A/50)*Real.exp F*Real.exp (-A)) := by ring
    _ ≤ Real.exp (A/100)*(Real.exp (A/100)*Real.exp (A/50)*Real.exp F*Real.exp (-A)) :=
      mul_le_mul_of_nonneg_right c32 (by positivity)
    _ ≤ _ := by
      simp only [← Real.exp_add,Real.exp_le_exp]
      linarith only [fees.gapSmall,large,cold]

theorem inverse_far_small_for_pass {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) :
    2*(4/fullGap t j)*(fullWindow t j:ℝ)*
      Real.exp (-(fullWeight t j-fullMiddleWeight t j)*(fullCutRadius t j:ℝ))*
      allowance t j ≤ 1/2 := by
  have g0 := nearFloor_pos t j
  have bound : 4/fullGap t j ≤ 18/nearFloor t j := by
    rw [← twice_nearFloor]
    calc
      _ = 2/nearFloor t j := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) g0.le
  have a0 := (inverseFarMass_pos ht hj).le
  have step := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*inverseFarMass t j by positivity)
  refine le_trans ?_ ((step.trans (inverse_far_small ht hj)))
  unfold inverseFarMass
  ring_nf
  rfl

theorem inverse_nominal_price_for_pass {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    {j : ℕ} (hj : j ≤ fullDepth t) {d : ℕ} (dd : d ≤ fullWindow t j) :
    (((2*max (fullCutRadius t j) d+1:ℕ):ℝ))*
      Real.exp (2*fullMiddleWeight t j*(fullCutRadius t j:ℝ))*
      (8/fullGap t j)*(2*Real.exp (-fullExponent t j)) ≤ fullGeneratorMass t j := by
  have g0 := nearFloor_pos t j
  have bound : 8/fullGap t j ≤ 8/nearFloor t j := by
    rw [← twice_nearFloor]
    exact div_le_div_of_nonneg_left (by norm_num) g0 (by linarith only [g0])
  refine le_trans ?_ (inverse_nominal_price ht hj dd)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (by positivity)

end ImbrieModel.Multiscale.FullVolume
