import imbrie.FrozenEpochRunBounds
import imbrie.InstalledResponse

/-! # Scalar field-response budgets for the frozen rotation -/

noncomputable section
open MBL BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.FrozenEpoch

open LogCubedEpochRates

def generatorSlope (A μ : ℝ) (d R : ℕ) (θ r : ℝ) (j : ℕ) : ℝ :=
  Real.exp (2*μ*d)*((4/gapFloor A)*r+
    (4*(2+θ)/(gapFloor A)^2)*((2*(R:ℝ)+1)*mass A j))

def savedSlope (j : ℕ) (r : ℝ) := (3*(2:ℝ)^j-2)*r

theorem savedSlope_zero (r : ℝ) : savedSlope 0 r = r := by norm_num [savedSlope]

theorem savedSlope_succ (j : ℕ) (r : ℝ) : savedSlope (j+1) r = 2*savedSlope j r+2*r := by
  unfold savedSlope
  rw [pow_succ]
  ring

theorem savedSlope_nonneg (j : ℕ) {r : ℝ} (r0 : 0 ≤ r) : 0 ≤ savedSlope j r := by
  have h : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  exact mul_nonneg (by linarith only [h]) r0

theorem weight_drop (ν : ℝ) (j : ℕ) : weight ν j-weight ν (j+1) = 16 := by
  unfold weight
  push_cast
  ring

theorem errorWeight_drop (ν : ℝ) (j : ℕ) : errorWeight ν j-errorWeight ν (j+1) = 16 := by
  simpa only [errorWeight,sub_sub_sub_cancel_right] using weight_drop ν j

theorem generatorSlope_nonneg {A μ θ r : ℝ} (d R j : ℕ) (θ0 : 0 ≤ θ) (r0 : 0 ≤ r) :
    0 ≤ generatorSlope A μ d R θ r j := by
  unfold generatorSlope gapFloor mass
  positivity

theorem generatorSlope_le {A ν θ r : ℝ} {d R j : ℕ}
    (room : Room A ν d) (θ0 : 0 ≤ θ) (θ2 : θ ≤ 2) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (radius : 4+16*(2*(R:ℝ)+1) ≤ Real.exp (A/16)) :
    generatorSlope A (weight ν j) d R θ r j ≤ Real.exp (5*A/8) := by
  have e0 : 0 ≤ A := by linarith only [room.cold]
  have bigger : 1 ≤ Real.exp (A/2) := Real.one_le_exp (by linarith only [e0])
  have weight_le : weight ν j ≤ ν := by unfold weight; linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have collar : 2*weight ν j*(d:ℝ) ≤ A/16 := by
    nlinarith only [mul_le_mul_of_nonneg_right weight_le (Nat.cast_nonneg (α:=ℝ) d),room.collar]
  have inverse : 4/gapFloor A = 4*Real.exp (A/2) := by
    unfold gapFloor
    rw [show -A/2 = -(A/2) by ring,Real.exp_neg,div_inv_eq_mul]
  have square : (gapFloor A)^2 = Real.exp (-A) := by
    unfold gapFloor
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have source : (4*(2+θ)/(gapFloor A)^2)*((2*(R:ℝ)+1)*mass A j) ≤ 16*(2*(R:ℝ)+1) := by
    rw [square]
    have h := mul_le_mul
      (div_le_div_of_nonneg_right (show 4*(2+θ) ≤ (16:ℝ) by linarith only [θ2]) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (room.mass_le j) (show 0 ≤ 2*(R:ℝ)+1 by positivity))
      (by unfold mass; positivity) (by positivity : 0 ≤ 16/Real.exp (-A))
    refine h.trans_eq ?_
    field_simp
  have active : (4/gapFloor A)*r ≤ 4*Real.exp (A/2) := by
    rw [inverse]
    simpa using mul_le_mul_of_nonneg_left r1 (show 0 ≤ 4*Real.exp (A/2) by positivity)
  unfold generatorSlope
  calc
    _ ≤ Real.exp (A/16)*(4*Real.exp (A/2)+16*(2*(R:ℝ)+1)) :=
      mul_le_mul (Real.exp_le_exp.mpr collar) (add_le_add active source)
        (by unfold gapFloor mass; positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (A/16)*(Real.exp (A/16)*Real.exp (A/2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_left bigger (show 0 ≤ 16*(2*(R:ℝ)+1) by positivity)
      nlinarith only [h,mul_le_mul_of_nonneg_right radius (Real.exp_pos (A/2)).le]
    _ = Real.exp (5*A/8) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring

theorem error_le_bulk {A ν : ℝ} {d j : ℕ} (room : Room A ν d) (warm : 1024 ≤ ν)
    (depth : j ≤ rotations ν) : error A ν j ≤ 6*Real.exp (-A) := by
  have count : (j:ℝ) ≤ ν/64 :=
    (Nat.cast_le.mpr depth).trans (Nat.floor_le (by linarith only [warm]))
  have pow : (2:ℝ)^(j+1) ≤ Real.exp ((j:ℝ)+1) := by
    rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ)*1 by simp, Real.exp_nat_mul]
    simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) (j+1)
  have ex : (j:ℝ)+1 +(-ν*A/256) ≤ -A := by
    have h := mul_le_mul_of_nonneg_right warm
      (show 0 ≤ A/256-1/64 by linarith only [room.cold])
    nlinarith only [h,count,room.cold]
  unfold error discard
  calc
    _ ≤ Real.exp ((j:ℝ)+1)*Real.exp (-ν*A/256) := by
      refine (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans pow) (by positivity)).trans ?_
      have h : Real.exp (-ν*A/256)/2 ≤ Real.exp (-ν*A/256) := by
        linarith only [Real.exp_pos (-ν*A/256)]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (-A) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr ex
    _ ≤ _ := by linarith only [Real.exp_pos (-A)]

theorem correction_response_price {A ν G r : ℝ} {d j : ℕ} (room : Room A ν d)
    (later : j+1 ≤ rotations ν) (G0 : 0 ≤ G) (Gmax : G ≤ Real.exp (5*A/8))
    (_r0 : 0 ≤ r) (r1 : r ≤ 1) :
    let a := generatorMass A j
    let b := 6*Real.exp (-A)
    let q := 4*Real.exp 1*a/(weight ν j-weight ν (j+1))
    FiniteOrder.correctionSlope q b b (G/a) (((j:ℝ)*r+2*j*r)+r) (2*r) ≤ Real.exp (-A/8) := by
  intro a b q
  have a0 : 0 < a := Real.exp_pos _
  have b0 : 0 ≤ b := by positivity
  have q0 : 0 ≤ q := by dsimp [q]; rw [weight_drop]; positivity
  have qa : q ≤ a := by
    dsimp only [q]
    rw [weight_drop,div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 4*Real.exp 1 ≤ 16 by linarith only [Real.exp_one_lt_d9]) a0.le]
  obtain ⟨_,_,_,_,_,_,half,_,_,_,_⟩ := room.step_prices later
  have half' : q ≤ 1/2 := by
    simpa only [q,weight_drop] using (show 4*Real.exp 1*a/16 ≤ 1/2 by
      simpa only [a,errorWeight_drop] using half)
  have den : 0 < 1-q := by linarith only [half']
  have ratio₁ : q/(1-q) ≤ 2*a := by
    apply (div_le_iff₀ den).mpr
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-q) by linarith only [half']) a0.le
    nlinarith only [qa,h]
  have ratio₂ : q/(1-q)^2 ≤ 4*a := by
    apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ)/4 ≤ (1-q)^2 by
      nlinarith only [half',sq_nonneg (q-1/2)]) a0.le
    nlinarith only [qa,h]
  have gpart : (G/a*(b+2*b))*(4*a) = 72*G*Real.exp (-A) := by
    dsimp only [b]
    field_simp [a0.ne']
    ring
  have a_le : a ≤ Real.exp (-3*A/8) := by
    apply Real.exp_le_exp.mpr
    change -(3/8+(j:ℝ)/8)*A ≤ -3*A/8
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (show 0 ≤ A by linarith only [room.cold])]
  have hpart : ((((j:ℝ)*r+2*j*r)+r)+2*(2*r))*q/(1-q) ≤ (2*(3*(j:ℝ)+5))*Real.exp (-3*A/8) := by
    rw [show ((((j:ℝ)*r+2*j*r)+r)+2*(2*r)) = (3*(j:ℝ)+5)*r by ring,mul_div_assoc]
    have hr : (3*(j:ℝ)+5)*r ≤ 3*(j:ℝ)+5 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left r1 (show 0 ≤ 3*(j:ℝ)+5 by positivity))
    refine (mul_le_mul hr (ratio₁.trans (mul_le_mul_of_nonneg_left a_le (by norm_num)))
        (by positivity) (by positivity)).trans_eq ?_
    ring
  have count : (j:ℝ) ≤ A/64 := by
    have h := (Nat.cast_le.mpr (Nat.le_of_succ_le later)).trans
      (Nat.floor_le (show 0 ≤ ν/64 by linarith only [room.warm]) : (rotations ν:ℝ) ≤ ν/64)
    linarith only [h,room.count]
  have prefactor : 72+2*(3*(j:ℝ)+5) ≤ Real.exp (A/4) := by
    have h := Real.add_one_le_exp (A/8)
    have h' : (A/8+1)^2 ≤ (Real.exp (A/8))^2 :=
      pow_le_pow_left₀ (by linarith only [room.cold]) h 2
    simp only [pow_two] at h'
    rw [← Real.exp_add,show A/8+A/8=A/4 by ring] at h'
    apply le_trans _ h'
    nlinarith only [count,room.cold,sq_nonneg (A/8-36)]
  unfold FiniteOrder.correctionSlope
  calc
    _ ≤ 72*G*Real.exp (-A)+(2*(3*(j:ℝ)+5))*Real.exp (-3*A/8) := by
      exact add_le_add ((mul_le_mul_of_nonneg_left ratio₂ (by positivity)).trans_eq gpart) hpart
    _ ≤ (72+2*(3*(j:ℝ)+5))*Real.exp (-3*A/8) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Gmax (show (0:ℝ) ≤ 72 by norm_num)) (Real.exp_pos (-A)).le
      simp only [mul_assoc] at h
      rw [← Real.exp_add,show 5*A/8+-A = -3*A/8 by ring] at h
      have left : 72*G*Real.exp (-A) ≤ 72*Real.exp (-3*A/8) := by
        simpa only [mul_assoc] using h
      calc
        _ ≤ 72*Real.exp (-3*A/8)+2*(3*(j:ℝ)+5)*Real.exp (-3*A/8) :=
          add_le_add left le_rfl
        _ = _ := by ring
    _ ≤ Real.exp (-A/8) := by
      refine (mul_le_mul_of_nonneg_right prefactor (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

theorem handoff_response_price {ν r : ℝ} (ν0 : 0 ≤ ν) (r0 : 0 ≤ r) :
    r+savedSlope (rotations ν) r ≤ 3*Real.exp (ν/64)*r := by
  have pow : (2:ℝ)^(rotations ν) ≤ Real.exp (ν/64) := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
      (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) (rotations ν)
    rw [← Real.exp_nat_mul,mul_one] at h
    exact h.trans (Real.exp_le_exp.mpr (Nat.floor_le (by positivity)))
  unfold savedSlope
  nlinarith only [mul_le_mul_of_nonneg_right pow r0,r0]

end ImbrieModel.Multiscale.FrozenEpoch
