import imbrie.LogCubedEpochRates

/-! # Rounded one-rotation scales for the full volume cutoff -/

noncomputable section
open Filter

namespace ImbrieModel.Multiscale.LogPower

def fullDepth (t : ℝ) : ℕ := ⌊Real.sqrt t/10000000⌋₊

def fullExponent (t : ℝ) (j : ℕ) : ℝ :=
  (3/2)^j*LogCubedEpochRates.exponent 0 t

def fullWeight0 (t : ℝ) : ℝ := LogCubedEpochRates.initialWeight 0 t

def fullWeightLoss (t : ℝ) : ℝ := fullWeight0 t/(2*((fullDepth t:ℝ)+1))

def fullWeight (t : ℝ) (j : ℕ) : ℝ := fullWeight0 t-(j:ℝ)*fullWeightLoss t

def fullGapExponent (t : ℝ) (j : ℕ) : ℝ := fullExponent t j/(4096*((fullDepth t:ℝ)+1))

def fullGap (t : ℝ) (j : ℕ) : ℝ := Real.exp (-fullGapExponent t j)

def fullWindow (t : ℝ) (j : ℕ) : ℕ := ⌊fullGapExponent t j/32⌋₊

def fullCutRadius (t : ℝ) (j : ℕ) : ℕ := ⌊fullExponent t j/(100*fullWeight0 t)⌋₊

def fullCutoff (t : ℝ) : ℝ := Real.exp (fullExponent t (fullDepth t)/2)

theorem fullWeight0_eq (t : ℝ) : fullWeight0 t = t/1000000 := by
  unfold fullWeight0 LogCubedEpochRates.initialWeight LogCubedEpochRates.coefficients
  ring

theorem fullExponent_zero (t : ℝ) : fullExponent t 0 = t^2/4096000000 := by
  unfold fullExponent LogCubedEpochRates.exponent LogCubedEpochRates.coefficients
  ring

theorem fullExponent_succ (t : ℝ) (j : ℕ) :
    fullExponent t (j+1) = (3/2)*fullExponent t j := by
  unfold fullExponent
  rw [pow_succ]
  ring

theorem fullWeight_succ (t : ℝ) (j : ℕ) :
    fullWeight t (j+1) = fullWeight t j-fullWeightLoss t := by
  unfold fullWeight
  push_cast
  ring

theorem fullDepth_le (t : ℝ) : (fullDepth t:ℝ) ≤ Real.sqrt t/10000000 :=
  Nat.floor_le (by positivity)

theorem fullDepth_add_one_le {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) :
    (fullDepth t:ℝ)+1 ≤ Real.sqrt t/5000000 := by
  linarith only [fullDepth_le t,ht]

theorem fullDepth_lower {t : ℝ} (ht : 20000000 ≤ Real.sqrt t) :
    Real.sqrt t/20000000 ≤ (fullDepth t:ℝ) := by
  have h := Nat.lt_floor_add_one (Real.sqrt t/10000000)
  change Real.sqrt t/10000000 < (fullDepth t:ℝ)+1 at h
  linarith only [ht,h]

theorem fullExponent_mono (t : ℝ) : Monotone (fullExponent t) := by
  have base : 0 ≤ LogCubedEpochRates.exponent 0 t := by
    rw [← show fullExponent t 0 = LogCubedEpochRates.exponent 0 t by simp [fullExponent],fullExponent_zero]
    positivity
  intro i j ij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) ij) base

theorem fullWindow_mono (t : ℝ) : Monotone (fullWindow t) := by
  intro i j ij
  unfold fullWindow fullGapExponent
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (fullExponent_mono t ij) (by positivity)) (by norm_num))

theorem fullWeight_bounds {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ fullDepth t) :
    fullWeight0 t/2 ≤ fullWeight t j ∧ fullWeight t j ≤ fullWeight0 t := by
  have ν0 : 0 ≤ fullWeight0 t := by rw [fullWeight0_eq]; positivity
  have loss0 : 0 ≤ fullWeightLoss t := by unfold fullWeightLoss; positivity
  have h : (j:ℝ)*fullWeightLoss t ≤ fullWeight0 t/2 := by
    unfold fullWeightLoss
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have jD : (j:ℝ) ≤ (fullDepth t:ℝ)+1 := by exact_mod_cast Nat.le_succ_of_le hj
    have bound := mul_le_mul_of_nonneg_right jD ν0
    nlinarith only [bound]
  unfold fullWeight
  exact ⟨by linarith only [h],sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) loss0)⟩

private theorem fullRoot_sq {t : ℝ} (ht : 0 < Real.sqrt t) : Real.sqrt t^2 = t :=
  Real.sq_sqrt (Real.sqrt_pos.mp ht).le

theorem fullWeightLoss_lower {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) :
    (5/2)*Real.sqrt t ≤ fullWeightLoss t := by
  unfold fullWeightLoss
  rw [fullWeight0_eq]
  apply (le_div_iff₀ (by positivity)).mpr
  have bound := mul_le_mul_of_nonneg_left (fullDepth_add_one_le ht)
    (by positivity : 0 ≤ 5*Real.sqrt t)
  rw [show 5*Real.sqrt t*(Real.sqrt t/5000000) = Real.sqrt t^2/1000000 by ring,
    fullRoot_sq (by linarith only [ht])] at bound
  nlinarith only [bound]

theorem fullGapExponent_le (t : ℝ) (j : ℕ) :
    fullGapExponent t j ≤ fullExponent t j/4096 := by
  have H : 0 ≤ fullExponent t j := by
    have h := fullExponent_mono t (Nat.zero_le j)
    rw [fullExponent_zero] at h
    exact (by positivity : 0 ≤ t^2/4096000000).trans h
  unfold fullGapExponent
  rw [div_mul_eq_div_div]
  exact div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) (fullDepth t)])

private theorem floor_bounds {a : ℝ} (ha : 2 ≤ a) : a/2 ≤ (⌊a⌋₊:ℝ) ∧ (⌊a⌋₊:ℝ) ≤ a :=
  ⟨by linarith only [Nat.lt_floor_add_one a,ha],Nat.floor_le (by linarith only [ha])⟩

theorem fullGapExponent_lower {t : ℝ} (ht : 10000000 ≤ Real.sqrt t)
    (j : ℕ) : Real.sqrt t * t / 4096000 ≤ fullGapExponent t j := by
  have root0 := Real.sqrt_nonneg t
  have rootSq := fullRoot_sq (by linarith only [ht])
  have t0 := (Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])).le
  have base := fullExponent_mono t (Nat.zero_le j)
  rw [fullExponent_zero] at base
  unfold fullGapExponent
  apply (le_div_iff₀ (by positivity)).mpr
  have mul := mul_le_mul_of_nonneg_left (fullDepth_add_one_le ht)
    (by positivity : 0 ≤ Real.sqrt t*t/4096000*4096)
  have final : Real.sqrt t*t/4096000*4096*(Real.sqrt t/5000000) ≤ t^2/4096000000 := by
    rw [show Real.sqrt t*t/4096000*4096*(Real.sqrt t/5000000) =
      (Real.sqrt t)^2*t/5000000000 by ring,rootSq]
    nlinarith only [sq_nonneg t]
  exact (by simpa only [mul_assoc] using mul.trans final :
    Real.sqrt t*t/4096000*(4096*((fullDepth t:ℝ)+1)) ≤ t^2/4096000000).trans base

theorem fullWindow_bounds {t : ℝ} {j : ℕ} (hA : 64 ≤ fullGapExponent t j) :
    fullGapExponent t j/64 ≤ (fullWindow t j:ℝ) ∧ (fullWindow t j:ℝ) ≤ fullGapExponent t j/32 := by
  unfold fullWindow
  obtain ⟨low,high⟩ := floor_bounds (by linarith only [hA] : 2 ≤ fullGapExponent t j/32)
  exact ⟨by linarith only [low],high⟩

theorem fullCutRadius_bounds {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    fullExponent t j/(200*fullWeight0 t) ≤ (fullCutRadius t j:ℝ) ∧
      (fullCutRadius t j:ℝ) ≤ fullExponent t j/(100*fullWeight0 t) := by
  have tp := Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])
  have tBig := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
  have rootSq := fullRoot_sq (by linarith only [ht])
  have w0 : 0 < fullWeight0 t := by rw [fullWeight0_eq]; positivity
  have base := fullExponent_mono t (Nat.zero_le j)
  rw [fullExponent_zero] at base
  have cold : 2 ≤ fullExponent t j/(100*fullWeight0 t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [fullWeight0_eq]
    have t2 := mul_le_mul_of_nonneg_right (show 819200 ≤ t by nlinarith only [ht,tBig,rootSq]) tp.le
    nlinarith only [t2,base]
  obtain ⟨low,high⟩ := floor_bounds cold
  unfold fullCutRadius
  refine ⟨?_,high⟩
  convert low using 1
  field_simp
  ring

end ImbrieModel.Multiscale.LogPower
