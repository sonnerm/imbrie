import imbrie.FullVolumeSchedule
import imbrie.LogPowerStateRates

/-! # Uniform budgets for the rounded one-rotation schedule -/

noncomputable section
open Filter MBL BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal

namespace ImbrieModel.Multiscale.LogPower

def fullInheritedCollar (t : ℝ) : ℕ → ℕ
  | 0 => inheritedCollar t 0
  | j+1 => fullWindow t j

def fullInheritedReserve (t : ℝ) : ℕ → ℕ
  | 0 => inheritedReserve t 0
  | j+1 => fullWindow t j

theorem fullReserve_le_collar (t : ℝ) (j : ℕ) :
    fullInheritedReserve t j ≤ fullInheritedCollar t j := by
  cases j with
  | zero => exact reserve_le_collar t 0
  | succ _ => exact le_rfl

theorem full_t_lower {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) : 100000000000000 ≤ t := by
  have h := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg t)
  have t0 := (Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith only [ht])).le
  nlinarith only [h,Real.sq_sqrt t0,ht]

theorem fullGapExponent_ge_t {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    t ≤ fullGapExponent t j := by
  have hl := fullGapExponent_lower ht j
  have m := mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith only [full_t_lower ht])
  linarith only [hl,m,full_t_lower ht]

theorem fullExponent_ge_t {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    t ≤ fullExponent t j := by
  linarith only [fullGapExponent_ge_t ht j,fullGapExponent_le t j,full_t_lower ht]

theorem fullCutRadius_two {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    2 ≤ fullCutRadius t j := by
  have large := full_t_lower ht
  have t0 : 0 ≤ t := by linarith only [large]
  have ν0 : 0 < fullWeight0 t := by rw [fullWeight0_eq]; linarith only [large]
  have base := fullExponent_mono t (Nat.zero_le j)
  rw [fullExponent_zero] at base
  have t2 := mul_le_mul_of_nonneg_right (show 1638400 ≤ t by linarith only [large]) t0
  have cut : (2:ℝ) ≤ fullExponent t j/(200*fullWeight0 t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [fullWeight0_eq]
    nlinarith only [base,t2]
  exact_mod_cast cut.trans (fullCutRadius_bounds ht j).1

theorem fullInheritedCollar_le_window {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    fullInheritedCollar t j ≤ fullWindow t j := by
  cases j with
  | zero =>
    have large := full_t_lower ht
    have old := (LogCubedEpochRates.first_collar (by linarith only [large])).1
    have floor := (fullWindow_bounds
      (show 64 ≤ fullGapExponent t 0 by linarith only [large,fullGapExponent_ge_t ht 0])).1
    have h : (fullInheritedCollar t 0:ℝ) ≤ t/1000000 := old
    exact_mod_cast (show (fullInheritedCollar t 0:ℝ) ≤ (fullWindow t 0:ℝ) from by
      linarith only [fullGapExponent_ge_t ht 0,h,floor,large])
  | succ j => exact fullWindow_mono t (Nat.le_succ j)

theorem fullInheritedCollar_succ {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    max (fullInheritedCollar t j) (fullWindow t j) = fullInheritedCollar t (j+1) :=
  max_eq_right (fullInheritedCollar_le_window ht j)

theorem fullInheritedReserve_succ {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) (j : ℕ) :
    max (fullInheritedReserve t j) (fullWindow t j) = fullInheritedReserve t (j+1) :=
  max_eq_right ((fullReserve_le_collar t j).trans (fullInheritedCollar_le_window ht j))

/-- The entire schedule consumes at most half the seed weight. The
increment pays the window cut while half an increment separates the short
inverse collar from the long diagonal tails. -/
structure FullScheduleRoom (t : ℝ) (j : ℕ) : Prop where
  gapLarge : t ≤ fullGapExponent t j
  gapSmall : fullGapExponent t j ≤ fullExponent t j/4096
  weightLower : fullWeight0 t/2 ≤ fullWeight t j
  weightUpper : fullWeight t j ≤ fullWeight0 t
  windowUpper : (fullWindow t j:ℝ) ≤ fullGapExponent t j/32
  cutPositive : 1 ≤ fullCutRadius t j
  collarCut : 2*fullWeight t j*(fullCutRadius t j:ℝ) ≤ fullExponent t j/50
  inverseTail : 4*fullGapExponent t j ≤ (fullWeightLoss t/2)*(fullCutRadius t j:ℝ)
  windowTail : 16*fullExponent t j ≤ fullWeightLoss t*(fullWindow t j:ℝ)
  cutWindow : fullCutRadius t j ≤ fullWindow t j
  inherited : fullInheritedCollar t j ≤ fullWindow t j

theorem full_schedule_room {t : ℝ} (ht : 10000000 ≤ Real.sqrt t) {j : ℕ}
    (hj : j ≤ fullDepth t) : FullScheduleRoom t j := by
  let A := fullExponent t j
  let F := fullGapExponent t j
  let ν := fullWeight t j
  let ν0 := fullWeight0 t
  let δ := fullWeightLoss t
  let D := (fullDepth t:ℝ)+1
  let r : ℝ := fullCutRadius t j
  let W : ℝ := fullWindow t j
  have large := full_t_lower ht
  have t0 : 0 ≤ t := by linarith only [large]
  have Fbig : t ≤ F := fullGapExponent_ge_t ht j
  have Fsmall : F ≤ A/4096 := fullGapExponent_le t j
  have A0 : 0 ≤ A := by linarith only [Fbig,Fsmall,large]
  have νp : 0 < ν0 := by dsimp only [ν0]; rw [fullWeight0_eq]; linarith only [large]
  have Dp : 0 < D := by dsimp [D]; positivity
  have δ0 : 0 ≤ δ := by dsimp only [δ,fullWeightLoss]; positivity
  obtain ⟨νlow,νhi⟩ := fullWeight_bounds t0 hj
  have ⟨rlow,rhi⟩ := fullCutRadius_bounds ht j
  change A/(200*ν0) ≤ r at rlow
  change r ≤ A/(100*ν0) at rhi
  have rA := (div_le_iff₀ (by positivity : 0 < 200*ν0)).mp rlow
  have Ar := (le_div_iff₀ (by positivity : 0 < 100*ν0)).mp rhi
  have r0 : 0 ≤ r := Nat.cast_nonneg _
  have W0 : 0 ≤ W := Nat.cast_nonneg _
  have νr := mul_le_mul_of_nonneg_right (show ν ≤ ν0 from νhi) r0
  have cCut : 2*ν*r ≤ A/50 := by nlinarith only [Ar,νr]
  have invTail : 4*F ≤ (δ/2)*r := by
    change 4*(A/(4096*D)) ≤ (ν0/(2*D)/2)*r
    field_simp
    nlinarith only [rA,mul_nonneg νp.le r0]
  obtain ⟨wlow,whi⟩ := fullWindow_bounds (show 64 ≤ F by linarith only [large,Fbig])
  change F/64 ≤ W at wlow
  have wA : A ≤ (64*4096*D)*W := by
    have h : A/(4096*D) ≤ 64*W := by change F ≤ _; linarith only [wlow]
    nlinarith only [(div_le_iff₀ (by positivity : 0 < 4096*D)).mp h]
  have δbig : 16*(64*4096*D) ≤ δ := by
    linarith only [fullWeightLoss_lower ht,fullDepth_add_one_le ht,Real.sqrt_nonneg t]
  have winTail : 16*A ≤ δ*W := by
    nlinarith only [wA,mul_le_mul_of_nonneg_right δbig W0]
  have δhi : δ ≤ ν0 := div_le_self νp.le (by
    linarith only [Nat.cast_nonneg (α:=ℝ) (fullDepth t)])
  have rle : r ≤ W := by
    by_contra! h
    have order := mul_lt_mul_of_pos_left h νp
    nlinarith only [order,Ar,winTail,mul_le_mul_of_nonneg_right δhi W0,A0]
  have rOne : 1 ≤ r := by
    have base := fullExponent_mono t (Nat.zero_le j)
    rw [fullExponent_zero] at base
    have t2 := mul_le_mul_of_nonneg_right (show 819200 ≤ t by linarith only [large]) t0
    have A2 : 200*ν0 ≤ A := by
      dsimp only [ν0,A]
      rw [fullWeight0_eq]
      nlinarith only [base,t2]
    exact ((le_div_iff₀ (by positivity : 0 < 200*ν0)).mpr (by simpa only [one_mul] using A2)).trans rlow
  dsimp only [r] at rOne rle
  dsimp only [W] at rle
  exact ⟨Fbig,Fsmall,νlow,νhi,whi,by exact_mod_cast rOne,cCut,invTail,winTail,
    by exact_mod_cast rle,fullInheritedCollar_le_window ht j⟩

theorem eventually_full_schedule_room : ∀ᶠ t : ℝ in atTop, ∀ j ≤ fullDepth t, FullScheduleRoom t j := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (10000000:ℝ)] with t ht
  exact fun _ hj => full_schedule_room ht hj

/-- Test every label pair in the window and in up to twice its width of
collar on either side. The common raw density still follows. -/
theorem eventually_full_window_price (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ j ≤ fullDepth t,
    ∀ d : ℕ, d ≤ 2*fullWindow t j →
      (4:ℝ≥0∞)^(fullWindow t j+2*d)*
        ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (fullGap t j)) ≤
          ENNReal.ofReal (Real.exp (-t/16)) := by
  filter_upwards [eventually_full_schedule_room,eventually_ge_atTop (32*(P.densityBound:ℝ)),
    eventually_ge_atTop (0:ℝ)] with t room density t0
  intro j hj d fit
  let F := fullGapExponent t j
  have fees := room j hj
  have rho : 2*(P.densityBound:ℝ) ≤ Real.exp (F/16) := by
    linarith only [Real.add_one_le_exp (F/16),fees.gapLarge,density]
  have ln4 : Real.log 4 ≤ 2 := by
    have ln2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num at *
    linarith only [ln2]
  have nBound : ((fullWindow t j+2*d:ℕ):ℝ) ≤ 5*F/32 := by
    have fitR : (d:ℝ) ≤ 2*(fullWindow t j:ℝ) := by exact_mod_cast fit
    push_cast
    linarith only [fitR,fees.windowUpper]
  have price : (4:ℝ)^(fullWindow t j+2*d) ≤ Real.exp (5*F/16) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4),← Real.exp_nat_mul,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left ln4 (Nat.cast_nonneg (fullWindow t j+2*d))
    linarith only [h,nBound]
  have cast : (2*(P.densityBound:ℝ≥0∞)) = ENNReal.ofReal (2*(P.densityBound:ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [cast,show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul price rho (by positivity) (by positivity))
    (Real.exp_pos (-F)).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [fees.gapLarge,t0]

end ImbrieModel.Multiscale.LogPower
