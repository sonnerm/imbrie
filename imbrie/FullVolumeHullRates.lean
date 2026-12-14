import imbrie.FullVolumeHull

/-! # Spatial envelope for a growing epoch schedule -/

noncomputable section

namespace ImbrieModel.Multiscale.LogPower

/-- The repeated geometric enlargement of each mark history costs a factor
of at most 32 per epoch relative to the largest window. -/
theorem spatial_recurrence_bound {S W : ℕ → ℕ} {B : ℝ} {k : ℕ}
    (base : (S 0:ℝ) ≤ B) (windows : ∀ j < k, (W j:ℝ) ≤ B)
    (step : ∀ j < k, S (j+1) ≤ 16*(S j+W j)) :
    (S k:ℝ) ≤ (32:ℝ)^k*B := by
  have B0 := (Nat.cast_nonneg (α:=ℝ) (S 0)).trans base
  induction k with
  | zero => simpa only [pow_zero,one_mul] using base
  | succ k ih =>
    have kw := windows k (Nat.lt_succ_self k)
    have grow := step k (Nat.lt_succ_self k)
    have growReal : (S (k+1):ℝ) ≤ 16*((S k:ℝ)+(W k:ℝ)) := by exact_mod_cast grow
    have old := ih (fun j hj => windows j (Nat.lt_succ_of_lt hj)) (fun j hj => step j (Nat.lt_succ_of_lt hj))
    have one : (1:ℝ) ≤ 32^k := one_le_pow₀ (by norm_num)
    have widen := mul_le_mul_of_nonneg_right one B0
    rw [pow_succ]
    nlinarith only [growReal,kw,old,widen]

/-- If every epoch window is below exp(sqrt(t)/1024), the history radius
remains within the full hull budget for up to sqrt(t)/8192 enlargements. -/
theorem full_spatial_recurrence {t : ℝ} {S W : ℕ → ℕ} {k : ℕ}
    (count : (k:ℝ) ≤ Real.sqrt t/8192)
    (base : (S 0:ℝ) ≤ Real.exp (Real.sqrt t/1024))
    (windows : ∀ j < k, (W j:ℝ) ≤ Real.exp (Real.sqrt t/1024))
    (step : ∀ j < k, S (j+1) ≤ 16*(S j+W j)) :
    (S k:ℝ) ≤ fullSpatialCap t := by
  have ln2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have ln32 : Real.log 32 ≤ 5 := by
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]
    norm_num at *
    linarith only [ln2]
  refine (spatial_recurrence_bound base windows step).trans ?_
  unfold fullSpatialCap
  rw [← Real.exp_log (by norm_num : (0:ℝ)<32),← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have prod := mul_le_mul_of_nonneg_left ln32 (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [prod,count,Real.sqrt_nonneg t]

end ImbrieModel.Multiscale.LogPower
