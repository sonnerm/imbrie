import imbrie.ScaleClass
import imbrie.QuasiWeights

/-! # From the scale hull law to a simultaneous quasi-local prefactor

For large thresholds every offending Pauli radius meets a sufficiently
large nearby paid hull. Taking the least possible size for the threshold
lets the existing hull probability pay for the entire event at once.
-/

noncomputable section
open MBL MeasureTheory BoundedMBL.Multiscale
open scoped ENNReal
namespace ImbrieModel.Multiscale

private theorem frame_law_of_profile {t : ℝ} (p : Prices t) {κ D : ℝ}
    (hD : 0 < D) (mono : Monotone (quasiWeight κ))
    (extWeight : ∀ r : ℕ, quasiWeight κ r ≤ D * Real.exp ((p.exteriorRate*t)*r))
    (hullWeight : ∀ m : ℕ, 2*quasiWeight κ (4*m) ≤
      D * Real.exp ((p.hullRate*t)*(1+Real.log (1+(m:ℝ))^2))) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P γ o L k} (x : ScaleClass P γ t p o L k)
      (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (x.U ω) i a r}
        ≤ ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  classical
  let H := max 1 p.hullFactor
  let C := max 1 p.exteriorFactor
  let K := max (C*D) (H*D)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have hh : 0 < H := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨K,(mul_pos hc hD).trans_le (le_max_left ..),?_⟩
  intro P γ o L k x i M pos
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  by_cases small : M ≤ C*D
  · apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ pos).mpr
      ((one_mul M).le.trans (small.trans (le_max_left ..))))
  let dirty := {ω | ∃ I ∈ x.paid ω, NearHull i I ∧ M < 2*quasiWeight κ (4*I.card)}
  have reduce : law P {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (x.U ω) i a r}
      ≤ law P dirty := by
    apply measure_mono_ae
    filter_upwards [x.exterior] with ω ext
    rintro ⟨a,r,hit⟩
    by_cases cl : ClearAt (x.paid ω) i r
    · apply False.elim (small (hit.trans_le ?_).le)
      let v := (p.exteriorRate*t)*r
      have tail_bound : tail (x.U ω) i a r ≤ C*Real.exp (-v) := by
        refine (ext i a r cl).trans ?_
        dsimp [v]
        rw [neg_mul,neg_mul]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
      calc
        _ ≤ (D*Real.exp v)*(C*Real.exp (-v)) :=
          mul_le_mul (extWeight r) tail_bound (norm_nonneg _) (by positivity)
        _ = (C*D)*(Real.exp v * Real.exp (-v)) := by ring
        _ = C*D := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    · unfold ClearAt at cl
      push Not at cl
      obtain ⟨I,hi,near,size⟩ := cl
      refine ⟨I,hi,near,hit.trans_le ?_⟩
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul (mono size.le) (WeakLink.tail_le_two ..)
        (norm_nonneg _) (quasiWeight_pos ..).le
  apply reduce.trans
  by_cases existsSize : ∃ m : ℕ, M < 2*quasiWeight κ (4*m)
  · let m := Nat.find existsSize
    have first : M < 2*quasiWeight κ (4*m) := Nat.find_spec existsSize
    refine (measure_mono (t := {ω | ∃ I ∈ x.paid ω, NearHull i I ∧ m ≤ I.card}) ?_).trans
      ((x.hull_law i m).trans ?_)
    · rintro ω ⟨I,hi,near,h⟩
      exact ⟨I,hi,near,Nat.find_min' existsSize h⟩
    · apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ pos).mpr
      let v := (p.hullRate*t)*(1+Real.log (1+(m:ℝ))^2)
      have pay : M ≤ D*Real.exp v := (first.trans_le (hullWeight m)).le
      have e : Real.exp (-p.hullRate*t*(1+Real.log (1+(m:ℝ))^2)) = Real.exp (-v) := by
        congr 1
        dsimp only [v]
        ring
      rw [e]
      calc
        _ ≤ (H*Real.exp (-v))*(D*Real.exp v) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
            pay pos.le (by positivity)
        _ = (H*D)*(Real.exp (-v)*Real.exp v) := by ring
        _ = H*D := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
        _ ≤ K := le_max_right ..
  · have empty : dirty = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨I,_,_,h⟩
      exact existsSize ⟨I.card,h⟩
    rw [empty,measure_empty]
    exact bot_le

/-- For fixed positive logarithmic coupling scale, the same positive weight
and probability constant work for all volumes, origins, sites and attained
scales. The prefactor has a power-one tail. -/
theorem quasi_frame_law {t : ℝ} (p : Prices t) (ht : 0 < t) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ {P γ o L k} (x : ScaleClass P γ t p o L k)
      (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (x.U ω) i a r}
        ≤ ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  obtain ⟨κ,D,hκ,hD,ext,hull⟩ := exists_quasiWeight_profile
    (mul_pos p.hullRate_pos ht) (mul_pos p.exteriorRate_pos ht)
  obtain ⟨K,hK,law⟩ := frame_law_of_profile p hD (fun _ _ h => quasiWeight_mono_radius hκ.le h) ext hull
  exact ⟨κ,K,hκ,hK,law⟩

end ImbrieModel.Multiscale
