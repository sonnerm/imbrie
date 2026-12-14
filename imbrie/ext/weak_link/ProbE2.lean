import imbrie.ext.weak_link.Events
import imbrie.ext.weak_link.BlockParams
import imbrie.ext.weak_link.GapVolume

/-!
Probability of the event `E2`: with high probability every short interval has a
`gapLevel L`-separated spectrum.
-/

open MeasureTheory MBL
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace WeakLink

/-- The real number bounding the volume in `volume_gap_le`, for a chain of `m` sites
(`N` configurations, norm bound `6 m`, separation `2^{-m}` at the diagonal point). -/
def gapT (N m : ℕ) (γ : ℝ) : ℝ :=
  2 * (N * (N - 1) / 2 : ℕ) *
    (((N : ℝ) ^ N * (2 * (6 * (m : ℝ))) ^ (N * (N - 1) / 2 - 1) * γ) /
      ((1 / 2 : ℝ) ^ m) ^ (N * (N - 1) / 2)) ^ ((1 : ℝ) / (N * (N - 1) / 2 : ℕ))

/-- The arithmetic behind the choice of `gapLevel`. -/
theorem gapT_le (N m P : ℕ) (hN : N = 2 ^ m) (hm : 1 ≤ m) (hP : 4 ^ m ≤ P) (K : ℝ)
    (hK : 1 ≤ K) :
    (64 : ℝ) ^ m * gapT N m ((K⁻¹) ^ P) ≤ 2048 ^ m * (12 * (m : ℝ)) * K⁻¹ := by
  unfold gapT
  have hN2 : 2 ≤ N := by
    rw [hN]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hNN : N * N = 4 ^ m := by
    rw [hN, ← mul_pow]
    norm_num
  obtain ⟨d, hd⟩ : ∃ d, d = N * (N - 1) / 2 := ⟨_, rfl⟩
  rw [← hd]
  have h2d : 2 * d = N * (N - 1) := by
    rw [hd]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self N)
  have hNd : N ≤ 2 * d := by
    rw [h2d]
    exact Nat.le_mul_of_pos_right N (by omega)
  have hd1 : 1 ≤ d := by omega
  have h2d4 : 2 * d ≤ 4 ^ m := by
    rw [h2d, ← hNN]
    exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
  have hdP : d ≤ P := by omega
  have hK0 : (0 : ℝ) < K := by linarith
  have hKi0 : (0 : ℝ) ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hKi1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h12 : (1 : ℝ) ≤ 12 * (m : ℝ) := by linarith
  have hw : ((1 / 2 : ℝ) ^ m) ^ d = (((2 : ℝ) ^ m) ^ d)⁻¹ := by
    rw [one_div, inv_pow, inv_pow]
  -- the bracket is at most a `d`-th power
  have hin : ((N : ℝ) ^ N * (2 * (6 * (m : ℝ))) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d ≤ ((N : ℝ) ^ 2 * (12 * (m : ℝ)) * K⁻¹ * 2 ^ m) ^ d := by
    rw [hw, div_inv_eq_mul, mul_pow _ ((2 : ℝ) ^ m), mul_pow _ K⁻¹, mul_pow ((N : ℝ) ^ 2)]
    have e1 : (N : ℝ) ^ N ≤ ((N : ℝ) ^ 2) ^ d := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hNr hNd
    have e2 : (2 * (6 * (m : ℝ))) ^ (d - 1) ≤ (12 * (m : ℝ)) ^ d := by
      rw [show 2 * (6 * (m : ℝ)) = 12 * (m : ℝ) by ring]
      exact pow_le_pow_right₀ h12 (Nat.sub_le d 1)
    have e3 : (K⁻¹) ^ P ≤ (K⁻¹) ^ d := pow_le_pow_of_le_one hKi0 hKi1 hdP
    have p1 : (0 : ℝ) ≤ (N : ℝ) ^ N := by positivity
    have p2 : (0 : ℝ) ≤ (2 * (6 * (m : ℝ))) ^ (d - 1) := by positivity
    have p3 : (0 : ℝ) ≤ (K⁻¹) ^ P := pow_nonneg hKi0 _
    have p4 : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ d := by positivity
    have q1 : (0 : ℝ) ≤ ((N : ℝ) ^ 2) ^ d := by positivity
    have q2 : (0 : ℝ) ≤ (12 * (m : ℝ)) ^ d := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul e1 e2 p2 q1) e3 p3 (mul_nonneg q1 q2)) p4
  have hin0 : 0 ≤ ((N : ℝ) ^ N * (2 * (6 * (m : ℝ))) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d := by
    have p3 : (0 : ℝ) ≤ (K⁻¹) ^ P := pow_nonneg hKi0 _
    positivity
  have hbase : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (12 * (m : ℝ)) * K⁻¹ * 2 ^ m := by positivity
  have hroot : (((N : ℝ) ^ N * (2 * (6 * (m : ℝ))) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (N : ℝ) ^ 2 * (12 * (m : ℝ)) * K⁻¹ * 2 ^ m := by
    refine (Real.rpow_le_rpow hin0 hin (by positivity)).trans ?_
    rw [one_div, Real.pow_rpow_inv_natCast hbase (by omega)]
  have h2dr : 2 * (d : ℝ) ≤ 4 ^ m := by exact_mod_cast h2d4
  have hN2r : (N : ℝ) ^ 2 = 4 ^ m := by
    rw [sq]
    exact_mod_cast hNN
  have h64 : (0 : ℝ) ≤ 64 ^ m := by positivity
  calc (64 : ℝ) ^ m * (2 * (d : ℝ) *
        (((N : ℝ) ^ N * (2 * (6 * (m : ℝ))) ^ (d - 1) * (K⁻¹) ^ P) /
          ((1 / 2 : ℝ) ^ m) ^ d) ^ ((1 : ℝ) / (d : ℝ)))
      ≤ (64 : ℝ) ^ m * (4 ^ m * ((N : ℝ) ^ 2 * (12 * (m : ℝ)) * K⁻¹ * 2 ^ m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h2dr hroot (Real.rpow_nonneg hin0 _) (by positivity)) h64
    _ = 2048 ^ m * (12 * (m : ℝ)) * K⁻¹ := by
        rw [hN2r, show (2048 : ℝ) = 64 * 4 * 4 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
        ring

theorem measurableSet_not_intervalSep (o m : ℕ) (γ : ℝ) :
    MeasurableSet {ω : Disorder | ¬ IntervalSep ω o m γ} := by
  have hset : {ω : Disorder | IntervalSep ω o m γ} =
      ⋂ u : Config m, ⋂ u' : Config m, ⋂ (_ : u ≠ u'),
        {ω : Disorder | γ ≤ |intervalEig ω o m u - intervalEig ω o m u'|} := by
    ext ω
    simp only [Set.mem_iInter]
    exact Iff.rfl
  have hk : ∀ k : Config m, Measurable fun ω : Disorder => intervalEig ω o m k := fun k =>
    measurable_eigenvalues (fun ω => intervalHam ω o m) (fun ω => intervalHam_isHermitian ω o m)
      (measurable_intervalHam_apply o m) k
  have hmeas : MeasurableSet {ω : Disorder | IntervalSep ω o m γ} := by
    rw [hset]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun u' =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const ((hk u).sub (hk u')).abs
  exact hmeas.compl

/-- Conditional gap estimate at arbitrary fixed bond variables. Only the fields and
exchange directions are resampled. -/
theorem resampled_gap_le (o m : ℕ) (ω : Disorder) (hm1 : 1 ≤ m) (γ : ℝ) (hγ0 : 0 ≤ γ) :
    ∫⁻ v : intervalCoords o m → ℝ,
      Set.indicator {w | ¬ IntervalSep w o m γ} (fun _ => (1 : ℝ≥0∞))
        (patch _ ω v) ∂(Measure.pi fun _ : intervalCoords o m => unif) ≤
      ENNReal.ofReal ((64 : ℝ)^m * gapT (Fintype.card (Config m)) m γ) := by
  have hcardN : Fintype.card (Config m) = 2 ^ m := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hcard2 : 2 ≤ Fintype.card (Config m) := by
    rw [hcardN]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hT0 : 0 ≤ gapT (Fintype.card (Config m)) m γ := by
    unfold gapT
    have := hγ0
    positivity
  have hBad := measurableSet_not_intervalSep o m γ
  -- resample the coordinates of the interval
  have h24 : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hpm : Measurable fun v : intervalCoords o m → ℝ => patch (intervalCoords o m) ω v :=
    (measurable_patch (intervalCoords o m)).comp (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {v : intervalCoords o m → ℝ |
      ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ} := hpm hBad
  have hind : (fun v : intervalCoords o m → ℝ =>
      Set.indicator {ω | ¬ IntervalSep ω o m γ} (fun _ => (1 : ℝ≥0∞))
        (patch (intervalCoords o m) ω v)) =
      Set.indicator {v : intervalCoords o m → ℝ |
        ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ} 1 := by
    funext v
    rfl
  rw [hind, lintegral_indicator_one hS]
  obtain ⟨v₀, hv₀, f, hdiag, hsep⟩ := exists_diagonal_point o m ω
  have hvol := volume_gap_le
    (fun v : intervalCoords o m → ℝ => intervalHam (patch (intervalCoords o m) ω v) o m)
    (fun v => intervalHam_isHermitian _ o m)
    (measurable_intervalHam_patch_apply o m ω) (intervalHam_patch_add o m ω)
    (6 * (m : ℝ)) (by positivity)
    (fun θ hθ => norm_intervalHam_patch_le o m ω θ
      (fun i => abs_le.2 (hθ i (Set.mem_univ i))))
    v₀ hv₀ f hdiag ((1 / 2 : ℝ) ^ m) (by positivity) hsep hcard2 γ hγ0
  have hsub : {v : intervalCoords o m → ℝ |
        ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ} ∩
      Set.pi Set.univ (fun _ : intervalCoords o m => Set.Icc (-1 : ℝ) 1) ⊆
      {θ : intervalCoords o m → ℝ | ∃ j k, j ≠ k ∧
        |(intervalHam_isHermitian (patch (intervalCoords o m) ω θ) o m).eigenvalues j -
          (intervalHam_isHermitian (patch (intervalCoords o m) ω θ) o m).eigenvalues k| <
          γ} ∩
      Set.pi Set.univ (fun _ : intervalCoords o m => Set.Icc (-1 : ℝ) 1) := by
    rintro v ⟨hv, hc⟩
    refine ⟨?_, hc⟩
    have hv' : ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ := hv
    unfold IntervalSep at hv'
    rw [not_forall] at hv'
    obtain ⟨u, hu⟩ := hv'
    rw [not_forall] at hu
    obtain ⟨u', hu'⟩ := hu
    rw [Classical.not_imp, not_le] at hu'
    exact ⟨u, u', hu'.1, hu'.2⟩
  have hcardI : Fintype.card (intervalCoords o m) ≤ 6 * m := by
    rw [Fintype.card_coe]
    exact card_intervalCoords_le o m
  calc (Measure.pi fun _ : intervalCoords o m => unif)
        {v | ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ}
      = (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (intervalCoords o m) *
          volume ({v : intervalCoords o m → ℝ |
              ¬ IntervalSep (patch (intervalCoords o m) ω v) o m γ} ∩
            Set.pi Set.univ (fun _ : intervalCoords o m => Set.Icc (-1 : ℝ) 1)) := by
        rw [pi_unif_eq, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (intervalCoords o m) *
          ((4 : ℝ≥0∞) ^ Fintype.card (intervalCoords o m) *
            ENNReal.ofReal (gapT (Fintype.card (Config m)) m γ)) :=
        mul_le_mul_right ((measure_mono hsub).trans hvol) _
    _ = (2 : ℝ≥0∞) ^ Fintype.card (intervalCoords o m) *
          ENNReal.ofReal (gapT (Fintype.card (Config m)) m γ) := by
        rw [← mul_assoc, ← mul_pow, h24]
    _ ≤ (2 : ℝ≥0∞) ^ (6 * m) *
          ENNReal.ofReal (gapT (Fintype.card (Config m)) m γ) :=
        mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hcardI) _
    _ = ENNReal.ofReal ((64 : ℝ) ^ m * gapT (Fintype.card (Config m)) m γ) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, pow_mul]
        norm_num

/-- A fixed short interval has a `gapLevel L`-separated spectrum with high probability. -/
theorem law_not_intervalSep_le (L o m : ℕ) (hL : 3 ≤ L) (hm1 : 1 ≤ m) (hm : m ≤ blockLen L) :
    law {ω | ¬ IntervalSep ω o m (gapLevel L)} ≤ ENNReal.ofReal (1 / (L : ℝ) ^ 5) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < L := by linarith
  have hℓ1 : (1 : ℝ) ≤ (blockLen L : ℝ) := by
    exact_mod_cast (by unfold blockLen; omega : 1 ≤ blockLen L)
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmr : (m : ℝ) ≤ (blockLen L : ℝ) := by exact_mod_cast hm
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L :=
    ⟨_, rfl⟩
  have hK : 1 ≤ K := by
    rw [hKdef]
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ hL1
    have h3 : (1 : ℝ) ≤ (2048 : ℝ) ^ blockLen L := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 5 * 12 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hℓ1) h3
  have hK0 : (0 : ℝ) < K := by linarith
  have hγ : gapLevel L = (K⁻¹) ^ (4 ^ blockLen L) := by
    rw [hKdef]
    rfl
  have hγ0 : 0 ≤ gapLevel L := by
    rw [hγ]
    exact pow_nonneg (inv_pos.2 hK0).le _
  have hcardN : Fintype.card (Config m) = 2 ^ m := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  -- the real bound
  have hreal : (64 : ℝ) ^ m * gapT (Fintype.card (Config m)) m (gapLevel L) ≤
      1 / (L : ℝ) ^ 5 := by
    rw [hγ]
    refine (gapT_le _ m _ hcardN hm1 (Nat.pow_le_pow_right (by norm_num) hm) K hK).trans ?_
    have hpow : (2048 : ℝ) ^ m ≤ 2048 ^ blockLen L := pow_le_pow_right₀ (by norm_num) hm
    have hKi : (0 : ℝ) ≤ K⁻¹ := (inv_pos.2 hK0).le
    calc (2048 : ℝ) ^ m * (12 * (m : ℝ)) * K⁻¹
        ≤ 2048 ^ blockLen L * (12 * (blockLen L : ℝ)) * K⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpow (by linarith) (by positivity) (by positivity)) hKi
      _ = 1 / (L : ℝ) ^ 5 := by
          rw [hKdef]
          have h5 : (L : ℝ) ^ 5 ≠ 0 := by positivity
          have hb : (blockLen L : ℝ) ≠ 0 := by positivity
          have hp : (2048 : ℝ) ^ blockLen L ≠ 0 := by positivity
          field_simp
  have hBad := measurableSet_not_intervalSep o m (gapLevel L)
  have hinner (ω : Disorder) := (resampled_gap_le o m ω hm1 _ hγ0).trans
    (ENNReal.ofReal_le_ofReal hreal)
  calc law {ω | ¬ IntervalSep ω o m (gapLevel L)}
      = ∫⁻ ω, Set.indicator {ω | ¬ IntervalSep ω o m (gapLevel L)}
          (fun _ => (1 : ℝ≥0∞)) ω ∂law := by
        rw [lintegral_indicator hBad, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, one_mul]
    _ = ∫⁻ ω, ∫⁻ v : intervalCoords o m → ℝ,
          Set.indicator {ω | ¬ IntervalSep ω o m (gapLevel L)} (fun _ => (1 : ℝ≥0∞))
            (patch (intervalCoords o m) ω v)
          ∂(Measure.pi fun _ : intervalCoords o m => unif) ∂law :=
        lintegral_resample_finset _ _ (measurable_const.indicator hBad)
    _ ≤ ∫⁻ _ω, ENNReal.ofReal (1 / (L : ℝ) ^ 5) ∂law := lintegral_mono hinner
    _ = ENNReal.ofReal (1 / (L : ℝ) ^ 5) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- With high probability every short interval has a separated spectrum. -/
theorem law_not_E2_le (L : ℕ) (hL : 3 ≤ L) (hℓ : blockLen L ≤ L) :
    law {ω | ¬ E2 L ω} ≤ ENNReal.ofReal (1 / (L : ℝ) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < L := by linarith
  have hℓr : (blockLen L : ℝ) ≤ L := by exact_mod_cast hℓ
  have hsub : {ω | ¬ E2 L ω} ⊆ ⋃ o ∈ Finset.range L, ⋃ m ∈ Finset.Icc 1 (blockLen L),
      {ω : Disorder | ¬ IntervalSep ω o m (gapLevel L)} := by
    intro ω hω
    have hω' : ¬ E2 L ω := hω
    unfold E2 at hω'
    rw [not_forall] at hω'
    obtain ⟨o, ho⟩ := hω'
    rw [not_forall] at ho
    obtain ⟨m, hm⟩ := ho
    rw [Classical.not_imp] at hm
    obtain ⟨hm1, hm⟩ := hm
    rw [Classical.not_imp] at hm
    obtain ⟨hm2, hm⟩ := hm
    rw [Classical.not_imp] at hm
    obtain ⟨hm3, hm⟩ := hm
    exact Set.mem_iUnion₂.mpr ⟨o, Finset.mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, hm⟩⟩
  calc law {ω | ¬ E2 L ω}
      ≤ law (⋃ o ∈ Finset.range L, ⋃ m ∈ Finset.Icc 1 (blockLen L),
          {ω : Disorder | ¬ IntervalSep ω o m (gapLevel L)}) := measure_mono hsub
    _ ≤ ∑ o ∈ Finset.range L, law (⋃ m ∈ Finset.Icc 1 (blockLen L),
          {ω : Disorder | ¬ IntervalSep ω o m (gapLevel L)}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _o ∈ Finset.range L, ∑ _m ∈ Finset.Icc 1 (blockLen L),
          ENNReal.ofReal (1 / (L : ℝ) ^ 5) := by
        refine Finset.sum_le_sum fun o _ => ?_
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [Finset.mem_Icc] at hm
        exact law_not_intervalSep_le L o m hL hm.1 hm.2
    _ = ENNReal.ofReal ((L : ℝ) * ((blockLen L : ℝ) * (1 / (L : ℝ) ^ 5))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul hLpos.le,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / (L : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have h5 : (0 : ℝ) < (L : ℝ) ^ 5 := by positivity
        have h2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
        have h3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
        calc (L : ℝ) * ((blockLen L : ℝ) * (1 / (L : ℝ) ^ 5))
            ≤ (L : ℝ) * ((L : ℝ) * (1 / (L : ℝ) ^ 5)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hℓr (by positivity)) hLpos.le
          _ = 1 / (L : ℝ) ^ 3 := by
              field_simp
          _ ≤ 1 / (L : ℝ) ^ 2 :=
              one_div_le_one_div_of_le h2 (pow_le_pow_right₀ hL1 (by norm_num))

end WeakLink