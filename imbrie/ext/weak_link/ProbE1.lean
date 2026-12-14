import imbrie.ext.weak_link.Events

/-!
Probability of the event `E1` (short blocks) and almost sure boundedness of the disorder.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace WeakLink

/-- Each coordinate of the disorder has law `unif`. -/
theorem law_map_eval (i : ℕ × Fin 7) : law.map (fun ω : Disorder => ω i) = unif :=
  Measure.infinitePi_map_eval (fun _ : ℕ × Fin 7 => unif) i

theorem measurableSet_abs_le_one : MeasurableSet {v : ℝ | |v| ≤ 1} :=
  measurableSet_le measurable_id.abs measurable_const

theorem measurableSet_lt_abs (c : ℝ) : MeasurableSet {v : ℝ | c < |v|} :=
  measurableSet_lt measurable_const measurable_id.abs

theorem unif_abs_gt_one : unif {v : ℝ | |v| ≤ 1}ᶜ = 0 := by
  rw [unif, Measure.smul_apply, Measure.restrict_apply measurableSet_abs_le_one.compl]
  have h : {v : ℝ | |v| ≤ 1}ᶜ ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2 h3
    exact h1 (abs_le.mpr ⟨h2, h3⟩)
  rw [h, measure_empty, smul_zero]

/-- Almost surely all disorder variables lie in `[-1, 1]`. -/
theorem ae_bounded : ∀ᵐ ω ∂law, Bounded ω := by
  unfold Bounded
  rw [ae_all_iff]
  intro i
  have hi : law.map (fun ω : Disorder => ω i) {v : ℝ | |v| ≤ 1}ᶜ = 0 := by
    rw [law_map_eval]
    exact unif_abs_gt_one
  rw [Measure.map_apply (measurable_pi_apply i) measurableSet_abs_le_one.compl] at hi
  rw [ae_iff]
  exact hi

/-- The uniform probability of `c < |v|`. -/
theorem unif_lt_abs_le (c : ℝ) : unif {v : ℝ | c < |v|} ≤ ENNReal.ofReal (1 - c) := by
  rw [unif, Measure.smul_apply, Measure.restrict_apply (measurableSet_lt_abs c), smul_eq_mul]
  have hsub : {v : ℝ | c < |v|} ∩ Set.Icc (-1 : ℝ) 1 ⊆ Set.Ico (-1 : ℝ) (-c) ∪ Set.Ioc c 1 := by
    rintro v ⟨hv, hv1, hv2⟩
    have hv' : c < |v| := hv
    rcases lt_abs.mp hv' with h | h
    · exact Or.inr ⟨h, hv2⟩
    · exact Or.inl ⟨hv1, by linarith⟩
  have hvol : volume ({v : ℝ | c < |v|} ∩ Set.Icc (-1 : ℝ) 1)
      ≤ 2 * ENNReal.ofReal (1 - c) := by
    calc volume ({v : ℝ | c < |v|} ∩ Set.Icc (-1 : ℝ) 1)
        ≤ volume (Set.Ico (-1 : ℝ) (-c) ∪ Set.Ioc c 1) := measure_mono hsub
      _ ≤ volume (Set.Ico (-1 : ℝ) (-c)) + volume (Set.Ioc c 1) := measure_union_le _ _
      _ = 2 * ENNReal.ofReal (1 - c) := by
          rw [Real.volume_Ico, Real.volume_Ioc, two_mul]
          congr 2
          ring
  calc (2 : ℝ≥0∞)⁻¹ * volume ({v : ℝ | c < |v|} ∩ Set.Icc (-1 : ℝ) 1)
      ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (1 - c)) := by gcongr
    _ = ENNReal.ofReal (1 - c) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The bond coordinate of site `j`. -/
def bondIdx : ℕ ↪ ℕ × Fin 7 := ⟨fun j => (j, 3), fun _ _ h => (Prod.ext_iff.mp h).1⟩

/-- The probability that no bond in a window of `ℓ` bonds has `|l| ≤ c`. -/
theorem law_window_le (c : ℝ) (o ℓ : ℕ) :
    law {ω | ∀ j, o ≤ j → j < o + ℓ → c < |bondVar ω j|} ≤ ENNReal.ofReal (1 - c) ^ ℓ := by
  have hsub : {ω : Disorder | ∀ j, o ≤ j → j < o + ℓ → c < |bondVar ω j|}
      ⊆ Set.pi (((Finset.Ico o (o + ℓ)).map bondIdx : Finset (ℕ × Fin 7)) : Set (ℕ × Fin 7))
          (fun _ => {v : ℝ | c < |v|}) := by
    intro ω hω i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi)
    rw [Finset.mem_Ico] at hj
    exact hω j hj.1 hj.2
  calc law {ω | ∀ j, o ≤ j → j < o + ℓ → c < |bondVar ω j|}
      ≤ law (Set.pi (((Finset.Ico o (o + ℓ)).map bondIdx : Finset (ℕ × Fin 7)) :
          Set (ℕ × Fin 7)) (fun _ => {v : ℝ | c < |v|})) := measure_mono hsub
    _ = ∏ _i ∈ (Finset.Ico o (o + ℓ)).map bondIdx, unif {v : ℝ | c < |v|} := by
        rw [law]
        exact Measure.infinitePi_pi (μ := fun _ : ℕ × Fin 7 => unif)
          (fun _ _ => measurableSet_lt_abs c)
    _ = unif {v : ℝ | c < |v|} ^ ℓ := by
        rw [Finset.prod_const, Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left]
    _ ≤ ENNReal.ofReal (1 - c) ^ ℓ := by gcongr; exact unif_lt_abs_le c

-- The hypothesis `hc0` is not needed for the bound; it is kept for the callers.
set_option linter.unusedVariables false in
/-- Long blocks are unlikely. -/
theorem law_not_E1_le (L : ℕ) (hL : 3 ≤ L) (hc0 : 0 < cutLevel L) (hc1 : cutLevel L ≤ 1)
    (hcl : 4 * Real.log L ≤ cutLevel L * blockLen L) :
    law {ω | ¬ E1 L ω} ≤ ENNReal.ofReal (1 / (L : ℝ) ^ 2) := by
  have hLpos : (0 : ℝ) < L := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hL1 : (1 : ℝ) ≤ L := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hsub : {ω | ¬ E1 L ω} ⊆ ⋃ o ∈ Finset.range L,
      {ω : Disorder | ∀ j, o ≤ j → j < o + blockLen L → cutLevel L < |bondVar ω j|} := by
    intro ω hω
    have hω' : ¬ E1 L ω := hω
    unfold E1 at hω'
    rw [not_forall] at hω'
    obtain ⟨o, ho⟩ := hω'
    rw [Classical.not_imp] at ho
    obtain ⟨hoL, hno⟩ := ho
    refine Set.mem_iUnion₂.mpr ⟨o, Finset.mem_range.mpr (by omega), ?_⟩
    intro j hj1 hj2
    by_contra hcon
    exact hno ⟨j, hj1, hj2, not_lt.mp hcon⟩
  have hreal : (1 - cutLevel L) ^ blockLen L ≤ 1 / (L : ℝ) ^ 4 := by
    calc (1 - cutLevel L) ^ blockLen L
        ≤ Real.exp (-cutLevel L) ^ blockLen L :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(cutLevel L * blockLen L)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-(4 * Real.log L)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (L : ℝ) ^ 4 := by
          rw [Real.exp_neg, show 4 * Real.log (L : ℝ) = ((4 : ℕ) : ℝ) * Real.log L by norm_num,
            Real.exp_nat_mul, Real.exp_log hLpos, one_div]
  calc law {ω | ¬ E1 L ω}
      ≤ law (⋃ o ∈ Finset.range L,
          {ω : Disorder | ∀ j, o ≤ j → j < o + blockLen L → cutLevel L < |bondVar ω j|}) :=
        measure_mono hsub
    _ ≤ ∑ o ∈ Finset.range L,
          law {ω : Disorder | ∀ j, o ≤ j → j < o + blockLen L → cutLevel L < |bondVar ω j|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _o ∈ Finset.range L, ENNReal.ofReal (1 / (L : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun o _ => ?_
        refine (law_window_le _ o _).trans ?_
        rw [← ENNReal.ofReal_pow (by linarith)]
        exact ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((L : ℝ) * (1 / (L : ℝ) ^ 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul hLpos.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / (L : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have h2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
        have h4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
        rw [mul_one_div, div_le_div_iff₀ h4 h2]
        nlinarith [mul_pos hLpos h2, mul_le_mul_of_nonneg_right hL1 (mul_pos hLpos h2).le]

end WeakLink