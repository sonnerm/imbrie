import imbrie.QRM7W10S

/-! # QRM7W10B: the dyadic packing sum (`W10PackSumStmt`). -/

set_option autoImplicit false

open scoped Classical

namespace QRM7

theorem w10b_fiber {β : Type} (U : Finset β) (M : β → ℕ) (hM : ∀ u ∈ U, 1 ≤ M u)
    (g : β → ℝ) (h : ℕ → ℝ) (hh : ∀ m, 0 ≤ h m)
    (hg : ∀ u ∈ U, g u ≤ h (Nat.log 2 (M u))) :
    ∃ K : ℕ, ∑ u ∈ U, g u ≤
      ∑ m ∈ Finset.range K, ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * h m := by
  refine ⟨U.sup (fun u => Nat.log 2 (M u)) + 1, ?_⟩
  calc ∑ u ∈ U, g u ≤ ∑ u ∈ U, h (Nat.log 2 (M u)) := Finset.sum_le_sum hg
    _ = ∑ m ∈ Finset.range (U.sup (fun u => Nat.log 2 (M u)) + 1),
          ∑ u ∈ U.filter (fun u => Nat.log 2 (M u) = m), h (Nat.log 2 (M u)) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun u => Nat.log 2 (M u))
          (fun u hu => Finset.mem_range.2
            (Nat.lt_succ_of_le (Finset.le_sup (f := fun u => Nat.log 2 (M u)) hu))) _).symm
    _ = ∑ m ∈ Finset.range (U.sup (fun u => Nat.log 2 (M u)) + 1),
          ((U.filter (fun u => Nat.log 2 (M u) = m)).card : ℝ) * h m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2])]
        simp
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro m _
        apply mul_le_mul_of_nonneg_right _ (hh m)
        have : (U.filter (fun u => Nat.log 2 (M u) = m)) ⊆ U.filter fun u => 2 ^ m ≤ M u := by
          intro u hu
          obtain ⟨huU, hl⟩ := Finset.mem_filter.1 hu
          refine Finset.mem_filter.2 ⟨huU, ?_⟩
          rw [← hl]
          exact Nat.pow_log_le_self 2 (by have := hM u huU; omega)
        exact_mod_cast Finset.card_le_card this

theorem w10b_c : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ (∀ m : ℕ, (2 : ℝ) ^ ((13 / 10 : ℝ) * m) = c ^ m) ∧
    (∀ m : ℕ, (((2 : ℝ) ^ (m + 1)) ^ (6 / 5 : ℝ)) = d ^ (m + 1)) ∧
    c ^ 10 = 8192 ∧ d ^ 10 = 4096 ∧ d ^ 5 = 64 := by
  refine ⟨(2 : ℝ) ^ (13 / 10 : ℝ), (2 : ℝ) ^ (6 / 5 : ℝ), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  · intro m
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (13 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (6 / 5 : ℝ) * ((10 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (6 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]; norm_num

theorem w10b_geom1 (K : ℕ) : ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * (41 / 50 : ℝ) ^ m ≤ 40 := by
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (41 / 50 : ℝ) ^ n) ((41 / 50 : ℝ) / (1 - 41 / 50) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 : HasSum (fun n : ℕ => (41 / 50 : ℝ) ^ n) ((1 - 41 / 50 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.add h2
  have key := sum_le_hasSum (f := fun n : ℕ => (n : ℝ) * (41 / 50 : ℝ) ^ n + (41 / 50 : ℝ) ^ n)
    (Finset.range K) (fun i _ => by positivity) h3
  have e : ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * (41 / 50 : ℝ) ^ m =
      ∑ m ∈ Finset.range K, ((m : ℝ) * (41 / 50 : ℝ) ^ m + (41 / 50 : ℝ) ^ m) :=
    Finset.sum_congr rfl (fun m _ => by ring)
  rw [e]
  refine key.trans ?_
  norm_num

theorem w10b_geom2 (K : ℕ) : ∑ m ∈ Finset.range K, (15 / 16 : ℝ) ^ m ≤ 16 := by
  have h2 : HasSum (fun n : ℕ => (15 / 16 : ℝ) ^ n) ((1 - 15 / 16 : ℝ)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have := sum_le_hasSum (Finset.range K) (fun i _ => by positivity) h2
  refine this.trans ?_
  norm_num

theorem w10_packSum : W10PackSumStmt := by
  intro β U M R A hA hM hN
  obtain ⟨c, d, hc, hd, hcm, hdm, hc10, hd10, hd5⟩ := w10b_c
  have hc' : (100 / 41 : ℝ) ≤ c := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := pow_lt_pow_left₀ hlt hc.le (by norm_num : (10 : ℕ) ≠ 0)
    rw [hc10] at this; norm_num at this
  have hd' : d ≤ 23 / 10 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)
    rw [hd5] at this; norm_num at this
  have hdc : d * (16 / 15) ≤ c := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (10 : ℕ) ≠ 0)
    rw [hc10, mul_pow, hd10] at this; norm_num at this
  have hR : 0 ≤ R := by
    have := hN 0
    simp at this
    have h0 : (0 : ℝ) ≤ ((U.filter fun u => 1 ≤ M u).card : ℝ) * A := by positivity
    linarith
  have hNc : ∀ m : ℕ, ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * c ^ m ≤ R / A := by
    intro m
    have := hN m
    rw [hcm] at this
    rw [le_div_iff₀ hA]
    nlinarith
  have hRA : 0 ≤ R / A := div_nonneg hR hA.le
  have hlev : ∀ u ∈ U, (2 : ℝ) ^ (Nat.log 2 (M u)) ≤ M u ∧ (M u : ℝ) < 2 ^ (Nat.log 2 (M u) + 1) := by
    intro u hu
    constructor
    · exact_mod_cast Nat.pow_log_le_self 2 (by have := hM u hu; omega)
    · exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (M u)
  constructor
  · obtain ⟨K, hK⟩ := w10b_fiber U M hM (fun u => (M u : ℝ) * ((Nat.log 2 (M u) : ℝ) + 1))
      (fun m => 2 * ((m : ℝ) + 1) * 2 ^ m) (fun m => by positivity) (by
        intro u hu
        have := (hlev u hu).2
        have h0 : (0 : ℝ) ≤ (Nat.log 2 (M u) : ℝ) + 1 := by positivity
        calc (M u : ℝ) * ((Nat.log 2 (M u) : ℝ) + 1)
            ≤ 2 ^ (Nat.log 2 (M u) + 1) * ((Nat.log 2 (M u) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right this.le h0
          _ = _ := by ring)
    refine hK.trans ?_
    have hterm : ∀ m ∈ Finset.range K,
        ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * (2 * ((m : ℝ) + 1) * 2 ^ m)
          ≤ 2 * (R / A) * (((m : ℝ) + 1) * (41 / 50 : ℝ) ^ m) := by
      intro m _
      have h2 : (2 : ℝ) ^ m = c ^ m * (2 / c) ^ m := by
        rw [← mul_pow]; congr 1; field_simp
      have hx : 2 / c ≤ 41 / 50 := by
        rw [div_le_iff₀ hc]; linarith
      have hx' : (2 / c) ^ m ≤ (41 / 50 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hx m
      have hn := hNc m
      calc ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * (2 * ((m : ℝ) + 1) * 2 ^ m)
          = 2 * ((m : ℝ) + 1) * ((((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * c ^ m) * (2 / c) ^ m) := by
            rw [h2]; ring
        _ ≤ 2 * ((m : ℝ) + 1) * ((R / A) * (41 / 50 : ℝ) ^ m) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ m ∈ Finset.range K, 2 * (R / A) * (((m : ℝ) + 1) * (41 / 50 : ℝ) ^ m) :=
          Finset.sum_le_sum hterm
      _ = 2 * (R / A) * ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * (41 / 50 : ℝ) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (R / A) * 40 := by gcongr; exact w10b_geom1 K
      _ = 80 * R / A := by ring
  · obtain ⟨K, hK⟩ := w10b_fiber U M hM (fun u => (M u : ℝ) ^ (6 / 5 : ℝ))
      (fun m => d ^ (m + 1)) (fun m => by positivity) (by
        intro u hu
        have := (hlev u hu).2
        rw [← hdm]
        exact Real.rpow_le_rpow (by positivity) this.le (by norm_num))
    refine hK.trans ?_
    have hterm : ∀ m ∈ Finset.range K,
        ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * d ^ (m + 1)
          ≤ (23 / 10) * (R / A) * (15 / 16 : ℝ) ^ m := by
      intro m _
      have h2 : d ^ m = c ^ m * (d / c) ^ m := by
        rw [← mul_pow]; congr 1; field_simp
      have hx : d / c ≤ 15 / 16 := by
        rw [div_le_iff₀ hc]; linarith
      have hx' : (d / c) ^ m ≤ (15 / 16 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hx m
      have hn := hNc m
      calc ((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * d ^ (m + 1)
          = d * ((((U.filter fun u => 2 ^ m ≤ M u).card : ℝ) * c ^ m) * (d / c) ^ m) := by
            rw [pow_succ, h2]; ring
        _ ≤ (23 / 10) * ((R / A) * (15 / 16 : ℝ) ^ m) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ m ∈ Finset.range K, (23 / 10) * (R / A) * (15 / 16 : ℝ) ^ m :=
          Finset.sum_le_sum hterm
      _ = (23 / 10) * (R / A) * ∑ m ∈ Finset.range K, (15 / 16 : ℝ) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (23 / 10) * (R / A) * 16 := by gcongr; exact w10b_geom2 K
      _ ≤ 40 * R / A := by
          rw [mul_div_assoc]; nlinarith

end QRM7
