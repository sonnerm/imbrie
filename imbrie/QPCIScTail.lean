import imbrie.ext.Definitions

/-! # QPCIScTail (package SCENE): the tail sum (CP2 (21)–(22))

Round QA (2026-12-07), package **SCENE**. Log: `QP_SCENE_log.md`.

`tail_tsum`: two families of operators (ordinary records and pending words) whose nonzero members
have grade `p ≥ b`, norm `≤ w x^p`, anchor in a set `Y p` of at most `n(1 + κ p)` sites, and a
joint inventory `Σ w ≤ D^p` per anchor and grade, satisfy
`‖Σ' f‖ + ‖Σ' g‖ ≤ (4/3 + 4κ/9) n Γ̄^b` as soon as `D x ≤ Γ̄/4`, `0 ≤ Γ̄ ≤ 1`.
So `C_rem = 4/3 + 4κ/9` (CP2 (21) with the pending factor `1 + C_res(1+p)^5` dropped: a pending
record of grade `≥ b` is a *word* and is counted in the joint inventory `J10GI.ordw`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL
open scoped Matrix.Norms.L2Operator

namespace QPCI.Sc

variable {L : ℕ}

/-- `Σ_p (1 + κ p) 4^{-p} ≤ 4/3 + 4κ/9` over any finite set of grades. -/
theorem series_le (κ : ℝ) (hκ : 0 ≤ κ) (PP : Finset ℕ) :
    ∑ p ∈ PP, (1 + κ * p) * (1 / 4 : ℝ) ^ p ≤ 4 / 3 + 4 * κ / 9 := by
  have hr : ‖(1 / 4 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have s1 : Summable fun p : ℕ => (1 / 4 : ℝ) ^ p :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have s2 : Summable fun p : ℕ => (p : ℝ) * (1 / 4 : ℝ) ^ p := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hs : Summable fun p : ℕ => (1 + κ * p) * (1 / 4 : ℝ) ^ p := by
    have := s1.add (s2.mul_left κ)
    refine this.congr fun p => ?_
    ring
  have ht : ∑' p : ℕ, (1 + κ * p) * (1 / 4 : ℝ) ^ p = 4 / 3 + 4 * κ / 9 := by
    have e : (fun p : ℕ => (1 + κ * p) * (1 / 4 : ℝ) ^ p) =
        fun p : ℕ => (1 / 4 : ℝ) ^ p + κ * ((p : ℝ) * (1 / 4 : ℝ) ^ p) := by
      funext p; ring
    rw [e, s1.tsum_add (s2.mul_left κ), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      tsum_coe_mul_geometric_of_norm_lt_one hr]
    norm_num
    ring
  rw [← ht]
  exact hs.sum_le_tsum PP (fun p _ =>
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hκ (Nat.cast_nonneg _)))
      (pow_nonneg (by norm_num) _))

/-- **Grouping by anchor and grade** (finite form of CP2 (22)). -/
theorem fin_group {ι κ : Type*} (s : Finset ι) (t : Finset κ) (y : ι → Fin L) (p : ι → ℕ)
    (w : ι → ℝ) (y' : κ → Fin L) (p' : κ → ℕ) (w' : κ → ℝ) {x D : ℝ} (hx : 0 ≤ x)
    (Y : ℕ → Finset (Fin L)) (hY : ∀ i ∈ s, y i ∈ Y (p i)) (hY' : ∀ q ∈ t, y' q ∈ Y (p' q))
    (hinv : ∀ yy pp, (∑ i ∈ s.filter (fun i => (p i, y i) = (pp, yy)), w i) +
      (∑ q ∈ t.filter (fun q => (p' q, y' q) = (pp, yy)), w' q) ≤ D ^ pp) :
    (∑ i ∈ s, w i * x ^ p i) + (∑ q ∈ t, w' q * x ^ p' q) ≤
      ∑ pp ∈ s.image p ∪ t.image p', ((Y pp).card : ℝ) * (D ^ pp * x ^ pp) := by
  set PP := s.image p ∪ t.image p'
  set T := PP ×ˢ (Finset.univ : Finset (Fin L))
  have m1 : ∀ i ∈ s, (p i, y i) ∈ T := fun i hi =>
    Finset.mem_product.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem p hi), Finset.mem_univ _⟩
  have m2 : ∀ q ∈ t, (p' q, y' q) ∈ T := fun q hq =>
    Finset.mem_product.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem p' hq),
      Finset.mem_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to m1, ← Finset.sum_fiberwise_of_maps_to m2,
    ← Finset.sum_add_distrib]
  have step : ∀ pr ∈ T, (∑ i ∈ s.filter (fun i => (p i, y i) = pr), w i * x ^ p i) +
      (∑ q ∈ t.filter (fun q => (p' q, y' q) = pr), w' q * x ^ p' q) ≤
      x ^ pr.1 * (if pr.2 ∈ Y pr.1 then D ^ pr.1 else 0) := by
    intro pr _
    have e1 : ∑ i ∈ s.filter (fun i => (p i, y i) = pr), w i * x ^ p i =
        x ^ pr.1 * ∑ i ∈ s.filter (fun i => (p i, y i) = pr), w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      rw [← this]; ring
    have e2 : ∑ q ∈ t.filter (fun q => (p' q, y' q) = pr), w' q * x ^ p' q =
        x ^ pr.1 * ∑ q ∈ t.filter (fun q => (p' q, y' q) = pr), w' q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := (Finset.mem_filter.1 hq).2
      rw [← this]; ring
    rw [e1, e2, ← mul_add]
    have hxp : 0 ≤ x ^ pr.1 := pow_nonneg hx _
    split_ifs with hm
    · exact mul_le_mul_of_nonneg_left (hinv pr.2 pr.1) hxp
    · have z1 : s.filter (fun i => (p i, y i) = pr) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi he
        apply hm; rw [← he]; exact hY i hi
      have z2 : t.filter (fun q => (p' q, y' q) = pr) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq he
        apply hm; rw [← he]; exact hY' q hq
      simp only [z1, z2, Finset.sum_empty, add_zero, mul_zero, le_refl]
  refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun pp _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The tail (CP2 (22))** for two families with a joint inventory. -/
theorem tail_tsum {ι κ : Type*} (f : ι → Op L) (g : κ → Op L) (hf : Summable fun i => ‖f i‖)
    (hg : Summable fun q => ‖g q‖) (y : ι → Fin L) (p : ι → ℕ) (w : ι → ℝ) (y' : κ → Fin L)
    (p' : κ → ℕ) (w' : κ → ℝ) {x D Gb κc : ℝ} {b n : ℕ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    (hDx : D * x ≤ Gb / 4) (hG1 : Gb ≤ 1) (hκ : 0 ≤ κc) (Y : ℕ → Finset (Fin L))
    (hnf : ∀ i, f i ≠ 0 → b ≤ p i ∧ ‖f i‖ ≤ w i * x ^ p i ∧ y i ∈ Y (p i))
    (hng : ∀ q, g q ≠ 0 → b ≤ p' q ∧ ‖g q‖ ≤ w' q * x ^ p' q ∧ y' q ∈ Y (p' q))
    (hinv : ∀ yy pp (s : Finset ι) (t : Finset κ), (∀ i ∈ s, f i ≠ 0 ∧ y i = yy ∧ p i = pp) →
      (∀ q ∈ t, g q ≠ 0 ∧ y' q = yy ∧ p' q = pp) → (∑ i ∈ s, w i) + (∑ q ∈ t, w' q) ≤ D ^ pp)
    (hY : ∀ pp, ((Y pp).card : ℝ) ≤ n * (1 + κc * pp)) :
    ‖∑' i, f i‖ + ‖∑' q, g q‖ ≤ (4 / 3 + 4 * κc / 9) * n * Gb ^ b := by
  set X := (4 / 3 + 4 * κc / 9) * n * Gb ^ b with hXdef
  have hG0 : 0 ≤ Gb := by
    have : 0 ≤ D * x := mul_nonneg hD hx
    linarith
  -- the finite bound
  have fin : ∀ (s : Finset ι) (t : Finset κ), (∑ i ∈ s, ‖f i‖) + (∑ q ∈ t, ‖g q‖) ≤ X := by
    intro s t
    set s' := s.filter (fun i => f i ≠ 0)
    set t' := t.filter (fun q => g q ≠ 0)
    have r1 : ∑ i ∈ s, ‖f i‖ = ∑ i ∈ s', ‖f i‖ := by
      rw [Finset.sum_filter_of_ne]; intro i _ h0 hf0; apply h0; rw [hf0, norm_zero]
    have r2 : ∑ q ∈ t, ‖g q‖ = ∑ q ∈ t', ‖g q‖ := by
      rw [Finset.sum_filter_of_ne]; intro q _ h0 hg0; apply h0; rw [hg0, norm_zero]
    rw [r1, r2]
    have b1 : ∑ i ∈ s', ‖f i‖ ≤ ∑ i ∈ s', w i * x ^ p i :=
      Finset.sum_le_sum fun i hi => (hnf i (Finset.mem_filter.1 hi).2).2.1
    have b2 : ∑ q ∈ t', ‖g q‖ ≤ ∑ q ∈ t', w' q * x ^ p' q :=
      Finset.sum_le_sum fun q hq => (hng q (Finset.mem_filter.1 hq).2).2.1
    have grp := fin_group s' t' y p w y' p' w' hx Y
      (fun i hi => (hnf i (Finset.mem_filter.1 hi).2).2.2)
      (fun q hq => (hng q (Finset.mem_filter.1 hq).2).2.2)
      (fun yy pp => hinv yy pp _ _
        (fun i hi => by
          have := (Finset.mem_filter.1 hi).2
          exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2,
            (Prod.ext_iff.1 this).2, (Prod.ext_iff.1 this).1⟩)
        (fun q hq => by
          have := (Finset.mem_filter.1 hq).2
          exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2,
            (Prod.ext_iff.1 this).2, (Prod.ext_iff.1 this).1⟩))
    refine (add_le_add b1 b2).trans (grp.trans ?_)
    set PP := s'.image p ∪ t'.image p'
    have hPPb : ∀ pp ∈ PP, b ≤ pp := by
      intro pp hpp
      rcases Finset.mem_union.1 hpp with h1 | h1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
        exact (hnf i (Finset.mem_filter.1 hi).2).1
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
        exact (hng q (Finset.mem_filter.1 hq).2).1
    have each : ∀ pp ∈ PP, ((Y pp).card : ℝ) * (D ^ pp * x ^ pp) ≤
        (n * Gb ^ b) * ((1 + κc * pp) * (1 / 4 : ℝ) ^ pp) := by
      intro pp hpp
      have hDxp : D ^ pp * x ^ pp ≤ Gb ^ b * (1 / 4 : ℝ) ^ pp := by
        rw [← mul_pow]
        calc (D * x) ^ pp ≤ (Gb / 4) ^ pp := pow_le_pow_left₀ (mul_nonneg hD hx) hDx pp
          _ = Gb ^ pp * (1 / 4 : ℝ) ^ pp := by rw [div_eq_mul_one_div, mul_pow]
          _ ≤ Gb ^ b * (1 / 4 : ℝ) ^ pp := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hG0 hG1 (hPPb pp hpp)) (pow_nonneg (by norm_num) _)
      calc ((Y pp).card : ℝ) * (D ^ pp * x ^ pp) ≤ (n * (1 + κc * pp)) *
            (Gb ^ b * (1 / 4 : ℝ) ^ pp) :=
            mul_le_mul (hY pp) hDxp (mul_nonneg (pow_nonneg hD _) (pow_nonneg hx _))
              (mul_nonneg (Nat.cast_nonneg _)
                (add_nonneg zero_le_one (mul_nonneg hκ (Nat.cast_nonneg _))))
        _ = (n * Gb ^ b) * ((1 + κc * pp) * (1 / 4 : ℝ) ^ pp) := by ring
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum, hXdef]
    have h0 : (0 : ℝ) ≤ n * Gb ^ b := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hG0 _)
    rw [mul_assoc (4 / 3 + 4 * κc / 9), mul_comm (4 / 3 + 4 * κc / 9)]
    exact mul_le_mul_of_nonneg_left (series_le κc hκ PP) h0
  -- pass to the tsums
  have t1 : ∀ t : Finset κ, ∑' i, ‖f i‖ ≤ X - ∑ q ∈ t, ‖g q‖ := fun t =>
    hf.tsum_le_of_sum_le fun s => by linarith [fin s t]
  have t2 : ∑' q, ‖g q‖ ≤ X - ∑' i, ‖f i‖ :=
    hg.tsum_le_of_sum_le fun t => by linarith [t1 t]
  have n1 := norm_tsum_le_tsum_norm hf
  have n2 := norm_tsum_le_tsum_norm hg
  linarith

end QPCI.Sc
