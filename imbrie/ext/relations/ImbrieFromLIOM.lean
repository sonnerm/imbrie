import imbrie.ext.properties.Imbrie
import imbrie.ext.weak_link.Locality

/-!
# Inverse locality of a LIOM witness

The forward tails of the l-bits at the sites outside a ball control the inverse
dressing of every observable supported well inside it: the truncation error of
U A U† is a sum of commutators with exterior Pauli operators, and each of them
equals a commutator of A with a forward l-bit.

* `MBL.LIOMWitness.inverse_locality`: for any LIOM witness, observables
  supported in the radius-R ball have inverse tails of order e^{-(r-R)/(2ξ)}
  outside an event whose probability decays exponentially in r-R.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL.Imbrie

/-! ### Fixed points of the partial trace -/

theorem localize_idem {L : ℕ} (S : Finset (Fin L)) (A : Op L) :
    localize S (localize S A) = localize S A :=
  WeakLink.localize_eq_of_commute _ S fun y hy Q => (MFI.supportedOn_localize S A y hy Q).symm

/-- A fixed point has no matrix elements between labels that differ off S. -/
theorem fixed_apply_eq_zero {L : ℕ} {S : Finset (Fin L)} {A : Op L} (hA : localize S A = A)
    {s t : Config L} {j : Fin L} (hj : j ∉ S) (hst : s j ≠ t j) : A s t = 0 := by
  rw [← hA]
  have h : ¬ ∀ k, k ∉ S → s k = t k := fun h => hst (h j hj)
  simp [localize, h]

/-- The matrix elements of a fixed point depend only on the labels inside S. -/
theorem fixed_apply_congr {L : ℕ} {S : Finset (Fin L)} {A : Op L} (hA : localize S A = A)
    {s t s' t' : Config L} (hs : ∀ k ∈ S, s k = s' k) (ht : ∀ k ∈ S, t k = t' k)
    (h : ∀ k, k ∉ S → s k = t k) (h' : ∀ k, k ∉ S → s' k = t' k) : A s t = A s' t' := by
  rw [← hA]
  have e1 (w : Config L) : splice S s w = splice S s' w := by
    funext k
    by_cases hk : k ∈ S <;> simp [splice, hk, hs]
  have e2 (w : Config L) : splice S t w = splice S t' w := by
    funext k
    by_cases hk : k ∈ S <;> simp [splice, hk, ht]
  simp only [localize, Matrix.of_apply, eq_true h, eq_true h', ↓reduceIte, e1, e2]

theorem mul_apply_of_fixed {L : ℕ} {S T : Finset (Fin L)} (hd : Disjoint S T) {A B : Op L}
    (hA : localize S A = A) (hB : localize T B = B) (s t : Config L) :
    (A * B) s t = A s (splice S t s) * B (splice S t s) t := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single _ (fun u _ hu => ?_) (by simp)
  by_cases h : ∀ k, k ∉ S → s k = u k
  · obtain ⟨k, hk, hne⟩ : ∃ k ∈ S, u k ≠ t k := by
      by_contra! hc
      apply hu
      funext k
      by_cases hk : k ∈ S
      · simp [splice, hk, hc k hk]
      · simp [splice, hk, (h k hk).symm]
    rw [fixed_apply_eq_zero hB (Finset.disjoint_left.mp hd hk) hne, mul_zero]
  · obtain ⟨k, hk, hne⟩ : ∃ k, k ∉ S ∧ s k ≠ u k := by simpa using h
    rw [fixed_apply_eq_zero hA hk hne, zero_mul]

/-- Fixed points of the partial traces onto disjoint regions commute. -/
theorem commute_of_fixed_disjoint {L : ℕ} {S T : Finset (Fin L)} (hd : Disjoint S T)
    {A B : Op L} (hA : localize S A = A) (hB : localize T B = B) : Commute A B := by
  classical
  show A * B = B * A
  ext s t
  rw [mul_apply_of_fixed hd hA hB, mul_apply_of_fixed hd.symm hB hA]
  by_cases h : ∀ k, k ∉ S → k ∉ T → s k = t k
  · rw [mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply fixed_apply_congr hB
      · intro k hk
        simp [splice, Finset.disjoint_right.mp hd hk]
      · intro k hk
        simp [splice, hk]
      · intro k hk
        by_cases hS : k ∈ S
        · simp [splice, hS]
        · simp [splice, hS, h k hS hk]
      · intro k hk
        simp [splice, hk]
    · apply fixed_apply_congr hA
      · intro k hk
        simp [splice, Finset.disjoint_left.mp hd hk]
      · intro k hk
        simp [splice, hk]
      · intro k hk
        simp [splice, hk]
      · intro k hk
        by_cases hT : k ∈ T
        · simp [splice, hT]
        · simp [splice, hT, h k hk hT]
  · obtain ⟨k, hkS, hkT, hne⟩ : ∃ k, k ∉ S ∧ k ∉ T ∧ s k ≠ t k := by simpa using h
    rw [fixed_apply_eq_zero hB (j := k) hkT (by simpa [splice, hkS] using hne), mul_zero,
      fixed_apply_eq_zero hA (j := k) hkS (by simpa [splice, hkT] using hne), mul_zero]

/-! ### Exterior commutators of an inversely dressed observable -/

/-- A commutator with a bare Pauli operator in the eigenbasis is a commutator
with the forward l-bit in the physical basis. -/
theorem opNorm_inEigenbasis_bracket {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (A : Op L)
    (j : Fin L) (b : Fin 3) :
    opNorm (inEigenbasis U A * siteOp j (pauli b) - siteOp j (pauli b) * inEigenbasis U A) =
      ‖A * lbit U j b - lbit U j b * A‖ := by
  have h1 : (U : Op L) * star (U : Op L) = 1 := Unitary.coe_mul_star_self U
  have e : inEigenbasis U A * siteOp j (pauli b) - siteOp j (pauli b) * inEigenbasis U A =
      (U : Op L) * (A * lbit U j b - lbit U j b * A) * star (U : Op L) := by
    have e1 : (U : Op L) * (A * lbit U j b) * star (U : Op L) =
        (U : Op L) * A * star (U : Op L) * siteOp j (pauli b) * ((U : Op L) * star (U : Op L)) := by
      simp only [lbit, mul_assoc]
    have e2 : (U : Op L) * (lbit U j b * A) * star (U : Op L) =
        ((U : Op L) * star (U : Op L)) * siteOp j (pauli b) * ((U : Op L) * A * star (U : Op L)) := by
      simp only [lbit, mul_assoc]
    rw [mul_sub, sub_mul, e1, e2, h1, mul_one, one_mul]
    rfl
  rw [MFI.opNorm_eq, e, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

/-- An observable in the radius-R ball about i almost commutes with a forward
l-bit whose site is farther than n + R from i. -/
theorem norm_bracket_lbit_le {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (i j : Fin L)
    (b : Fin 3) {R n : ℕ} (hn : n + R < Nat.dist i j) {A : Op L}
    (hA : localize (ball i R) A = A) (hA1 : opNorm A ≤ 1) :
    ‖A * lbit U j b - lbit U j b * A‖ ≤ 2 * tail U j b n := by
  have hd : Disjoint (ball i R) (ball j n) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    unfold Nat.dist at hn
    omega
  have hc : Commute A (localize (ball j n) (lbit U j b)) :=
    commute_of_fixed_disjoint hd hA (localize_idem _ _)
  have e : A * lbit U j b - lbit U j b * A =
      A * (lbit U j b - localize (ball j n) (lbit U j b)) -
        (lbit U j b - localize (ball j n) (lbit U j b)) * A := by
    rw [mul_sub, sub_mul, hc.eq]
    abel
  have hA1' : ‖A‖ ≤ 1 := hA1
  have ht : tail U j b n = ‖lbit U j b - localize (ball j n) (lbit U j b)‖ := rfl
  rw [e, ht]
  have hx := norm_nonneg (lbit U j b - localize (ball j n) (lbit U j b))
  calc _ ≤ ‖A * (lbit U j b - localize (ball j n) (lbit U j b))‖ +
        ‖(lbit U j b - localize (ball j n) (lbit U j b)) * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖lbit U j b - localize (ball j n) (lbit U j b)‖ +
        ‖lbit U j b - localize (ball j n) (lbit U j b)‖ * ‖A‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by nlinarith [mul_le_of_le_one_left hx hA1']

/-- Number of sites strictly between j and the radius-R ball about i. -/
def depth {L : ℕ} (i j : Fin L) (R : ℕ) : ℕ := Nat.dist i j - (R + 1)

/-- The inverse tail of a local observable is at most the sum, over exterior
sites, of the forward tails at the depth of each site. -/
theorem observableTail_le_sum {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L)
    {R r : ℕ} (hR : R ≤ r) (f : Fin L → ℝ)
    (hf : ∀ j, j ∉ ball i r → ∀ b, 2 * tail U j b (depth i j R) ≤ f j)
    {A : Op L} (hA : localize (ball i R) A = A) (hA1 : opNorm A ≤ 1) :
    observableTail U i A r ≤ ∑ j ∈ (ball i r)ᶜ, f j := by
  unfold observableTail
  refine Anderson.opNorm_sub_localize_le (ball i r) (inEigenbasis U A) f fun j hj => ?_
  have hn : depth i j R + R < Nat.dist i j := by
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    unfold depth Nat.dist
    omega
  constructor <;>
  · rw [opNorm_inEigenbasis_bracket]
    exact (norm_bracket_lbit_le U i j _ hn hA hA1).trans (hf j hj _)

/-- At most two exterior sites have each depth, and the depths start at r - R. -/
theorem sum_depth_pow_le {L : ℕ} (i : Fin L) {R r : ℕ} (hR : R ≤ r) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ j ∈ (ball i r)ᶜ, x ^ depth i j R ≤ 2 * (x ^ (r - R) / (1 - x)) := by
  classical
  have key : ∀ F : Finset (Fin L), (∀ j ∈ F, r - R ≤ depth i j R) →
      (∀ j ∈ F, ∀ k ∈ F, depth i j R = depth i k R → j = k) →
      ∑ j ∈ F, x ^ depth i j R ≤ x ^ (r - R) / (1 - x) := by
    intro F hF hinj
    calc ∑ j ∈ F, x ^ depth i j R = ∑ n ∈ F.image (fun j => depth i j R), x ^ n :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ Finset.Ico (r - R) L, x ^ n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
            rw [Finset.mem_Ico]
            refine ⟨hF j hj, ?_⟩
            have := i.isLt
            have := j.isLt
            unfold depth Nat.dist
            omega
          · intros
            positivity
      _ ≤ _ := geom_sum_Ico_le_of_lt_one hx0 hx1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j.val < i.val), two_mul]
  refine add_le_add (key _ ?_ ?_) (key _ ?_ ?_)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj
    unfold depth Nat.dist
    omega
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj hk
    unfold depth Nat.dist at hjk
    apply Fin.ext
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj
    unfold depth Nat.dist
    omega
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj hk
    unfold depth Nat.dist at hjk
    apply Fin.ext
    omega

/-! ### Decay per site at half the LIOM rate -/

/-- The factor e^{-1/(2ξ)} by which the bounds decay per site. -/
def rate (ξ : ℝ) : ℝ := Real.exp (-(1 / (2 * ξ)))

theorem rate_pos (ξ : ℝ) : 0 < rate ξ := Real.exp_pos _

theorem rate_lt_one {ξ : ℝ} (hξ : 0 < ξ) : rate ξ < 1 := by
  have h0 : 0 < 1 / (2 * ξ) := by positivity
  calc rate ξ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem exp_mul_rate_sq {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    Real.exp ((n : ℝ) / ξ) * (rate ξ ^ n * rate ξ ^ n) = 1 := by
  unfold rate
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  have h : (n : ℝ) / ξ + ((n : ℝ) * -(1 / (2 * ξ)) + (n : ℝ) * -(1 / (2 * ξ))) = 0 := by
    field_simp
    ring
  rw [h, Real.exp_zero]

end MBL.Imbrie

namespace MBL

open Imbrie

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Inverse locality from forward LIOM tails. With m a typical size of the
localization constants, every observable in the radius-R ball about i has
inverse tail of order m e^{-(r-R)/(2ξ)} at each radius r ≥ R, outside an event
of probability of order K m^{-α} e^{-α(r-R)/(2ξ)}. The event does not depend on
the observable, and no conservation is used. -/
theorem LIOMWitness.inverse_locality {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}
    (w : LIOMWitness μ H) {m : ℝ} (hm : 0 < m) (L : ℕ) (i : Fin L) {R r : ℕ} (hR : R ≤ r) :
    ∃ bad : Set Ω, MeasurableSet bad ∧
      μ bad ≤ ENNReal.ofReal (2 * (max w.K 0 * m ^ (-w.α)) *
        ((rate w.ξ ^ w.α) ^ (r - R) / (1 - rate w.ξ ^ w.α))) ∧
      ∀ ω ∉ bad, ∀ A : Op L, localize (ball i R) A = A → opNorm A ≤ 1 →
        observableTail (w.U L ω) i A r ≤ 4 * m * (rate w.ξ ^ (r - R) / (1 - rate w.ξ)) := by
  classical
  have hq0 : 0 < rate w.ξ := rate_pos _
  have hq1 : rate w.ξ < 1 := rate_lt_one w.ξ_pos
  have hx0 : 0 ≤ rate w.ξ ^ w.α := Real.rpow_nonneg hq0.le _
  have hx1 : rate w.ξ ^ w.α < 1 := Real.rpow_lt_one hq0.le hq1 w.α_pos
  have hc0 : 0 ≤ max w.K 0 * m ^ (-w.α) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hm.le _)
  let E : Fin L → Set Ω := fun j => {ω | ∃ (a : Fin 3) (n : ℕ),
    m / rate w.ξ ^ depth i j R < Real.exp ((n : ℝ) / w.ξ) * tail (w.U L ω) j a n}
  have hE : ∀ j, μ (E j) ≤
      ENNReal.ofReal (max w.K 0 * m ^ (-w.α) * (rate w.ξ ^ w.α) ^ depth i j R) := by
    intro j
    have hM : 0 < m / rate w.ξ ^ depth i j R := div_pos hm (pow_pos hq0 _)
    refine (w.tail_bound L j _ hM).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (m / rate w.ξ ^ depth i j R) ^ (-w.α) =
        m ^ (-w.α) * (rate w.ξ ^ w.α) ^ depth i j R := by
      rw [Real.div_rpow hm.le (pow_nonneg hq0.le _), Real.rpow_neg (pow_nonneg hq0.le _),
        div_inv_eq_mul, ← Real.rpow_natCast_mul hq0.le, mul_comm (_ : ℝ) w.α,
        Real.rpow_mul_natCast hq0.le]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm.le _))
      (pow_nonneg hx0 _)
  refine ⟨toMeasurable μ (⋃ j ∈ (ball i r)ᶜ, E j), measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    calc μ (⋃ j ∈ (ball i r)ᶜ, E j) ≤ ∑ j ∈ (ball i r)ᶜ, μ (E j) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ (ball i r)ᶜ,
            ENNReal.ofReal (max w.K 0 * m ^ (-w.α) * (rate w.ξ ^ w.α) ^ depth i j R) :=
          Finset.sum_le_sum fun j _ => hE j
      _ = ENNReal.ofReal (∑ j ∈ (ball i r)ᶜ,
            max w.K 0 * m ^ (-w.α) * (rate w.ξ ^ w.α) ^ depth i j R) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hc0 (pow_nonneg hx0 _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [← Finset.mul_sum]
          calc _ ≤ max w.K 0 * m ^ (-w.α) *
                (2 * ((rate w.ξ ^ w.α) ^ (r - R) / (1 - rate w.ξ ^ w.α))) :=
                mul_le_mul_of_nonneg_left (sum_depth_pow_le i hR hx0 hx1) hc0
            _ = _ := by ring)
  · intro ω hω A hA hA1
    have ht : ∀ j, j ∉ ball i r → ∀ b,
        2 * tail (w.U L ω) j b (depth i j R) ≤ 2 * m * rate w.ξ ^ depth i j R := by
      intro j hj b
      have h2 : Real.exp ((depth i j R : ℝ) / w.ξ) * tail (w.U L ω) j b (depth i j R) ≤
          m / rate w.ξ ^ depth i j R :=
        not_lt.mp fun hlt => hω (subset_toMeasurable _ _
          (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)) ⟨b, _, hlt⟩))
      have h3 := exp_mul_rate_sq w.ξ_pos (depth i j R)
      have hqn : 0 < rate w.ξ ^ depth i j R := pow_pos hq0 _
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hqn.le hqn.le)
      have h5 : m / rate w.ξ ^ depth i j R * (rate w.ξ ^ depth i j R * rate w.ξ ^ depth i j R) =
          m * rate w.ξ ^ depth i j R := by
        field_simp
      have h6 : Real.exp ((depth i j R : ℝ) / w.ξ) * tail (w.U L ω) j b (depth i j R) *
          (rate w.ξ ^ depth i j R * rate w.ξ ^ depth i j R) =
          tail (w.U L ω) j b (depth i j R) := by
        rw [mul_right_comm, h3, one_mul]
      linarith
    calc observableTail (w.U L ω) i A r
        ≤ ∑ j ∈ (ball i r)ᶜ, 2 * m * rate w.ξ ^ depth i j R :=
          observableTail_le_sum _ i hR _ ht hA hA1
      _ = 2 * m * ∑ j ∈ (ball i r)ᶜ, rate w.ξ ^ depth i j R := by rw [Finset.mul_sum]
      _ ≤ 2 * m * (2 * (rate w.ξ ^ (r - R) / (1 - rate w.ξ))) :=
          mul_le_mul_of_nonneg_left (sum_depth_pow_le i hR hq0.le hq1) (by positivity)
      _ = _ := by ring

end MBL
