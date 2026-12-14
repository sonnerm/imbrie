import imbrie.ConnectorGradedBridge2
import imbrie.IntervalGradedGapBound

/-! # The reserve of the connector-graded surrogate: Hermiticity and the anchored split

First part of the split asked for by `Bridge.certificate_of_split` (see `reserve_split.md`).
This file is generic; the run enters only in the last section (Hermiticity of the reserve).

* `hpart`: the Hermitian part of an operator; it keeps supports and does not increase norms.
* `sum_farCost`: for a site `x`, the sum over all anchors `z` of
  `exp (−max (r+2) (dist x z + 1))` is at most `(2r+5)·e^(−(r+2))`, whatever the volume.
* `anchored_split`: a finite family of Hermitian operators `X j`, each with an expansion
  anchored at a site `z j` at weight `1` and mass `b j`, such that the masses anchored at any
  one site add up to at most `B`, splits as `P.total + R.total` with every term of `P`
  Hermitian and inside the ball of radius `r` around the anchor of a nonzero `X j`, and
  `R.Bounded 0 ((2r+5)·e^(−(r+2))·B)`. The bound does not depend on the number of anchors.
* `defectRows_sym`, `defectOp_herm`, `defectSum_herm`, `carry_herm`, `preserve_herm`: the
  defect rows are symmetric under the flip, so the defect, its image under `f(ad_S)`, every
  transported newborn defect and the reserve are Hermitian, at every sample.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Reserve
open IntervalGraded (Reads)
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Bridge

variable {L N : ℕ}

theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-! ## The Hermitian part -/

/-- The Hermitian part `(T + T†)/2`. -/
def hpart (T : Op L) : Op L := (1/2 : ℂ) • (T + star T)

theorem hpart_herm (T : Op L) : (hpart T).IsHermitian := by
  unfold hpart
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_smul, star_add, star_star,
    add_comm]
  congr 1
  simp

theorem hpart_of_herm {T : Op L} (h : T.IsHermitian) : hpart T = T := by
  unfold hpart
  rw [Matrix.star_eq_conjTranspose, h.eq, ← two_smul ℂ T, smul_smul]
  norm_num

theorem hpart_zero : hpart (0 : Op L) = 0 := by simp [hpart]

theorem hpart_norm (T : Op L) : ‖hpart T‖ ≤ ‖T‖ := by
  unfold hpart
  rw [norm_smul]
  have h := norm_add_le T (star T)
  rw [norm_star] at h
  have e : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  rw [e]
  linarith [norm_nonneg T]

theorem hpart_sum {α : Type*} (s : Finset α) (f : α → Op L) :
    hpart (∑ i ∈ s, f i) = ∑ i ∈ s, hpart (f i) := by
  simp only [hpart, star_sum, ← sum_add_distrib, smul_sum]

theorem hpart_supported {S : Region L} {T : Op L} (h : MFI.SupportedOn S T) :
    MFI.SupportedOn S (hpart T) := by
  intro j hj P
  have a := h j hj P
  have b := (h j hj (star P)).star_star
  rw [MFI.star_siteOp, star_star] at b
  exact (a.add_right b).smul_right _

/-! ## The geometric sum over anchors -/

/-- The factor by which a term anchored at `z`, reaching `x` and leaving the ball of radius
`r` around `z`, is suppressed at weight `1`: it has at least `max (r+2) (dist x z + 1)`
sites. -/
def farCost (r : ℕ) (x z : Fin L) : ℝ :=
  Real.exp (-((max (r+2) (Nat.dist x.val z.val + 1) : ℕ) : ℝ))

/-- An interval through `z` and `x` that leaves the ball of radius `r` around `z`. -/
theorem far_card {S : Region L} {x z : Fin L} {r : ℕ}
    (ints : ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S) (hz : z ∈ S) (hx : x ∈ S)
    (out : ¬ S ⊆ ball z r) : max (r+2) (Nat.dist x.val z.val + 1) ≤ S.card := by
  obtain ⟨w, hw, far⟩ := Finset.not_subset.mp out
  have zw := card_le_card (ints z hz w hw)
  have wz := card_le_card (ints w hw z hz)
  have zx := card_le_card (ints z hz x hx)
  have xz := card_le_card (ints x hx z hz)
  rw [Fin.card_Icc] at zw wz zx xz
  simp only [ball, mem_filter, mem_univ, true_and] at far
  simp only [Nat.dist]
  omega

theorem exp_neg_nat_le (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (1/2 : ℝ) ^ m := by
  have e : Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])

theorem half_sum_le {α : Type*} (s : Finset α) (g : α → ℕ) (inj : Set.InjOn g s) :
    ∑ a ∈ s, (1/2 : ℝ) ^ g a ≤ 2 := by
  rw [← sum_image (f := fun n => (1/2 : ℝ) ^ n) inj]
  calc _ ≤ ∑' n : ℕ, (1/2 : ℝ) ^ n :=
        summable_geometric_two.sum_le_tsum _ (fun n _ => by positivity)
    _ = 2 := tsum_geometric_two

/-- **The sum over anchors.** Whatever the volume, the suppression factors of all anchors,
seen from one site, add up to at most `(2r+5)·e^(−(r+2))`. -/
theorem sum_farCost (r : ℕ) (x : Fin L) :
    ∑ z : Fin L, farCost r x z ≤ (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) := by
  let s₁ : Finset (Fin L) := univ.filter fun z => x.val + (r+2) ≤ z.val
  let s₂ : Finset (Fin L) := univ.filter fun z => z.val + (r+2) ≤ x.val
  let b (z : Fin L) : ℝ := if z ∈ s₁ then (1/2) * (1/2 : ℝ) ^ (z.val - (x.val + (r+2))) else 0
  let c (z : Fin L) : ℝ := if z ∈ s₂ then (1/2) * (1/2 : ℝ) ^ (x.val - (z.val + (r+2))) else 0
  let a (z : Fin L) : ℝ := if z ∈ ball x (r+1) then 1 else 0
  have b0 (z : Fin L) : 0 ≤ b z := by simp only [b]; split <;> positivity
  have c0 (z : Fin L) : 0 ≤ c z := by simp only [c]; split <;> positivity
  have E0 : 0 < Real.exp (-((r : ℝ) + 2)) := Real.exp_pos _
  have point (z : Fin L) : farCost r x z ≤ Real.exp (-((r : ℝ) + 2)) * (a z + b z + c z) := by
    unfold farCost
    by_cases near : z ∈ ball x (r+1)
    · have hn := near
      simp only [ball, mem_filter, mem_univ, true_and] at hn
      have m : max (r+2) (Nat.dist x.val z.val + 1) = r+2 := by
        simp only [Nat.dist]
        omega
      rw [m]
      have one : (1:ℝ) ≤ a z + b z + c z := by
        simp only [a, near, ↓reduceIte]
        linarith [b0 z, c0 z]
      calc Real.exp (-((r+2 : ℕ) : ℝ)) = Real.exp (-((r : ℝ) + 2)) * 1 := by
            rw [mul_one]; push_cast; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left one E0.le
    · have hn := near
      simp only [ball, mem_filter, mem_univ, true_and] at hn
      rcases Nat.lt_or_ge x.val z.val with lt | ge
      · have mem : z ∈ s₁ := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have m : max (r+2) (Nat.dist x.val z.val + 1) =
            (r+2) + ((z.val - (x.val + (r+2))) + 1) := by
          simp only [Nat.dist]
          omega
        rw [m]
        have split : Real.exp (-(((r+2) + ((z.val - (x.val + (r+2))) + 1) : ℕ) : ℝ)) =
            Real.exp (-((r : ℝ) + 2)) *
              Real.exp (-(((z.val - (x.val + (r+2))) + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [split]
        refine mul_le_mul_of_nonneg_left ?_ E0.le
        have a0 : 0 ≤ a z := by simp only [a]; split <;> positivity
        have : Real.exp (-(((z.val - (x.val + (r+2))) + 1 : ℕ) : ℝ)) ≤ b z := by
          simp only [b, mem, ↓reduceIte]
          refine (exp_neg_nat_le _).trans_eq ?_
          rw [pow_succ]
          ring
        linarith [c0 z]
      · have mem : z ∈ s₂ := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have m : max (r+2) (Nat.dist x.val z.val + 1) =
            (r+2) + ((x.val - (z.val + (r+2))) + 1) := by
          simp only [Nat.dist]
          omega
        rw [m]
        have split : Real.exp (-(((r+2) + ((x.val - (z.val + (r+2))) + 1) : ℕ) : ℝ)) =
            Real.exp (-((r : ℝ) + 2)) *
              Real.exp (-(((x.val - (z.val + (r+2))) + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [split]
        refine mul_le_mul_of_nonneg_left ?_ E0.le
        have a0 : 0 ≤ a z := by simp only [a]; split <;> positivity
        have : Real.exp (-(((x.val - (z.val + (r+2))) + 1 : ℕ) : ℝ)) ≤ c z := by
          simp only [c, mem, ↓reduceIte]
          refine (exp_neg_nat_le _).trans_eq ?_
          rw [pow_succ]
          ring
        linarith [b0 z]
  have sa : ∑ z, a z ≤ 2 * (r : ℝ) + 3 := by
    simp only [a]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
    have := MFI.card_ball_le x (r+1)
    have c' : ((ball x (r+1)).card : ℝ) ≤ ((2 * (r+1) + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at c'
    linarith
  have sb : ∑ z, b z ≤ 1 := by
    simp only [b]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    have := half_sum_le s₁ (fun z => z.val - (x.val + (r+2))) (by
      intro u hu v hv e
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      exact Fin.ext (by simp only at e; omega))
    linarith
  have sc : ∑ z, c z ≤ 1 := by
    simp only [c]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    have := half_sum_le s₂ (fun z => x.val - (z.val + (r+2))) (by
      intro u hu v hv e
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      exact Fin.ext (by simp only at e; omega))
    linarith
  calc ∑ z, farCost r x z ≤ ∑ z, Real.exp (-((r : ℝ) + 2)) * (a z + b z + c z) :=
        sum_le_sum fun z _ => point z
    _ = Real.exp (-((r : ℝ) + 2)) * (∑ z, a z + ∑ z, b z + ∑ z, c z) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ Real.exp (-((r : ℝ) + 2)) * (2 * (r : ℝ) + 5) :=
        mul_le_mul_of_nonneg_left (by linarith) E0.le
    _ = _ := mul_comm _ _

theorem farCost_nonneg (r : ℕ) (x z : Fin L) : 0 ≤ farCost r x z := (Real.exp_pos _).le

/-! ## The split of a family of anchored expansions -/

section Split
variable {J : Type} [Fintype J]

/-- **The anchored split.** `X j` are Hermitian operators, each with an expansion anchored at
`z j` at weight `1` with mass `b j`; `B` bounds the mass anchored at any one site. Then the
sum splits into a bank `P` of Hermitian terms inside the balls of radius `r` around the
anchors of the nonzero `X j`, and a remainder bank `R` whose site mass at weight `0` is at
most `(2r+5)·e^(−(r+2))·B`. Neither the volume nor the number of anchors enters. -/
theorem anchored_split (z : J → Fin L) (b : J → ℝ) (X : J → Op L) (M : Region L) (r : ℕ)
    {B : ℝ} (herm : ∀ j, (X j).IsHermitian) (marks : ∀ j, X j ≠ 0 → z j ∈ M)
    (expn : ∀ j, ObservableExpansion (z j) 1 (b j) (X j))
    (mult : ∀ y : Fin L, (∑ j, if z j = y then b j else 0) ≤ B) :
    ∃ P R : Interaction L (J × Finset (Fin L)),
      P.total + R.total = ∑ j, X j ∧ (∀ c, (P.term c).IsHermitian) ∧
      (∀ c, P.term c ≠ 0 → ∃ i ∈ M, P.region c ⊆ ball i r) ∧
      R.Bounded 0 ((2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) * B) := by
  classical
  choose Y tot ints anch mass using expn
  let P : Interaction L (J × Finset (Fin L)) :=
    { region := fun c => (Y c.1).region c.2
      term := fun c => if X c.1 ≠ 0 ∧ (Y c.1).region c.2 ⊆ ball (z c.1) r then
        hpart ((Y c.1).term c.2) else 0
      supported := fun c => by
        split
        · exact hpart_supported ((Y c.1).supported c.2)
        · exact fun _ _ _ => Commute.zero_right _ }
  let R : Interaction L (J × Finset (Fin L)) :=
    { region := fun c => (Y c.1).region c.2
      term := fun c => if X c.1 ≠ 0 ∧ ¬ (Y c.1).region c.2 ⊆ ball (z c.1) r then
        hpart ((Y c.1).term c.2) else 0
      supported := fun c => by
        split
        · exact hpart_supported ((Y c.1).supported c.2)
        · exact fun _ _ _ => Commute.zero_right _ }
  refine ⟨P, R, ?_, ?_, ?_, ?_⟩
  · have both (c : J × Finset (Fin L)) : P.term c + R.term c =
        if X c.1 ≠ 0 then hpart ((Y c.1).term c.2) else 0 := by
      simp only [P, R]
      by_cases h0 : X c.1 ≠ 0
      · by_cases hs : (Y c.1).region c.2 ⊆ ball (z c.1) r
        · simp [h0, hs]
        · simp [h0, hs]
      · simp [h0]
    unfold Interaction.total
    rw [← sum_add_distrib, sum_congr rfl fun c _ => both c,
      Fintype.sum_prod_type (f := fun c : J × Finset (Fin L) =>
        if X c.1 ≠ 0 then hpart ((Y c.1).term c.2) else 0)]
    refine sum_congr rfl fun j _ => ?_
    change (∑ S, if X j ≠ 0 then hpart ((Y j).term S) else 0) = X j
    by_cases h0 : X j ≠ 0
    · rw [sum_congr rfl fun S _ => ite_pos' h0 _ _, ← hpart_sum]
      change hpart (Y j).total = X j
      rw [tot j, hpart_of_herm (herm j)]
    · rw [sum_congr rfl fun S _ => ite_neg' h0 _ _, sum_const_zero]
      rw [not_not] at h0
      exact h0.symm
  · intro c
    simp only [P]
    split
    · exact hpart_herm _
    · exact Matrix.isHermitian_zero
  · intro c nz
    simp only [P] at nz
    by_cases h : X c.1 ≠ 0 ∧ (Y c.1).region c.2 ⊆ ball (z c.1) r
    · exact ⟨z c.1, marks c.1 h.1, h.2⟩
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at nz
  · intro x
    have term (c : J × Finset (Fin L)) :
        (if x ∈ R.region c then R.weight 0 c else 0) ≤
          farCost r x (z c.1) * (Y c.1).weight 1 c.2 := by
      have rhs0 : 0 ≤ farCost r x (z c.1) * (Y c.1).weight 1 c.2 :=
        mul_nonneg (farCost_nonneg _ _ _) (Interaction.weight_nonneg ..)
      by_cases hx : x ∈ R.region c
      · simp only [hx, ↓reduceIte]
        have w0 : R.weight 0 c = ‖R.term c‖ := by simp [Interaction.weight]
        rw [w0]
        by_cases h : X c.1 ≠ 0 ∧ ¬ (Y c.1).region c.2 ⊆ ball (z c.1) r
        · have e : R.term c = hpart ((Y c.1).term c.2) := ite_pos' h _ _
          rw [e]
          by_cases nz : (Y c.1).term c.2 = 0
          · rw [nz, hpart_zero, norm_zero]
            exact rhs0
          · have big := far_card (ints c.1 c.2 nz) (anch c.1 c.2 nz) hx h.2
            have bigr : ((max (r+2) (Nat.dist x.val (z c.1).val + 1) : ℕ) : ℝ) ≤
                (((Y c.1).region c.2).card : ℝ) := by exact_mod_cast big
            refine (hpart_norm _).trans ?_
            unfold farCost Interaction.weight
            rw [← mul_assoc, ← Real.exp_add]
            have one : (1:ℝ) ≤ Real.exp (-((max (r+2) (Nat.dist x.val (z c.1).val + 1) : ℕ) : ℝ) +
                1 * (((Y c.1).region c.2).card : ℝ)) := Real.one_le_exp (by linarith)
            calc ‖(Y c.1).term c.2‖ = 1 * ‖(Y c.1).term c.2‖ := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right one (norm_nonneg _)
        · have e : R.term c = 0 := ite_neg' h _ _
          rw [e, norm_zero]
          exact rhs0
      · simp only [hx, ↓reduceIte]
        exact rhs0
    have B0 : 0 ≤ B := by
      refine le_trans (sum_nonneg fun j _ => ?_) (mult x)
      split
      · exact (totalMass_nonneg (Y j) 1).trans (mass j)
      · exact le_rfl
    calc (∑ c, if x ∈ R.region c then R.weight 0 c else 0)
        ≤ ∑ c : J × Finset (Fin L), farCost r x (z c.1) * (Y c.1).weight 1 c.2 :=
          sum_le_sum fun c _ => term c
      _ = ∑ j, farCost r x (z j) * totalMass (Y j) 1 := by
          rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun j _ => by rw [totalMass, mul_sum]
      _ ≤ ∑ j, farCost r x (z j) * b j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mass j) (farCost_nonneg _ _ _)
      _ = ∑ j, ∑ y, if z j = y then farCost r x y * b j else 0 :=
          sum_congr rfl fun j _ => by rw [sum_ite_eq]; simp
      _ = ∑ y, farCost r x y * ∑ j, if z j = y then b j else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun y _ => by
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by split <;> simp
      _ ≤ ∑ y, farCost r x y * B :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (mult y) (farCost_nonneg _ _ _)
      _ = (∑ y, farCost r x y) * B := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_farCost r x) B0

end Split

/-! ## Hermiticity of the defect and of the reserve -/

/-- **Defect rows are symmetric under the flip** of their principal, if the rows of the state
are symmetric and the colleague rows antisymmetric (`gap` is odd, so `gap · g` is even). -/
theorem defectRows_sym {F : CFamily L} {hi : ℕ} {X : CState F N} {g : Rows (shells F hi)}
    (hX : CSym F X) (hg : ∀ q, RowAnti ((shells F hi).flip q) (g q))
    (i : (generators F.toFamily hi).Label) :
    RowSym ((generators F.toFamily hi).flip i) (defectRows F hi X g i) := by
  intro s
  change X.rows i.val (s + F.flip i.val) -
      gap X.energy (F.flip i.val) (s + F.flip i.val) * ∑ σ, g ⟨i, σ⟩ (s + F.flip i.val) =
    X.rows i.val s - gap X.energy (F.flip i.val) s * ∑ σ, g ⟨i, σ⟩ s
  have e (σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val)) :
      g ⟨i, σ⟩ (s + F.flip i.val) = -g ⟨i, σ⟩ s := hg ⟨i, σ⟩ s
  rw [hX i.val s, gap_add]
  simp only [e, sum_neg_distrib]
  ring

/-- **The defect of a rotation is Hermitian.** -/
theorem defectOp_herm {F : CFamily L} {hi : ℕ} {X : CState F N} {g : Rows (shells F hi)}
    (hX : CSym F X) (hg : ∀ q, RowAnti ((shells F hi).flip q) (g q)) :
    star (defectOp F hi X g) = defectOp F hi X g := by
  rw [defectOp_eq]
  exact total_herm (defectRows_sym hX hg)

theorem ad_herm {S E : Op L} (hS : star S = -S) (hE : star E = E) : star (ad S E) = ad S E := by
  rw [ad_apply, star_sub, star_mul, star_mul, hS, hE, mul_neg, neg_mul, sub_neg_eq_add,
    neg_add_eq_sub]

theorem ad_pow_herm {S E : Op L} (hS : star S = -S) (hE : star E = E) (n : ℕ) :
    star ((ad S ^ n) E) = (ad S ^ n) E := by
  induction n with
  | zero => simpa using hE
  | succ n ih =>
    rw [pow_succ']
    exact ad_herm hS ih

/-- **`f(ad_S)` of a Hermitian operator is Hermitian** when `S` is skew-Hermitian. -/
theorem defectSum_herm {S E : Op L} (hS : star S = -S) (hE : star E = E) :
    star (defectSum S E) = defectSum S E := by
  unfold defectSum
  rw [tsum_star]
  refine tsum_congr fun n => ?_
  rw [star_smul, ad_pow_herm hS hE]
  congr 1
  simp

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Transport by the surrogate rotations keeps Hermitian operators Hermitian.** -/
theorem carry_herm (m n : ℕ) {X : Op L} (hX : star X = X) :
    star (carry η A γ ω o L N m n X) = carry η A γ ω o L N m n X := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    change star (exp (psurGen η A γ ω o L N (m+n)) * carry η A γ ω o L N m n X *
      exp (-psurGen η A γ ω o L N (m+n))) = exp (psurGen η A γ ω o L N (m+n)) *
        carry η A γ ω o L N m n X * exp (-psurGen η A γ ω o L N (m+n))
    rw [exp_neg_star (psurGen_skew η A γ ω o L N (m+n)), star_mul, star_mul, star_star, ih,
      Matrix.mul_assoc]

/-- **The newborn reserve of every rotation is Hermitian**, at every sample. -/
theorem pdefect_herm (k : ℕ) : star (pdefect η A γ ω o L N k) = pdefect η A γ ω o L N k :=
  defectSum_herm (psurGen_skew η A γ ω o L N k)
    (defectOp_herm (psnap_sym η A γ ω o L N k)
      (pcappedShell_anti (psnap_sym η A γ ω o L N k) (cfamily_maskIn L N k) _ _ _))

/-- **The reserve is Hermitian**, at every sample, for any profile. -/
theorem preserve_herm (k : ℕ) : star (preserve η A γ ω o L N k) = preserve η A γ ω o L N k := by
  induction k with
  | zero => simp [preserve_zero]
  | succ k ih =>
    rw [preserve_succ, star_add, pdefect_herm, exp_neg_star (psurGen_skew η A γ ω o L N k),
      star_mul, star_mul, star_star, ih, Matrix.mul_assoc]

end Run

end ImbrieModel.GraphRotation.ConnectorGraded.Reserve
