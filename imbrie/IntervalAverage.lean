import imbrie.ext.weak_link.Locality
import imbrie.ext.bounded_mbl.InteractionNorm

/-! # The conditional expectation onto a subset of sites, and restriction of interactions

Routine layer `P0` of `imbrie/lla_step_scout.md`.  Everything stays inside `Op L`: the
"average" onto a subinterval `I` is `MBL.localize I`, and the "embedding" of an operator on `I`
is an operator on the box that is `SupportedOn I`.  No `Op n` for a smaller `n` is introduced.

Existing facts cited rather than reproved (names in the statements below):
`MBL.localize_univ`, `Anderson.localize_sub`, `MFI.supportedOn_localize`,
`WeakLink.norm_localize_le`, `WeakLink.norm_sub_localize_le`, `WeakLink.localize_eq_of_commute`.
-/

open Matrix MBL MFI
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ImbrieModel.IntervalAverage

variable {L : ℕ}

/-! ### Supports -/

theorem supportedOn_siteOp {S : Finset (Fin L)} {i : Fin L} (hi : i ∈ S)
    (P : Matrix (Fin 2) (Fin 2) ℂ) : SupportedOn S (siteOp i P) := by
  intro j hj Q
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  exact (Anderson.siteOp_commute hij P Q).symm

theorem supportedOn_zero (S : Finset (Fin L)) : SupportedOn S (0 : Op L) :=
  fun _ _ _ => Commute.zero_right _

theorem supportedOn_one (S : Finset (Fin L)) : SupportedOn S (1 : Op L) :=
  fun _ _ _ => Commute.one_right _

theorem SupportedOn.add' {S : Finset (Fin L)} {A B : Op L}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A + B) :=
  fun j hj P => (hA j hj P).add_right (hB j hj P)

theorem SupportedOn.mul' {S : Finset (Fin L)} {A B : Op L}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A * B) :=
  fun j hj P => (hA j hj P).mul_right (hB j hj P)

theorem SupportedOn.star' {S : Finset (Fin L)} {A : Op L} (hA : SupportedOn S A) :
    SupportedOn S (star A) := by
  intro j hj P
  have h := congrArg star (hA j hj (star P)).eq
  rw [star_mul, star_mul, star_siteOp, star_star] at h
  exact h.symm

theorem SupportedOn.sum' {ι : Type*} (s : Finset ι) {S : Finset (Fin L)} {f : ι → Op L}
    (h : ∀ x ∈ s, SupportedOn S (f x)) : SupportedOn S (∑ x ∈ s, f x) :=
  fun j hj P => Commute.sum_right _ _ _ fun x hx => h x hx j hj P

/-! ### Linearity, star -/

theorem localize_zero (S : Finset (Fin L)) : localize S (0 : Op L) = 0 := by
  ext s t
  simp [localize]

theorem localize_add (S : Finset (Fin L)) (A B : Op L) :
    localize S (A + B) = localize S A + localize S B := by
  ext s t
  simp only [localize, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  split_ifs <;> simp

theorem localize_smul (S : Finset (Fin L)) (c : ℂ) (A : Op L) :
    localize S (c • A) = c • localize S A := by
  ext s t
  simp only [localize, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs
  · ring
  · simp

theorem localize_star (S : Finset (Fin L)) (A : Op L) :
    localize S (star A) = star (localize S A) := by
  ext s t
  have hc : (∀ j, j ∉ S → s j = t j) ↔ (∀ j, j ∉ S → t j = s j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [localize, Matrix.star_apply, Matrix.of_apply, hc]
  split_ifs
  · simp [star_sum, star_mul']
  · simp

/-! ### Fixed points -/

/-- `localize S A = A` for `A` supported in `S` (this is `WeakLink.localize_eq_of_commute`). -/
theorem localize_eq_of_supported {S : Finset (Fin L)} {A : Op L} (h : SupportedOn S A) :
    localize S A = A :=
  WeakLink.localize_eq_of_commute A S fun j hj P => (h j hj P).symm

/-- `localize S A = A` iff `A` is supported in `S`. -/
theorem localize_eq_self_iff {S : Finset (Fin L)} {A : Op L} :
    localize S A = A ↔ SupportedOn S A :=
  ⟨fun h => h ▸ supportedOn_localize S A, localize_eq_of_supported⟩

theorem localize_one (S : Finset (Fin L)) : localize S (1 : Op L) = 1 :=
  localize_eq_of_supported (supportedOn_one S)

/-! ### Bimodule property -/

private theorem avg_mul_left {P B A : Op L} (h : P * B = B * P) :
    Anderson.avg P (B * A) = B * Anderson.avg P A := by
  unfold Anderson.avg
  have e : P * (B * A) * P = B * (P * A * P) :=
    calc P * (B * A) * P = (P * B) * A * P := by simp only [mul_assoc]
      _ = (B * P) * A * P := by rw [h]
      _ = B * (P * A * P) := by simp only [mul_assoc]
  rw [mul_smul_comm, mul_add, e]

private theorem avg_mul_right {P B A : Op L} (h : P * B = B * P) :
    Anderson.avg P (A * B) = Anderson.avg P A * B := by
  unfold Anderson.avg
  have e : P * (A * B) * P = P * A * P * B :=
    calc P * (A * B) * P = P * A * (B * P) := by simp only [mul_assoc]
      _ = P * A * (P * B) := by rw [h]
      _ = P * A * P * B := by simp only [mul_assoc]
  rw [smul_mul_assoc, add_mul, e]

private theorem traceSite_mul_left {j : Fin L} {B : Op L} (hB : ∀ P, Commute (siteOp j P) B)
    (A : Op L) : Anderson.traceSite j (B * A) = B * Anderson.traceSite j A := by
  rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_left (hB _).eq,
    avg_mul_left (hB _).eq]

private theorem traceSite_mul_right {j : Fin L} {B : Op L} (hB : ∀ P, Commute (siteOp j P) B)
    (A : Op L) : Anderson.traceSite j (A * B) = Anderson.traceSite j A * B := by
  rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_right (hB _).eq,
    avg_mul_right (hB _).eq]

private theorem localize_compl_mul_left (T : Finset (Fin L)) :
    ∀ (B A : Op L), (∀ j ∈ T, ∀ P, Commute (siteOp j P) B) →
      localize Tᶜ (B * A) = B * localize Tᶜ A := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro B A _
    rw [Finset.compl_empty, localize_univ, localize_univ]
  | insert j T hj ih =>
    intro B A hB
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      traceSite_mul_left (hB j (Finset.mem_insert_self _ _)),
      ih B _ fun k hk => hB k (Finset.mem_insert_of_mem hk)]

private theorem localize_compl_mul_right (T : Finset (Fin L)) :
    ∀ (B A : Op L), (∀ j ∈ T, ∀ P, Commute (siteOp j P) B) →
      localize Tᶜ (A * B) = localize Tᶜ A * B := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro B A _
    rw [Finset.compl_empty, localize_univ, localize_univ]
  | insert j T hj ih =>
    intro B A hB
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      traceSite_mul_right (hB j (Finset.mem_insert_self _ _)),
      ih B _ fun k hk => hB k (Finset.mem_insert_of_mem hk)]

/-- Left bimodule property: `A` supported in `S` can be pulled out on the left. -/
theorem localize_mul_left {S : Finset (Fin L)} {A : Op L} (hA : SupportedOn S A) (B : Op L) :
    localize S (A * B) = A * localize S B := by
  have h := localize_compl_mul_left Sᶜ A B fun j hj P => hA j (Finset.mem_compl.1 hj) P
  rwa [compl_compl] at h

/-- Right bimodule property: `B` supported in `S` can be pulled out on the right. -/
theorem localize_mul_right {S : Finset (Fin L)} {B : Op L} (hB : SupportedOn S B) (A : Op L) :
    localize S (A * B) = localize S A * B := by
  have h := localize_compl_mul_right Sᶜ B A fun j hj P => hB j (Finset.mem_compl.1 hj) P
  rwa [compl_compl] at h

/-! ### The key commutation and the replacement for a twirl argument -/

/-- If `U` is supported in `S` (e.g. a unitary of the subinterval), `localize S` commutes with
conjugation by `U`.  Unitarity is not needed. -/
theorem localize_conj {S : Finset (Fin L)} {U : Op L} (hU : SupportedOn S U) (A : Op L) :
    localize S (star U * A * U) = star U * localize S A * U := by
  rw [localize_mul_right hU, localize_mul_left (SupportedOn.star' hU)]

/-- If `Z` is supported in `S`, then `X - localize S X` is controlled by `X - Z`. -/
theorem norm_sub_localize_le_two {S : Finset (Fin L)} {Z : Op L} (hZ : SupportedOn S Z)
    (X : Op L) : ‖X - localize S X‖ ≤ 2 * ‖X - Z‖ := by
  have h : X - localize S X = (X - Z) - localize S (X - Z) := by
    rw [Anderson.localize_sub, localize_eq_of_supported hZ]
    abel
  rw [h]
  exact WeakLink.norm_sub_localize_le S (X - Z)

/-! ### Monotonicity and the scalar part -/

private theorem splice_splice_mix (S T : Finset (Fin L)) (s w' w : Config L) :
    splice T (splice S s w') w = splice (S ∩ T) s (splice T w' w) := by
  funext j
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [splice, hS, hT]

private def mixEquiv (T : Finset (Fin L)) : Config L × Config L ≃ Config L × Config L where
  toFun z := (splice T z.1 z.2, splice T z.2 z.1)
  invFun z := (splice T z.1 z.2, splice T z.2 z.1)
  left_inv := by
    rintro ⟨a, b⟩
    ext j <;> by_cases hT : j ∈ T <;> simp [splice, hT]
  right_inv := by
    rintro ⟨a, b⟩
    ext j <;> by_cases hT : j ∈ T <;> simp [splice, hT]

private theorem sum_mix (T : Finset (Fin L)) (F : Config L → ℂ) :
    (∑ w' : Config L, ∑ w : Config L, F (splice T w' w)) = 2 ^ L * ∑ w, F w := by
  have he := Equiv.sum_comp (mixEquiv T) (fun z => F z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ a : Config L, ∑ b : Config L, F (splice T a b)) = _ at he
  rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum]

/-- `localize S ∘ localize T = localize (S ∩ T)`. -/
theorem localize_localize (S T : Finset (Fin L)) (A : Op L) :
    localize S (localize T A) = localize (S ∩ T) A := by
  ext s t
  have hc : (2 : ℂ)⁻¹ ^ L * 2 ^ L = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  by_cases hS : ∀ j, j ∉ S → s j = t j
  · have hiff : ∀ w' : Config L, (∀ j, j ∉ T → splice S s w' j = splice S t w' j) ↔
        (∀ j, j ∉ S ∩ T → s j = t j) := by
      intro w'
      constructor
      · intro h j hj
        by_cases hjS : j ∈ S
        · have hjT : j ∉ T := fun hT => hj (Finset.mem_inter.2 ⟨hjS, hT⟩)
          simpa [splice, hjS] using h j hjT
        · exact hS j hjS
      · intro h j hjT
        by_cases hjS : j ∈ S
        · simpa [splice, hjS] using h j (fun hm => hjT (Finset.mem_inter.1 hm).2)
        · simp [splice, hjS]
    by_cases hT' : ∀ j, j ∉ S ∩ T → s j = t j
    · simp only [localize, Matrix.of_apply, eq_true hS, ↓reduceIte, hiff, eq_true hT',
        splice_splice_mix, ← Finset.mul_sum]
      rw [sum_mix T (fun w => A (splice (S ∩ T) s w) (splice (S ∩ T) t w))]
      calc _ = ((2 : ℂ)⁻¹ ^ L * 2 ^ L) * ((2 : ℂ)⁻¹ ^ L *
            ∑ w, A (splice (S ∩ T) s w) (splice (S ∩ T) t w)) := by ring
        _ = _ := by rw [hc, one_mul]
    · simp only [localize, Matrix.of_apply, eq_true hS, ↓reduceIte, hiff, eq_false hT',
        Finset.sum_const_zero, mul_zero]
  · have hT' : ¬ ∀ j, j ∉ S ∩ T → s j = t j := fun h =>
      hS fun j hj => h j fun hm => hj (Finset.mem_inter.1 hm).1
    simp only [localize, Matrix.of_apply, eq_false hS, eq_false hT', ↓reduceIte]

theorem localize_idem (S : Finset (Fin L)) (A : Op L) :
    localize S (localize S A) = localize S A := by
  rw [localize_localize, Finset.inter_self]

/-- Normalized trace. -/
def normTrace (A : Op L) : ℂ := (2 : ℂ)⁻¹ ^ L * Matrix.trace A

theorem splice_empty (s w : Config L) : splice ∅ s w = w := by
  funext j; simp [splice]

theorem localize_empty (A : Op L) : localize ∅ A = normTrace A • (1 : Op L) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [localize, normTrace, Matrix.trace, splice_empty]
  · have : ¬ ∀ j : Fin L, j ∉ (∅ : Finset (Fin L)) → s j = t j := fun h =>
      hst (funext fun j => h j (Finset.notMem_empty j))
    simp only [localize, Matrix.of_apply, this, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply_ne hst, smul_zero]

/-- If `A` is supported in the complement of `S`, then `localize S A` is the scalar
`normTrace A = 2^{-L} tr A` times the identity. -/
theorem localize_eq_scalar {S : Finset (Fin L)} {A : Op L} (hA : SupportedOn Sᶜ A) :
    localize S A = normTrace A • (1 : Op L) := by
  have h0 : S ∩ Sᶜ = ∅ := by ext j; simp
  calc localize S A = localize S (localize Sᶜ A) := by rw [localize_eq_of_supported hA]
    _ = localize (S ∩ Sᶜ) A := localize_localize S Sᶜ A
    _ = localize ∅ A := by rw [h0]
    _ = normTrace A • (1 : Op L) := localize_empty A

/-! ### Restriction of an interaction to a region -/

open BoundedMBL

section Restrict

variable {ι : Type*}

/-- Keep the terms whose region lies in `Y`; the others are replaced by `0` (their region
labels are kept, so the index type is unchanged and weights are compared termwise). -/
def restrictTo (A : Interaction L ι) (Y : Finset (Fin L)) : Interaction L ι where
  region := A.region
  term x := if A.region x ⊆ Y then A.term x else 0
  supported x := by
    by_cases h : A.region x ⊆ Y
    · simp only [h, ↓reduceIte]
      exact A.supported x
    · simp only [h, ↓reduceIte]
      exact supportedOn_zero _

theorem restrictTo_region (A : Interaction L ι) (Y : Finset (Fin L)) (x : ι) :
    (restrictTo A Y).region x = A.region x := rfl

theorem restrictTo_term_of_subset (A : Interaction L ι) {Y : Finset (Fin L)} {x : ι}
    (h : A.region x ⊆ Y) : (restrictTo A Y).term x = A.term x := by
  simp only [restrictTo, h, ↓reduceIte]

theorem restrictTo_term_of_not_subset (A : Interaction L ι) {Y : Finset (Fin L)} {x : ι}
    (h : ¬ A.region x ⊆ Y) : (restrictTo A Y).term x = 0 := by
  simp only [restrictTo, h, ↓reduceIte]

theorem norm_restrictTo_term_le (A : Interaction L ι) (Y : Finset (Fin L)) (x : ι) :
    ‖(restrictTo A Y).term x‖ ≤ ‖A.term x‖ := by
  by_cases h : A.region x ⊆ Y
  · rw [restrictTo_term_of_subset A h]
  · rw [restrictTo_term_of_not_subset A h, norm_zero]
    exact norm_nonneg _

/-- The weight of a restricted term is at most the weight of the original term. -/
theorem weight_restrictTo_le (A : Interaction L ι) (Y : Finset (Fin L)) (μ : ℝ) (x : ι) :
    (restrictTo A Y).weight μ x ≤ A.weight μ x := by
  unfold Interaction.weight
  exact mul_le_mul_of_nonneg_left (norm_restrictTo_term_le A Y x) (Real.exp_pos _).le

/-- `Bounded` is inherited by the restriction. -/
theorem restrictTo_bounded [Fintype ι] {A : Interaction L ι} {μ a : ℝ} (h : A.Bounded μ a)
    (Y : Finset (Fin L)) : (restrictTo A Y).Bounded μ a := by
  intro i
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h i)
  have e : i ∈ (restrictTo A Y).region x ↔ i ∈ A.region x := Iff.rfl
  have hw := weight_restrictTo_le A Y μ x
  simp only [e]
  split_ifs
  · exact hw
  · exact le_rfl

/-- The total of the restricted interaction is supported in `Y`. -/
theorem supportedOn_total_restrictTo [Fintype ι] (A : Interaction L ι) (Y : Finset (Fin L)) :
    SupportedOn Y (restrictTo A Y).total := by
  refine SupportedOn.sum' _ fun x _ => ?_
  by_cases h : A.region x ⊆ Y
  · rw [restrictTo_term_of_subset A h]
    exact MFI.SupportedOn.mono (A.supported x) h
  · rw [restrictTo_term_of_not_subset A h]
    exact supportedOn_zero _

theorem total_restrictTo_univ [Fintype ι] (A : Interaction L ι) :
    (restrictTo A Finset.univ).total = A.total := by
  unfold Interaction.total
  refine Finset.sum_congr rfl fun x _ => ?_
  exact restrictTo_term_of_subset A (Finset.subset_univ _)

/-- The difference between the full total and the restricted total is the sum of the terms
whose region meets the complement of `Y`. -/
theorem total_sub_restrictTo [Fintype ι] (A : Interaction L ι) (Y : Finset (Fin L)) :
    A.total - (restrictTo A Y).total =
      ∑ x with ¬ Disjoint (A.region x) Yᶜ, A.term x := by
  unfold Interaction.total
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : Disjoint (A.region x) Yᶜ ↔ A.region x ⊆ Y := disjoint_compl_right_iff
  by_cases h : A.region x ⊆ Y
  · have hd' := hd.mpr h
    simp only [restrictTo_term_of_subset A h, hd', not_true_eq_false, ↓reduceIte, sub_self]
  · have hd' : ¬ Disjoint (A.region x) Yᶜ := fun h' => h (hd.mp h')
    simp only [restrictTo_term_of_not_subset A h, hd', not_false_eq_true, ↓reduceIte, sub_zero]

theorem norm_total_sub_restrictTo_le [Fintype ι] (A : Interaction L ι) (Y : Finset (Fin L)) :
    ‖A.total - (restrictTo A Y).total‖ ≤ ∑ x with ¬ Disjoint (A.region x) Yᶜ, ‖A.term x‖ := by
  rw [total_sub_restrictTo]
  exact norm_sum_le _ _

end Restrict

/-! ### Concrete witnesses -/

namespace Witness

/-- `L = 2`, `S = {0}`: a site operator on site `0` (supported in `S`). -/
def B : Op 2 := siteOp 0 (pauli 2)
/-- A site operator on site `1`, not supported in `S = {0}`. -/
def A : Op 2 := siteOp 1 (pauli 0)

theorem supp_B : SupportedOn ({0} : Finset (Fin 2)) B :=
  supportedOn_siteOp (by decide) _

theorem localize_A_ne : localize ({0} : Finset (Fin 2)) A ≠ A := by
  intro h
  have hs := (localize_eq_self_iff.mp h) 1 (by decide) (pauli 2)
  have e := hs.eq
  unfold A at e
  rw [siteOp_mul_siteOp, siteOp_mul_siteOp] at e
  have := congrFun (congrFun e ![0, 0]) ![0, 1]
  simp [siteOp, pauli, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

theorem left_instance : localize {0} (B * A) = B * localize {0} A :=
  localize_mul_left supp_B A

theorem right_instance : localize {0} (A * B) = localize {0} A * B :=
  localize_mul_right supp_B A

/-- A unitary supported in `S`. -/
theorem star_mul_self_B : star B * B = 1 := by
  unfold B
  rw [star_siteOp, star_pauli_two, siteOp_mul_siteOp, pauli_two_sq, siteOp_one]

theorem conj_instance :
    localize {0} (star B * A * B) = star B * localize {0} A * B :=
  localize_conj supp_B A

theorem two_instance :
    ‖A - localize {0} A‖ ≤ 2 * ‖A - B‖ :=
  norm_sub_localize_le_two supp_B A

theorem scalar_instance :
    localize {0} A = normTrace A • (1 : Op 2) :=
  localize_eq_scalar (S := {0}) (A := A) (supportedOn_siteOp (by decide) _)

/-- An interaction on three sites: one term inside `Y = {0,1}`, one crossing its boundary. -/
def I : Interaction 3 (Fin 2) where
  region := ![{0}, {1, 2}]
  term := ![siteOp 0 (pauli 2), siteOp 2 (pauli 2)]
  supported x := by
    fin_cases x
    · exact supportedOn_siteOp (by decide) _
    · exact supportedOn_siteOp (by decide) _

theorem restrict_total :
    (restrictTo I {0, 1}).total = siteOp 0 (pauli 2) := by
  have h0 : I.region 0 ⊆ ({0, 1} : Finset (Fin 3)) := by decide
  have h1 : ¬ I.region 1 ⊆ ({0, 1} : Finset (Fin 3)) := by decide
  unfold Interaction.total
  rw [Fin.sum_univ_two, restrictTo_term_of_subset I h0, restrictTo_term_of_not_subset I h1]
  simp [I]

theorem diff_sum :
    I.total - (restrictTo I {0, 1}).total = siteOp 2 (pauli 2) := by
  rw [restrict_total]
  unfold Interaction.total
  rw [Fin.sum_univ_two]
  simp [I]

theorem diff_filter :
    (∑ x with ¬ Disjoint (I.region x) ({0, 1} : Finset (Fin 3))ᶜ, I.term x) =
      siteOp 2 (pauli 2) := by
  rw [← total_sub_restrictTo, diff_sum]

theorem diff_ne_zero : I.total - (restrictTo I {0, 1}).total ≠ 0 := by
  rw [diff_sum]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [siteOp, pauli] at this

theorem restricted_supported : SupportedOn ({0, 1} : Finset (Fin 3)) (restrictTo I {0, 1}).total :=
  supportedOn_total_restrictTo I _

end Witness

end ImbrieModel.IntervalAverage
