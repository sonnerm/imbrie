import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.SpecificLimits.Basic

/-! # PR: counting the assignment of leaf copies to original events (`fixgeom:certificate-count`)

Each leaf `i : Fin n` of a pruned witness has an anchor `x i` and an owner label
`own i = (a, lo, hi)`: the scale and the box `Q = [lo, hi]` of the event owning the copy.
The run supplies (manuscript 2516–2526, 2772–2783): `a ≥ 1`, `|Q| ≤ Cd a`, the copy anchor lies in
`Q^{(H a)}`, and at most three leaves of a witness have their anchor at one site (processed
terminal anchors are distinct, fresh anchors have multiplicity at most two).

The encoding marks, for every event, its first leaf `d` (least index), and records there
`(a, lo - x d, hi - x d, set of leaves owned)`. `card_assignments_le` bounds the number of
assignments of unique-event weight `N` by `2^n Λ^N` through the generating-function bound
`card_filter_sum_le`.
-/

noncomputable section

namespace PR

open Finset

theorem sum_biUnion_le_aux {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

theorem sum_image_le_aux {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  have := sum_biUnion_le_aux s (fun a => {g a}) f hf
  rw [Finset.biUnion_singleton] at this
  simpa using this

/-- Generating-function (saddle-point) bound for a weighted product count. -/
theorem card_filter_sum_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (opts : ι → Finset X) (wt : X → ℕ) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    (((Fintype.piFinset opts).filter (fun t => ∑ i, wt (t i) = N)).card : ℝ) ≤
      (∏ i, ∑ x ∈ opts i, r ^ wt x) / r ^ N := by
  have hrN : 0 < r ^ N := pow_pos hr N
  have h1 : (((Fintype.piFinset opts).filter (fun t => ∑ i, wt (t i) = N)).card : ℝ) =
      ∑ t ∈ (Fintype.piFinset opts).filter (fun t => ∑ i, wt (t i) = N),
        (∏ i, r ^ wt (t i)) / r ^ N := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have := (Finset.mem_filter.1 ht).2
    rw [Finset.prod_pow_eq_pow_sum, this]
    simp [hrN.ne']
  rw [h1]
  calc _ ≤ ∑ t ∈ Fintype.piFinset opts, (∏ i, r ^ wt (t i)) / r ^ N := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro t _ _
        positivity
    _ = (∏ i, ∑ x ∈ opts i, r ^ wt x) / r ^ N := by
        rw [← Finset.sum_div, ← Finset.prod_univ_sum (fun i => opts i) (fun i x => r ^ wt x)]

/-- Owner labels `(a, lo, hi)`. -/
abbrev Label := ℕ × ℤ × ℤ

/-- The run's constraints on an owner assignment of the leaves `Fin n` with anchors `x`. -/
def IsAssignment (n : ℕ) (x : Fin n → ℤ) (H Cd : ℕ) (own : Fin n → Label) : Prop :=
  ∀ i, 1 ≤ (own i).1 ∧ (own i).2.1 ≤ (own i).2.2 ∧
    (own i).2.2 - (own i).2.1 ≤ ((Cd * (own i).1 : ℕ) : ℤ) ∧
    (own i).2.1 - ((H * (own i).1 : ℕ) : ℤ) ≤ x i ∧ x i ≤ (own i).2.2 + ((H * (own i).1 : ℕ) : ℤ)

/-- Unique-event weight `N`: the sum of the scales of the distinct owners. -/
def uniqueWeight {n : ℕ} (own : Fin n → Label) : ℕ := ∑ e ∈ univ.image own, e.1

/-- The constant `Λ = 16 · 32^(Cd + 2H + 1)`. -/
def ownerBase (H Cd : ℕ) : ℝ := 16 * 32 ^ (Cd + 2 * H + 1)

/-- Encoded option type. -/
abbrev Opt (n : ℕ) := Option (ℕ × ℤ × ℤ × Finset (Fin n))

/-- Weight of an encoded option. -/
def wtO {n : ℕ} : Opt n → ℕ
  | none => 0
  | some (a, _, _, _) => a

/-- The encoding: record the owner data at the first leaf of each owner. -/
def enc {n : ℕ} (x : Fin n → ℤ) (own : Fin n → Label) : Fin n → Opt n := fun d =>
  if (∀ j, own j = own d → d ≤ j) then
    some ((own d).1, (own d).2.1 - x d, (own d).2.2 - x d, univ.filter (fun j => own j = own d))
  else none

theorem exists_first {n : ℕ} (own : Fin n → Label) (j : Fin n) :
    ∃ d, own d = own j ∧ ∀ k, own k = own d → d ≤ k := by
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image (univ.filter (fun k => own k = own j)) id
    ⟨j, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hd hmin
  refine ⟨d, hd, fun k hk => hmin k (hk.trans hd)⟩

theorem enc_injective {n : ℕ} (x : Fin n → ℤ) (own own' : Fin n → Label)
    (h : enc x own = enc x own') : own = own' := by
  funext j
  obtain ⟨d, hd, hmin⟩ := exists_first own j
  have h1 := congrFun h d
  simp only [enc, eq_true hmin, ↓reduceIte] at h1
  by_cases hm' : ∀ k, own' k = own' d → d ≤ k
  · simp only [eq_true hm', ↓reduceIte] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨ha, hlo, hhi, hT⟩ := h1
    have hdd : own' d = own d := by
      refine Prod.ext ha.symm (Prod.ext ?_ ?_) <;> omega
    have hj : j ∈ univ.filter (fun k => own k = own d) := by simp [hd]
    rw [hT] at hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [hj, hdd, hd]
  · simp only [eq_false hm', ↓reduceIte] at h1
    simp at h1

theorem sum_wt_enc {n : ℕ} (x : Fin n → ℤ) (own : Fin n → Label) :
    ∑ d, wtO (enc x own d) = uniqueWeight own := by
  have h1 : ∑ d, wtO (enc x own d) =
      ∑ d ∈ univ.filter (fun d => ∀ j, own j = own d → d ≤ j), (own d).1 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hm : ∀ j, own j = own d → d ≤ j
    · simp only [enc, eq_true hm, ↓reduceIte, wtO]
    · simp only [enc, eq_false hm, ↓reduceIte, wtO]
  rw [h1, uniqueWeight]
  apply Finset.sum_bij (fun d _ => own d)
  · intro d _; simp
  · intro d hd d' hd' hdd
    simp only [mem_filter, mem_univ, true_and] at hd hd'
    exact le_antisymm (hd _ hdd.symm) (hd' _ hdd)
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨d, hd, hmin⟩ := exists_first own j
    exact ⟨d, by simpa using hmin, hd⟩
  · intro d _; rfl

/-- Candidate halo of leaves for a box `[lo, hi]` (relative to the anchor of `d`) at scale `a`. -/
def halo {n : ℕ} (x : Fin n → ℤ) (H : ℕ) (d : Fin n) (a : ℕ) (lo hi : ℤ) : Finset (Fin n) :=
  univ.filter (fun j => x d + lo - ((H * a : ℕ) : ℤ) ≤ x j ∧ x j ≤ x d + hi + ((H * a : ℕ) : ℤ))

/-- Options at leaf `d`. -/
def optSet {n : ℕ} (x : Fin n → ℤ) (H Cd N : ℕ) (d : Fin n) : Finset (Opt n) :=
  insert none ((Icc 1 N).biUnion fun a =>
    (Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ)).biUnion fun lo =>
    (Icc lo (lo + ((Cd * a : ℕ) : ℤ))).biUnion fun hi =>
    ((halo x H d a lo hi).powerset.image fun T => (some (a, lo, hi, T) : Opt n)))

theorem enc_mem {n : ℕ} (x : Fin n → ℤ) (H Cd : ℕ) (own : Fin n → Label)
    (hA : IsAssignment n x H Cd own) (N : ℕ) (hN : uniqueWeight own = N) (d : Fin n) :
    enc x own d ∈ optSet x H Cd N d := by
  unfold enc
  split_ifs with hm
  · apply Finset.mem_insert_of_mem
    obtain ⟨h1, h2, h3, h4, h5⟩ := hA d
    have haN : (own d).1 ≤ N := by
      rw [← hN, uniqueWeight]
      exact Finset.single_le_sum (f := fun e : Label => e.1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_image_of_mem own (mem_univ d))
    simp only [mem_biUnion, mem_Icc, mem_image, mem_powerset]
    refine ⟨(own d).1, ⟨h1, haN⟩, (own d).2.1 - x d, ⟨?_, ?_⟩, (own d).2.2 - x d, ⟨?_, ?_⟩,
      _, ?_, rfl⟩
    · push_cast at *; rw [add_mul]; linarith
    · push_cast at *; linarith
    · linarith
    · push_cast at *; linarith
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨_, _, _, g4, g5⟩ := hA j
      simp only [halo, mem_filter, mem_univ, true_and]
      rw [hj] at g4 g5
      constructor <;> linarith
  · exact Finset.mem_insert_self _ _

theorem halo_card_le {n : ℕ} (x : Fin n → ℤ) (H Cd : ℕ)
    (hmult : ∀ z : ℤ, (univ.filter (fun i => x i = z)).card ≤ 3)
    (d : Fin n) (a : ℕ) (lo hi : ℤ) (_h1 : lo ≤ hi) (h2 : hi ≤ lo + ((Cd * a : ℕ) : ℤ)) :
    (halo x H d a lo hi).card ≤ 3 * ((Cd + 2 * H) * a + 1) := by
  have hsub : halo x H d a lo hi ⊆ (Icc (x d + lo - ((H * a : ℕ) : ℤ))
      (x d + hi + ((H * a : ℕ) : ℤ))).biUnion (fun z => univ.filter (fun i => x i = z)) := by
    intro j hj
    simp only [halo, mem_filter, mem_univ, true_and] at hj
    simp only [mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and]
    exact ⟨x j, hj, rfl⟩
  have hc : (Icc (x d + lo - ((H * a : ℕ) : ℤ)) (x d + hi + ((H * a : ℕ) : ℤ))).card
      ≤ (Cd + 2 * H) * a + 1 := by
    rw [Int.card_Icc]
    have : (Cd + 2 * H) * a = Cd * a + H * a + H * a := by ring
    rw [this]
    generalize Cd * a = p at *
    generalize H * a = q
    omega
  calc (halo x H d a lo hi).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ Icc (x d + lo - ((H * a : ℕ) : ℤ)) (x d + hi + ((H * a : ℕ) : ℤ)),
        (univ.filter (fun i => x i = z)).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_card_nsmul _ _ 3 (fun z _ => hmult z)
    _ ≤ _ := by rw [smul_eq_mul]; omega

theorem num_bound (H Cd a : ℕ) (ha : 1 ≤ a) :
    (H * a + (H + Cd) * a + 1) * ((Cd * a + 1) * 2 ^ (3 * ((Cd + 2 * H) * a + 1)))
      ≤ 32 ^ ((Cd + 2 * H + 1) * a) := by
  set m := (Cd + 2 * H + 1) * a with hm
  have hm1 : (Cd + 2 * H + 1) * a = (Cd + 2 * H) * a + a := by ring
  have h1 : H * a + (H + Cd) * a + 1 ≤ m := by
    have : H * a + (H + Cd) * a = (Cd + 2 * H) * a := by ring
    omega
  have h2 : Cd * a + 1 ≤ m := by
    have : Cd * a ≤ (Cd + 2 * H) * a := Nat.mul_le_mul_right a (by omega)
    omega
  have h3 : (Cd + 2 * H) * a + 1 ≤ m := by omega
  have h4 : 2 ^ (3 * ((Cd + 2 * H) * a + 1)) ≤ 8 ^ m := by
    rw [pow_mul]
    calc (2 ^ 3) ^ ((Cd + 2 * H) * a + 1) ≤ (2 ^ 3) ^ m :=
          Nat.pow_le_pow_right (by norm_num) h3
      _ = 8 ^ m := by norm_num
  have h5 : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
  have h6 : m * m ≤ 4 ^ m := by
    calc m * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h5 h5
      _ = 4 ^ m := by rw [← mul_pow]; norm_num
  have : (32 : ℕ) ^ m = 4 ^ m * 8 ^ m := by rw [← mul_pow]; norm_num
  rw [this]
  calc _ ≤ m * (m * 8 ^ m) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h4)
    _ = (m * m) * 8 ^ m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h6

theorem a_term_le {n : ℕ} (x : Fin n → ℤ) (H Cd : ℕ)
    (hmult : ∀ z : ℤ, (univ.filter (fun i => x i = z)).card ≤ 3)
    (d : Fin n) (a : ℕ) (ha : 1 ≤ a) {r : ℝ} (hr : r = (ownerBase H Cd)⁻¹) :
    (∑ lo ∈ Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ),
      ∑ hi ∈ Icc lo (lo + ((Cd * a : ℕ) : ℤ)),
        ∑ _T ∈ (halo x H d a lo hi).powerset, r ^ a) ≤ (1 / 16 : ℝ) ^ a := by
  have hr0 : 0 ≤ r := by rw [hr, ownerBase]; positivity
  have hin : ∀ lo ∈ Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ),
      ∀ hi ∈ Icc lo (lo + ((Cd * a : ℕ) : ℤ)),
      (∑ _T ∈ (halo x H d a lo hi).powerset, r ^ a) ≤ 2 ^ (3 * ((Cd + 2 * H) * a + 1)) * r ^ a := by
    intro lo _ hi hhi
    rw [mem_Icc] at hhi
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
    exact pow_le_pow_right₀ (by norm_num) (halo_card_le x H Cd hmult d a lo hi hhi.1 hhi.2)
  have hmid : ∀ lo ∈ Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ),
      (∑ hi ∈ Icc lo (lo + ((Cd * a : ℕ) : ℤ)),
        ∑ _T ∈ (halo x H d a lo hi).powerset, r ^ a) ≤
      ((Cd * a + 1 : ℕ) : ℝ) * (2 ^ (3 * ((Cd + 2 * H) * a + 1)) * r ^ a) := by
    intro lo hlo
    have hc : (Icc lo (lo + ((Cd * a : ℕ) : ℤ))).card = Cd * a + 1 := by
      rw [Int.card_Icc]; generalize Cd * a = p; omega
    calc _ ≤ (Icc lo (lo + ((Cd * a : ℕ) : ℤ))).card • (2 ^ (3 * ((Cd + 2 * H) * a + 1)) * r ^ a) :=
          Finset.sum_le_card_nsmul _ _ _ (hin lo hlo)
      _ = _ := by rw [hc, nsmul_eq_mul]
  have hc2 : (Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ)).card = H * a + (H + Cd) * a + 1 := by
    rw [Int.card_Icc]; generalize H * a = p; generalize (H + Cd) * a = q; omega
  calc _ ≤ (Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ)).card •
        (((Cd * a + 1 : ℕ) : ℝ) * (2 ^ (3 * ((Cd + 2 * H) * a + 1)) * r ^ a)) :=
        Finset.sum_le_card_nsmul _ _ _ hmid
    _ = (((H * a + (H + Cd) * a + 1) * ((Cd * a + 1) * 2 ^ (3 * ((Cd + 2 * H) * a + 1))) : ℕ) : ℝ)
          * r ^ a := by
        rw [hc2, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((32 ^ ((Cd + 2 * H + 1) * a) : ℕ) : ℝ) * r ^ a := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
        exact_mod_cast num_bound H Cd a ha
    _ = (1 / 16 : ℝ) ^ a := by
        rw [hr, ownerBase]
        push_cast
        rw [inv_pow, mul_pow, ← pow_mul]
        have : (0 : ℝ) < 32 ^ (Cd + 2 * H + 1) := by positivity
        field_simp
        rw [← mul_pow]; norm_num

theorem geom_le (N : ℕ) : ∑ a ∈ Icc 1 N, (1 / 16 : ℝ) ^ a ≤ 1 := by
  have h1 : Icc 1 N = Ico 1 (N + 1) := rfl
  rw [h1, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have h2 : ∀ k ∈ range N, (1 / 16 : ℝ) ^ (1 + k) ≤ (1 / 16) * (1 / 2) ^ k := by
    intro k _
    rw [pow_add, pow_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc _ ≤ ∑ k ∈ range N, (1 / 16 : ℝ) * (1 / 2) ^ k := Finset.sum_le_sum h2
    _ = (1 / 16) * ∑ k ∈ range N, (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
    _ ≤ (1 / 16) * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by norm_num)
    _ ≤ 1 := by norm_num

theorem factor_le {n : ℕ} (x : Fin n → ℤ) (H Cd : ℕ)
    (hmult : ∀ z : ℤ, (univ.filter (fun i => x i = z)).card ≤ 3)
    (d : Fin n) (N : ℕ) {r : ℝ} (hr : r = (ownerBase H Cd)⁻¹) :
    ∑ o ∈ optSet x H Cd N d, r ^ wtO o ≤ 2 := by
  have hr0 : 0 ≤ r := by rw [hr, ownerBase]; positivity
  have hf : ∀ o : Opt n, 0 ≤ r ^ wtO o := fun o => pow_nonneg hr0 _
  unfold optSet
  rw [Finset.sum_insert (by
    simp only [mem_biUnion, mem_image, not_exists, not_and, reduceCtorEq, not_false_eq_true,
      implies_true])]
  have h0 : r ^ wtO (none : Opt n) = 1 := by simp [wtO]
  rw [h0]
  have hsum : ∑ o ∈ ((Icc 1 N).biUnion fun a =>
      (Icc (-(((H + Cd) * a : ℕ) : ℤ)) ((H * a : ℕ) : ℤ)).biUnion fun lo =>
      (Icc lo (lo + ((Cd * a : ℕ) : ℤ))).biUnion fun hi =>
      ((halo x H d a lo hi).powerset.image fun T => (some (a, lo, hi, T) : Opt n))),
        r ^ wtO o ≤ ∑ a ∈ Icc 1 N, (1 / 16 : ℝ) ^ a := by
    refine (sum_biUnion_le_aux _ _ _ hf).trans (Finset.sum_le_sum fun a ha => ?_)
    have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
    refine le_trans ?_ (a_term_le x H Cd hmult d a ha1 hr)
    refine (sum_biUnion_le_aux _ _ _ hf).trans (Finset.sum_le_sum fun lo _ => ?_)
    refine (sum_biUnion_le_aux _ _ _ hf).trans (Finset.sum_le_sum fun hi _ => ?_)
    refine (sum_image_le_aux _ _ _ hf).trans ?_
    simp [wtO]
  linarith [geom_le N]

/-- Assignments of unique-event weight `N` number at most `2^n Λ^N`. -/
theorem card_assignments_le (n : ℕ) (x : Fin n → ℤ) (H Cd : ℕ)
    (hmult : ∀ z : ℤ, (univ.filter (fun i => x i = z)).card ≤ 3)
    (S : Finset (Fin n → Label)) (hS : ∀ own ∈ S, IsAssignment n x H Cd own) (N : ℕ)
    (hN : ∀ own ∈ S, uniqueWeight own = N) :
    (S.card : ℝ) ≤ 2 ^ n * ownerBase H Cd ^ N := by
  classical
  set r : ℝ := (ownerBase H Cd)⁻¹ with hr
  have hpos : 0 < ownerBase H Cd := by rw [ownerBase]; positivity
  have hr0 : 0 < r := inv_pos.2 hpos
  have hcard : S.card ≤ ((Fintype.piFinset (optSet x H Cd N)).filter
      (fun t => ∑ i, wtO (t i) = N)).card := by
    apply Finset.card_le_card_of_injOn (enc x)
    · intro own hown
      simp only [coe_filter, Set.mem_ofPred_eq]
      refine ⟨Fintype.mem_piFinset.2 fun d => enc_mem x H Cd own (hS own hown) N (hN own hown) d, ?_⟩
      rw [sum_wt_enc, hN own hown]
    · intro o1 _ o2 _ h
      exact enc_injective x o1 o2 h
  have h1 := card_filter_sum_le (optSet x H Cd N) wtO N hr0
  have h2 : ∏ i, ∑ o ∈ optSet x H Cd N i, r ^ wtO o ≤ 2 ^ n := by
    calc _ ≤ ∏ _i : Fin n, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun o _ => pow_nonneg hr0.le _)
            (fun i _ => factor_le x H Cd hmult i N hr)
      _ = 2 ^ n := by simp
  have h3 : (S.card : ℝ) ≤ _ := le_trans (by exact_mod_cast hcard) h1
  refine h3.trans ?_
  have hrN : 0 < r ^ N := pow_pos hr0 N
  rw [div_le_iff₀ hrN]
  calc _ ≤ (2 : ℝ) ^ n := h2
    _ = 2 ^ n * ownerBase H Cd ^ N * r ^ N := by
        rw [mul_assoc, ← mul_pow, hr, mul_inv_cancel₀ hpos.ne']; simp

end PR
