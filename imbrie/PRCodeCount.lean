import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval

/-! # PR: counting pruned witness codes (geometric and birth part of `fixgeom:certificate-count`)

A pruned witness is encoded relative to its root by a tree `Code`:

* `leaf w d`: a leaf of positive integer weight `w` (fresh or processed copy) with a leaf
  decoration `d < Lb w` (kind, length, anchor offset; manuscript 2755–2758, 2766–2768);
* `node l r d`: a retained geometric binary node with relative integer placement `d`,
  `|d| ≤ Pb (weight l) (weight r)` (manuscript 2715–2736);
* `birth k d t`: a successful birth at stage index `k` with decoration `d < Bb (weight t)`
  (core and guard endpoints), stage indices strictly increasing upward and `k ≤ Ks (weight t)`
  (manuscript 2738–2753).

`codes β W s` lists the valid codes of weight `W` whose births all have stage `< s`;
`card_codes_le` bounds its size by a potential `Φ W * Ψ W ^ min s (Ks W + 1)`.
-/

noncomputable section

namespace PR

open Finset

/-- Witness codes, relative to the root. -/
inductive Code : Type
  | leaf (w : ℕ) (d : ℕ)
  | node (l r : Code) (d : ℤ)
  | birth (k : ℕ) (d : ℕ) (t : Code)
  deriving DecidableEq

namespace Code

/-- Total leaf weight `W`. -/
def weight : Code → ℕ
  | leaf w _ => w
  | node l r _ => weight l + weight r
  | birth _ _ t => weight t

/-- One more than the largest birth stage index in the code, `0` if there is no birth. -/
def stBound : Code → ℕ
  | leaf _ _ => 0
  | node l r _ => max (stBound l) (stBound r)
  | birth k _ _ => k + 1

end Code

/-- The decoration ranges, as functions of subtree weights. -/
structure Bounds where
  /-- leaf decorations of a leaf of weight `w` -/
  Lb : ℕ → ℕ
  /-- largest `|offset|` at a binary node with child weights `u, v` -/
  Pb : ℕ → ℕ → ℕ
  /-- largest birth stage index over a subtree of weight `w` -/
  Ks : ℕ → ℕ
  /-- birth decorations over a subtree of weight `w` -/
  Bb : ℕ → ℕ

open Code

/-- Validity of a code for the ranges `β`. -/
def Valid (β : Bounds) : Code → Prop
  | leaf w d => 1 ≤ w ∧ d < β.Lb w
  | node l r d => Valid β l ∧ Valid β r ∧ d.natAbs ≤ β.Pb (weight l) (weight r)
  | birth k d t => Valid β t ∧ stBound t ≤ k ∧ k ≤ β.Ks (weight t) ∧ d < β.Bb (weight t)

/-- The valid codes of weight `W` whose birth stages are all `< s`. -/
def codes (β : Bounds) : ℕ → ℕ → Finset Code
  | W, s =>
    let leaves : Finset Code :=
      if 1 ≤ W then (range (β.Lb W)).image (fun d => leaf W d) else ∅
    let nodes : Finset Code := (Ioo 0 W).attach.biUnion fun a =>
      (((codes β a.1 s) ×ˢ (codes β (W - a.1) s)) ×ˢ
          Icc (-(β.Pb a.1 (W - a.1) : ℤ)) (β.Pb a.1 (W - a.1))).image
        fun x => node x.1.1 x.1.2 x.2
    let births : Finset Code := (range (min s (β.Ks W + 1))).attach.biUnion fun k =>
      ((range (β.Bb W)) ×ˢ (codes β W k.1)).image fun x => birth k.1 x.1 x.2
    leaves ∪ nodes ∪ births
termination_by W s => (W, s)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; have := (mem_Ioo.1 a.2); omega)
    | (apply Prod.Lex.right; have := (mem_range.1 k.2); omega)

/-- Valid codes have positive weight. -/
theorem one_le_weight {β : Bounds} : ∀ {c : Code}, Valid β c → 1 ≤ weight c := by
  intro c
  induction c with
  | leaf w d => intro h; simpa [Valid, weight] using h.1
  | node l r d ihl ihr =>
    intro h
    have := ihl h.1
    simp only [weight]; omega
  | birth k d t iht => intro h; simpa [Valid, weight] using iht h.1

private lemma card_codes_parts (β : Bounds) (W s : ℕ) :
    (codes β W s).card ≤ (if 1 ≤ W then β.Lb W else 0) +
      ∑ a ∈ Ioo 0 W, (codes β a s).card * (codes β (W - a) s).card *
        (2 * β.Pb a (W - a) + 1) +
      ∑ k ∈ range (min s (β.Ks W + 1)), β.Bb W * (codes β W k).card := by
  rw [codes]
  refine le_trans (card_union_le _ _) ?_
  refine Nat.add_le_add (le_trans (card_union_le _ _) (Nat.add_le_add ?_ ?_)) ?_
  · split_ifs
    · exact le_trans card_image_le (by simp)
    · simp
  · refine le_trans card_biUnion_le ?_
    rw [← Finset.sum_attach (Ioo 0 W)
      (fun a => (codes β a s).card * (codes β (W - a) s).card * (2 * β.Pb a (W - a) + 1))]
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans card_image_le ?_
    rw [card_product, card_product, Int.card_Icc]
    have : ((β.Pb a.1 (W - a.1) : ℤ) + 1 - -(β.Pb a.1 (W - a.1) : ℤ)).toNat =
        2 * β.Pb a.1 (W - a.1) + 1 := by omega
    rw [this]
  · refine le_trans card_biUnion_le ?_
    rw [← Finset.sum_attach (range (min s (β.Ks W + 1)))
      (fun k => β.Bb W * (codes β W k).card)]
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans card_image_le ?_
    rw [card_product, card_range]

private lemma pow_pair (Ψ : ℕ → ℝ) (Ks : ℕ → ℕ) (hΨ : ∀ W, 1 ≤ Ψ W) (hΨmono : Monotone Ψ)
    (hKmono : Monotone Ks) (a b s : ℕ) :
    Ψ a ^ (min s (Ks a + 1)) * Ψ b ^ (min s (Ks b + 1)) ≤
      Ψ (a + b) ^ (min s (Ks (a + b) + 1)) *
        Ψ (min a b) ^ (Ks (min a b) + 1) := by
  have key : ∀ a b : ℕ, a ≤ b → Ψ a ^ (min s (Ks a + 1)) * Ψ b ^ (min s (Ks b + 1)) ≤
      Ψ (a + b) ^ (min s (Ks (a + b) + 1)) * Ψ a ^ (Ks a + 1) := by
    intro a b hab
    rw [mul_comm]
    refine mul_le_mul ?_ ?_ (pow_nonneg (by linarith [hΨ a]) _) (pow_nonneg (by linarith [hΨ (a + b)]) _)
    · calc Ψ b ^ (min s (Ks b + 1)) ≤ Ψ (a + b) ^ (min s (Ks b + 1)) :=
            pow_le_pow_left₀ (by linarith [hΨ b]) (hΨmono (by omega)) _
        _ ≤ _ := pow_le_pow_right₀ (hΨ _) (min_le_min_left _ (by have := hKmono (show b ≤ a + b by omega); omega))
    · exact pow_le_pow_right₀ (hΨ _) (min_le_right _ _)
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact key a b h
  · rw [min_eq_right h, Nat.add_comm a b, mul_comm]
    exact key b a h

/-- Membership in `codes`. -/
theorem mem_codes (β : Bounds) (W s : ℕ) (c : Code) :
    c ∈ codes β W s ↔ Valid β c ∧ weight c = W ∧ stBound c ≤ s := by
  induction c generalizing W s with
  | leaf w d =>
    rw [codes]
    simp only [Valid, weight, stBound, mem_union, mem_biUnion, mem_image, mem_range, mem_attach,
      mem_product, mem_Icc, true_and]
    constructor
    · rintro ((h | ⟨a, ha⟩) | ⟨k, hk⟩)
      · by_cases h1 : 1 ≤ W
        · simp only [h1, ite_true, mem_image, mem_range, Code.leaf.injEq] at h
          obtain ⟨d', hd, rfl, rfl⟩ := h
          exact ⟨⟨h1, hd⟩, rfl, Nat.zero_le _⟩
        · simp [h1] at h
      · obtain ⟨x, -, hx⟩ := ha; cases hx
      · obtain ⟨x, -, hx⟩ := hk; cases hx
    · rintro ⟨⟨h1, hd⟩, rfl, -⟩
      left; left
      simp [h1, hd]
  | node l r d ihl ihr =>
    rw [codes]
    simp only [Valid, weight, stBound, mem_union, mem_biUnion, mem_image, mem_range, mem_attach,
      mem_product, mem_Icc, true_and]
    constructor
    · rintro ((h | ⟨a, ha⟩) | ⟨k, hk⟩)
      · by_cases h1 : 1 ≤ W
        · simp only [h1, ite_true, mem_image, mem_range] at h
          obtain ⟨x, -, hx⟩ := h; cases hx
        · simp [h1] at h
      · obtain ⟨⟨⟨l', r'⟩, d'⟩, ⟨⟨hl, hr⟩, hd1, hd2⟩, hx⟩ := ha
        simp only [Code.node.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [ihl] at hl; rw [ihr] at hr
        obtain ⟨hvl, hwl, hsl⟩ := hl
        obtain ⟨hvr, hwr, hsr⟩ := hr
        refine ⟨⟨hvl, hvr, ?_⟩, ?_, max_le hsl hsr⟩
        · rw [hwl, hwr]; omega
        · have := a.2; simp only [mem_Ioo] at this; omega
      · obtain ⟨x, -, hx⟩ := hk; cases hx
    · rintro ⟨⟨hvl, hvr, hd⟩, hw, hs⟩
      have h1 := one_le_weight hvl
      have h2 := one_le_weight hvr
      subst hw
      have e : weight l + weight r - weight l = weight r := by omega
      left; right
      refine ⟨⟨weight l, by simp only [mem_Ioo]; omega⟩, ?_⟩
      simp only [e]
      refine ⟨((l, r), d), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
      · rw [ihl]; exact ⟨hvl, rfl, le_trans (le_max_left _ _) hs⟩
      · rw [ihr]; exact ⟨hvr, rfl, le_trans (le_max_right _ _) hs⟩
      · omega
      · omega
  | birth k d t iht =>
    rw [codes]
    simp only [Valid, weight, stBound, mem_union, mem_biUnion, mem_image, mem_range, mem_attach,
      mem_product, mem_Icc, true_and]
    constructor
    · rintro ((h | ⟨a, ha⟩) | ⟨k', hk⟩)
      · by_cases h1 : 1 ≤ W
        · simp only [h1, ite_true, mem_image, mem_range] at h
          obtain ⟨x, -, hx⟩ := h; cases hx
        · simp [h1] at h
      · obtain ⟨x, -, hx⟩ := ha; cases hx
      · obtain ⟨⟨d', t'⟩, ⟨hd, ht⟩, hx⟩ := hk
        simp only [Code.birth.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [iht] at ht
        obtain ⟨hv, hw, hs⟩ := ht
        have := k'.2; simp only [mem_range] at this
        subst hw
        refine ⟨⟨hv, hs, by omega, hd⟩, rfl, by omega⟩
    · rintro ⟨⟨hv, hs, hk, hd⟩, hw, hle⟩
      subst hw
      right
      refine ⟨⟨k, by simp only [mem_range]; omega⟩, ?_⟩
      refine ⟨(d, t), ⟨?_, ?_⟩, rfl⟩
      · exact hd
      · rw [iht]; exact ⟨hv, rfl, hs⟩

/-- The potential bound. `Φ` pays leaves and binary nodes, `Ψ` pays one level of births. -/
theorem card_codes_le (β : Bounds) (Φ Ψ : ℕ → ℝ)
    (hΦ : ∀ W, 0 ≤ Φ W) (hΨ : ∀ W, 1 ≤ Ψ W) (hΨmono : Monotone Ψ) (hKmono : Monotone β.Ks)
    (hBb : ∀ W, 2 * (β.Bb W : ℝ) ≤ Ψ W - 1)
    (hleaf : ∀ W, 1 ≤ W → (β.Lb W : ℝ) ≤ Φ W / 4)
    (hsplit : ∀ W, ∑ a ∈ Ioo 0 W, (2 * (β.Pb a (W - a) : ℝ) + 1) * Φ a * Φ (W - a) *
        Ψ (min a (W - a)) ^ (β.Ks (min a (W - a)) + 1) ≤ Φ W / 4) :
    ∀ W s, ((codes β W s).card : ℝ) ≤ Φ W * Ψ W ^ (min s (β.Ks W + 1)) := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ihW =>
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  have hpow : ∀ n e, 0 ≤ Ψ n ^ e := fun n e => pow_nonneg (by linarith [hΨ n]) _
  have hparts := card_codes_parts β W s
  set m := min s (β.Ks W + 1) with hm
  -- leaves
  have hL : (((if 1 ≤ W then β.Lb W else 0 : ℕ)) : ℝ) ≤ Φ W / 4 := by
    split_ifs with h
    · exact hleaf W h
    · simp; linarith [hΦ W]
  -- nodes
  have hN : (∑ a ∈ Ioo 0 W, ((codes β a s).card * (codes β (W - a) s).card *
        (2 * β.Pb a (W - a) + 1) : ℕ) : ℝ) ≤ Ψ W ^ m * (Φ W / 4) := by
    push_cast
    refine le_trans (Finset.sum_le_sum (g := fun a => Ψ W ^ m *
      ((2 * (β.Pb a (W - a) : ℝ) + 1) * Φ a * Φ (W - a) *
        Ψ (min a (W - a)) ^ (β.Ks (min a (W - a)) + 1))) fun a ha => ?_) ?_
    · rw [mem_Ioo] at ha
      have h1 := ihW a ha.2 s
      have h2 := ihW (W - a) (by omega) s
      have h3 := pow_pair Ψ β.Ks hΨ hΨmono hKmono a (W - a) s
      rw [Nat.add_sub_cancel' ha.2.le] at h3
      have hP : (0 : ℝ) ≤ 2 * (β.Pb a (W - a) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ β.Pb a (W - a) := Nat.cast_nonneg _
        linarith
      have hca : (0 : ℝ) ≤ ((codes β a s).card : ℝ) := Nat.cast_nonneg _
      have hcb : (0 : ℝ) ≤ ((codes β (W - a) s).card : ℝ) := Nat.cast_nonneg _
      calc ((codes β a s).card : ℝ) * (codes β (W - a) s).card * (2 * (β.Pb a (W - a) : ℝ) + 1)
          ≤ (Φ a * Ψ a ^ (min s (β.Ks a + 1))) * (Φ (W - a) * Ψ (W - a) ^ (min s (β.Ks (W - a) + 1)))
              * (2 * (β.Pb a (W - a) : ℝ) + 1) := by
            gcongr
            all_goals exact mul_nonneg (hΦ _) (hpow _ _)
        _ = (2 * (β.Pb a (W - a) : ℝ) + 1) * Φ a * Φ (W - a) *
              (Ψ a ^ (min s (β.Ks a + 1)) * Ψ (W - a) ^ (min s (β.Ks (W - a) + 1))) := by ring
        _ ≤ (2 * (β.Pb a (W - a) : ℝ) + 1) * Φ a * Φ (W - a) *
              (Ψ W ^ m * Ψ (min a (W - a)) ^ (β.Ks (min a (W - a)) + 1)) := by
            gcongr
            · exact mul_nonneg (mul_nonneg hP (hΦ a)) (hΦ _)
        _ = _ := by ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsplit W) (hpow _ _)
  -- births
  have hB : (∑ k ∈ range m, ((β.Bb W * (codes β W k).card : ℕ) : ℝ)) ≤
      Φ W * (Ψ W ^ m - 1) / 2 := by
    have hterm : ∀ k ∈ range m, ((β.Bb W * (codes β W k).card : ℕ) : ℝ) ≤
        Φ W * ((Ψ W - 1) / 2) * Ψ W ^ k := by
      intro k hk
      have hk' : k < m := mem_range.1 hk
      have hks : k < s := lt_of_lt_of_le hk' (min_le_left _ _)
      have hkK : k < β.Ks W + 1 := lt_of_lt_of_le hk' (min_le_right _ _)
      have h1 := ihs k hks
      rw [min_eq_left hkK.le] at h1
      push_cast
      have hb := hBb W
      calc (β.Bb W : ℝ) * (codes β W k).card ≤ ((Ψ W - 1) / 2) * (Φ W * Ψ W ^ k) := by
            gcongr
            · linarith [hBb W]
            · linarith [hBb W]
        _ = _ := by ring
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have g := geom_sum_mul (Ψ W) m
    have hg : (∑ i ∈ range m, Ψ W ^ i) * ((Ψ W - 1) / 2) = (Ψ W ^ m - 1) / 2 := by
      linarith
    rw [show Φ W * ((Ψ W - 1) / 2) * ∑ i ∈ range m, Ψ W ^ i =
      Φ W * ((∑ i ∈ range m, Ψ W ^ i) * ((Ψ W - 1) / 2)) by ring, hg]
    apply le_of_eq; ring
  have hcast : ((codes β W s).card : ℝ) ≤ (((if 1 ≤ W then β.Lb W else 0 : ℕ)) : ℝ) +
      (∑ a ∈ Ioo 0 W, ((codes β a s).card * (codes β (W - a) s).card *
        (2 * β.Pb a (W - a) + 1) : ℕ) : ℝ) +
      ∑ k ∈ range m, ((β.Bb W * (codes β W k).card : ℕ) : ℝ) := by
    exact_mod_cast hparts
  have h1 : (1 : ℝ) ≤ Ψ W ^ m := one_le_pow₀ (hΨ W)
  have h0 := hΦ W
  have hmul : Φ W ≤ Φ W * Ψ W ^ m := le_mul_of_one_le_right h0 h1
  linarith

end PR
