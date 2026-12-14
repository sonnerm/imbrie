import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Int.Interval
import Mathlib.Order.CompletePartialOrder

/-! # QRTagSumPack · integer packing and the tag arithmetic of `TagSumW` (Theorem 2.1)

Log: `QR_TAGSUM_log.md`. New file; nothing existing edited.

* `pack_sum` (PDF Lemma 2.5): disjoint integer intervals `[y_v − K m_v, y_v + K m_v]` with centres in `[ℓ, u]`
  give `Σ m_v ≤ (u − ℓ)/(2K) + M`, `M` any bound of the `m_v`. No rounding, no sorting.
* `assembly_abs`: the abstract assembly over `D` groups.
* `total_arith`: with `K = 320000`, `u − ℓ ≤ 144978 n`, `M ≤ (100/289) n`, `D ≤ 77760`:
  `77760 · (144978/640000 + 100/289) n = 12866685003/289000 n ≤ 45742 n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace QRTagSum

open Finset

/-- **Lemma 2.5, integer form**: for a nonempty family. -/
theorem pack_int {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (y : α → ℤ) (m : α → ℕ)
    (K : ℕ) (ℓ u : ℤ) (M : ℕ) (hM : ∀ v ∈ s, m v ≤ M) (hy : ∀ v ∈ s, ℓ ≤ y v ∧ y v ≤ u)
    (hd : Set.PairwiseDisjoint (↑s : Set α) fun v => Finset.Icc (y v - K * m v) (y v + K * m v)) :
    2 * (K : ℤ) * (∑ v ∈ s, (m v : ℤ)) + s.card ≤ (u - ℓ) + 2 * K * M + 1 := by
  have h1 : (s.biUnion fun v => Finset.Icc (y v - K * m v) (y v + K * m v)).card =
      ∑ v ∈ s, (Finset.Icc (y v - K * m v) (y v + K * m v)).card := Finset.card_biUnion hd
  have h2 : (s.biUnion fun v => Finset.Icc (y v - K * m v) (y v + K * m v)) ⊆
      Finset.Icc (ℓ - K * M) (u + K * M) := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hz
    rw [Finset.mem_Icc] at hzv ⊢
    have := hM v hv
    have h3 : (K : ℤ) * m v ≤ K * M := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
    have := hy v hv
    constructor <;> omega
  have h3 := Finset.card_le_card h2
  have h4 : ∀ v ∈ s, ((Finset.Icc (y v - K * m v) (y v + K * m v)).card : ℤ) = 2 * K * m v + 1 := by
    intro v _
    rw [Int.card_Icc]
    have : (0 : ℤ) ≤ y v + K * m v + 1 - (y v - K * m v) := by
      have : (0 : ℤ) ≤ K * m v := by positivity
      omega
    rw [Int.toNat_of_nonneg this]; ring
  have h5 : ((s.biUnion fun v => Finset.Icc (y v - K * m v) (y v + K * m v)).card : ℤ) =
      2 * K * (∑ v ∈ s, (m v : ℤ)) + s.card := by
    rw [h1]; push_cast
    rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have h6 : (((Finset.Icc (ℓ - K * M) (u + K * M)).card : ℕ) : ℤ) = (u - ℓ) + 2 * K * M + 1 := by
    rw [Int.card_Icc]
    obtain ⟨v, hv⟩ := hs
    have := hy v hv
    have : (0 : ℤ) ≤ K * M := by positivity
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have h7 : ((s.biUnion fun v => Finset.Icc (y v - K * m v) (y v + K * m v)).card : ℤ) ≤
      (((Finset.Icc (ℓ - K * M) (u + K * M)).card : ℕ) : ℤ) := by exact_mod_cast h3
  rw [h5, h6] at h7
  exact h7

/-- **Lemma 2.5** (real form; the empty family is the case `ℓ ≤ u`, `0 ≤ M`). -/
theorem pack_sum {α : Type*} [DecidableEq α] (s : Finset α) (y : α → ℤ) (m : α → ℕ)
    (K : ℕ) (hK : 1 ≤ K) (ℓ u : ℤ) (hℓu : ℓ ≤ u) (M : ℕ) (hM : ∀ v ∈ s, m v ≤ M)
    (hy : ∀ v ∈ s, ℓ ≤ y v ∧ y v ≤ u)
    (hd : Set.PairwiseDisjoint (↑s : Set α) fun v => Finset.Icc (y v - K * m v) (y v + K * m v)) :
    ((∑ v ∈ s, m v : ℕ) : ℝ) ≤ ((u - ℓ : ℤ) : ℝ) / (2 * K) + M := by
  have hK' : (0 : ℝ) < 2 * K := by positivity
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ ((u - ℓ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u - ℓ)
    positivity
  · have h := pack_int s hs y m K ℓ u M hM hy hd
    have hc : (1 : ℤ) ≤ s.card := by exact_mod_cast hs.card_pos
    have h' : (2 * (K : ℤ)) * (∑ v ∈ s, (m v : ℤ)) ≤ (u - ℓ) + 2 * K * M := by omega
    have h'' : (2 * (K : ℝ)) * ((∑ v ∈ s, m v : ℕ) : ℝ) ≤ ((u - ℓ : ℤ) : ℝ) + 2 * K * M := by
      have := (Int.cast_le (R := ℝ)).mpr h'
      push_cast at this ⊢
      linarith
    have he : ((u - ℓ : ℤ) : ℝ) / (2 * K) + M = (((u - ℓ : ℤ) : ℝ) + 2 * K * M) / (2 * K) := by
      field_simp
    rw [he, le_div_iff₀ hK']
    linarith

/-- **The abstract assembly**: rows `v` in `D` groups; the rows of a group have pairwise disjoint regions
`R v`; every row of nonzero tag `m_v ≤ M` has a centre `y_v ∈ [ℓ, u]` with `[y_v − K m_v, y_v + K m_v] ⊆ R v`.
Then `Σ_v m_v ≤ D ((u − ℓ)/(2K) + M)`. -/
theorem assembly_abs {ι : Type*} [Fintype ι] (D : ℕ) (grp : ι → Fin D) (tag : ι → ℕ) (R : ι → Set ℤ)
    (K : ℕ) (hK : 1 ≤ K) (ℓ u : ℤ) (hℓu : ℓ ≤ u) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ v, (tag v : ℝ) ≤ M)
    (hsep : ∀ v w, grp v = grp w → v ≠ w → Disjoint (R v) (R w))
    (hrow : ∀ v, tag v ≠ 0 → ∃ y : ℤ, ℓ ≤ y ∧ y ≤ u ∧
      ↑(Finset.Icc (y - K * tag v) (y + K * tag v)) ⊆ R v) :
    ((∑ v, tag v : ℕ) : ℝ) ≤ D * (((u - ℓ : ℤ) : ℝ) / (2 * K) + M) := by
  classical
  choose! y hy using hrow
  have hfib : (∑ v, tag v) = ∑ g : Fin D, ∑ v ∈ Finset.univ.filter (fun v => grp v = g), tag v :=
    (Finset.sum_fiberwise Finset.univ grp tag).symm
  have hg : ∀ g : Fin D, ((∑ v ∈ Finset.univ.filter (fun v => grp v = g), tag v : ℕ) : ℝ) ≤
      ((u - ℓ : ℤ) : ℝ) / (2 * K) + M := by
    intro g
    set s := (Finset.univ.filter fun v => grp v = g).filter (fun v => tag v ≠ 0) with hs
    have h0 : (∑ v ∈ Finset.univ.filter (fun v => grp v = g), tag v) = ∑ v ∈ s, tag v := by
      rw [hs, Finset.sum_filter_ne_zero]
    rw [h0]
    have hMn : ∀ v ∈ s, tag v ≤ ⌊M⌋₊ := fun v _ => Nat.le_floor (hM v)
    have h1 := pack_sum s y tag K hK ℓ u hℓu ⌊M⌋₊ hMn
      (fun v hv => ⟨(hy v (Finset.mem_filter.mp hv).2).1, (hy v (Finset.mem_filter.mp hv).2).2.1⟩)
      (by
        intro v hv w hw hvw
        have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
        have hw' := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        have hgv := (Finset.mem_filter.mp hv'.1).2
        have hgw := (Finset.mem_filter.mp hw'.1).2
        have hsp := hsep v w (hgv.trans hgw.symm) hvw
        have a1 := (hy v hv'.2).2.2
        have a2 := (hy w hw'.2).2.2
        simp only [Function.onFun]
        rw [← Finset.disjoint_coe]
        exact Set.disjoint_of_subset a1 a2 hsp)
    exact h1.trans (by have := Nat.floor_le hM0; linarith)
  rw [hfib, Nat.cast_sum]
  calc ∑ g : Fin D, ((∑ v ∈ Finset.univ.filter (fun v => grp v = g), tag v : ℕ) : ℝ)
      ≤ ∑ _g : Fin D, (((u - ℓ : ℤ) : ℝ) / (2 * K) + M) := Finset.sum_le_sum fun g _ => hg g
    _ = D * (((u - ℓ : ℤ) : ℝ) / (2 * K) + M) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The numerics** (PDF Theorem 2.1, last display): `77760 (144978/640000 + 100/289) = 12866685003/289000
< 45742`. -/
theorem total_arith (D : ℕ) (hD : D ≤ 77760) (n : ℝ) (hn : 0 ≤ n) :
    (D : ℝ) * (144978 * n / (2 * ((320000 : ℕ) : ℝ)) + 100 / 289 * n) ≤ 45742 * n := by
  have hD' : (D : ℝ) ≤ 77760 := by exact_mod_cast hD
  have h0 : (0 : ℝ) ≤ 144978 * n / (2 * ((320000 : ℕ) : ℝ)) + 100 / 289 * n := by positivity
  calc (D : ℝ) * _ ≤ 77760 * (144978 * n / (2 * ((320000 : ℕ) : ℝ)) + 100 / 289 * n) :=
        mul_le_mul_of_nonneg_right hD' h0
    _ ≤ 45742 * n := by push_cast; nlinarith

end QRTagSum
