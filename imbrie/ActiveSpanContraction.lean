import Mathlib

/-! # The contraction lemma for active spans (pure combinatorics)

A finite rooted tree whose leaves carry sets of cells `I ℓ ⊆ Fin n` and masses `m ℓ`.

**Tree type.** Positions are addresses `List ℕ` (the root is `[]`, the `i`-th child of `v` is
`v ++ [i]`).  A tree is `Tree n`: a finite set `leaves` of addresses that is prefix-free (no
leaf is a proper prefix of another), together with `I ℓ` and `m ℓ` for the leaves, with
`card (I ℓ) ≤ m ℓ`.  The nodes are the prefixes of leaves; arbitrary finite arity.  Leaves are
counted as positions (addresses), so two distinct leaves with the same cell set both count.
Internal data are derived: `I v = ⋃ {I ℓ | ℓ leaf below v}`, `m v = Σ {m ℓ | ℓ leaf below v}`;
`mass_additive` says that `m v` is the sum over children.
The interval property (`IsInterval`) is a predicate, assumed nowhere (theorems 1-4 do not
need it); the witness verifies it.

**Antichain / incomparable.** Two addresses are comparable if one is a prefix of the other
(ancestor relation); an antichain is a finite set of nodes, pairwise incomparable.

`O` = cells covered by at least two leaves (with multiplicity), `π v = card (I v \ O)`,
`d v = m v - π v` (in `ℤ`).
-/

namespace ImbrieModel.ActiveSpan

open Finset

/-- A finite rooted tree with leaves carrying cell sets and masses. -/
structure Tree (n : ℕ) where
  leaves : Finset (List ℕ)
  I : List ℕ → Finset (Fin n)
  m : List ℕ → ℕ
  prefixFree : ∀ ℓ ∈ leaves, ∀ ℓ' ∈ leaves, ℓ <+: ℓ' → ℓ = ℓ'
  mass_ge : ∀ ℓ ∈ leaves, (I ℓ).card ≤ m ℓ

/-- An interval of cells. -/
def IsInterval {n : ℕ} (s : Finset (Fin n)) : Prop := ∃ lo hi : Fin n, s = Finset.Icc lo hi

/-- Two addresses are incomparable: neither is an ancestor of the other. -/
def Incomparable (v w : List ℕ) : Prop := ¬ v <+: w ∧ ¬ w <+: v

namespace Tree

variable {n : ℕ} (T : Tree n)

/-- The leaves below (or equal to) the position `v`. -/
def below (v : List ℕ) : Finset (List ℕ) := T.leaves.filter (fun ℓ => v <+: ℓ)

/-- Nodes are the prefixes of leaves. -/
def IsNode (v : List ℕ) : Prop := ∃ ℓ ∈ T.leaves, v <+: ℓ

/-- The children of `v`: the addresses `v ++ [i]` that are prefixes of leaves below `v`. -/
def children (v : List ℕ) : Finset (List ℕ) := (T.below v).image (fun ℓ => ℓ.take (v.length + 1))

/-- Cell set of a position: the union over the leaves below. -/
def cells (v : List ℕ) : Finset (Fin n) := (T.below v).biUnion T.I

/-- Mass of a position: the sum over the leaves below. -/
def mass (v : List ℕ) : ℕ := ∑ ℓ ∈ T.below v, T.m ℓ

/-- Number of leaves (as positions) that visit the cell `c`. -/
def cov (c : Fin n) : ℕ := (T.leaves.filter (fun ℓ => c ∈ T.I ℓ)).card

/-- Repeated cells: visited by at least two leaves. -/
def O : Finset (Fin n) := Finset.univ.filter (fun c => 2 ≤ T.cov c)

/-- `π v = card (I v \ O)`. -/
def pi (v : List ℕ) : ℕ := (T.cells v \ T.O).card

/-- The defect `d v = m v - π v`. -/
def d (v : List ℕ) : ℤ := (T.mass v : ℤ) - (T.pi v : ℤ)

/-- `N - R` for the root. -/
def Delta : ℤ := (T.mass [] : ℤ) - (T.cells []).card

/-- A finite set of nodes, pairwise incomparable. -/
def IsAntichain (A : Finset (List ℕ)) : Prop :=
  (∀ v ∈ A, T.IsNode v) ∧ ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Incomparable v w

theorem mem_cells {v : List ℕ} {c : Fin n} :
    c ∈ T.cells v ↔ ∃ ℓ ∈ T.leaves, v <+: ℓ ∧ c ∈ T.I ℓ := by
  simp [cells, below, mem_biUnion, and_assoc]

theorem below_nil : T.below [] = T.leaves := by
  simp [below]

theorem O_subset_cells : T.O ⊆ T.cells [] := by
  intro c hc
  have h2 : 2 ≤ T.cov c := by simpa [O] using hc
  have : (T.leaves.filter (fun ℓ => c ∈ T.I ℓ)).Nonempty := by
    rw [← card_pos]; unfold cov at h2; omega
  obtain ⟨ℓ, hℓ⟩ := this
  rw [mem_filter] at hℓ
  exact (T.mem_cells).2 ⟨ℓ, hℓ.1, List.nil_prefix, hℓ.2⟩

/-- A cell outside `O` lies in at most one leaf. -/
theorem leaf_unique {c : Fin n} (hc : c ∉ T.O) {ℓ ℓ' : List ℕ} (hℓ : ℓ ∈ T.leaves)
    (hℓ' : ℓ' ∈ T.leaves) (h1 : c ∈ T.I ℓ) (h2 : c ∈ T.I ℓ') : ℓ = ℓ' := by
  have hlt : T.cov c ≤ 1 := by
    by_contra h
    exact hc (by simp [O]; omega)
  have := Finset.card_le_one.1 hlt ℓ (by simp [hℓ, h1]) ℓ' (by simp [hℓ', h2])
  exact this

/-- **Theorem 1.** At most `Δ` cells are repeated. -/
theorem repeated_card_le : (T.O.card : ℤ) ≤ T.Delta := by
  -- double counting
  have hdc : ∑ ℓ ∈ T.leaves, (T.I ℓ).card = ∑ c : Fin n, T.cov c := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T.leaves) (t := (Finset.univ : Finset (Fin n))) (fun ℓ c => c ∈ T.I ℓ)
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, cov] using this
  have hm : ∑ ℓ ∈ T.leaves, (T.I ℓ).card ≤ T.mass [] := by
    rw [mass, below_nil]
    exact Finset.sum_le_sum (fun ℓ hℓ => T.mass_ge ℓ hℓ)
  have hU : (T.cells []).card + T.O.card ≤ ∑ c : Fin n, T.cov c := by
    have h1 : (T.cells []).card = ∑ c : Fin n, if c ∈ T.cells [] then 1 else 0 := by
      simp
    have h2 : T.O.card = ∑ c : Fin n, if c ∈ T.O then 1 else 0 := by
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun c _ => ?_)
    by_cases hO : c ∈ T.O
    · have h2 : 2 ≤ T.cov c := by simpa [O] using hO
      have := T.O_subset_cells hO
      simp [hO, this]; omega
    · by_cases hU : c ∈ T.cells []
      · obtain ⟨ℓ, hℓ, -, hc⟩ := (T.mem_cells).1 hU
        have : 0 < T.cov c := by
          unfold cov; rw [card_pos]; exact ⟨ℓ, by simp [hℓ, hc]⟩
        simp [hO, hU]; omega
      · simp [hO, hU]
  unfold Delta
  omega

/-- The defect as a sum of nonnegative leaf contributions. -/
def g (ℓ : List ℕ) : ℤ := (T.m ℓ : ℤ) - ((T.I ℓ \ T.O).card : ℤ)

theorem g_nonneg {ℓ : List ℕ} (hℓ : ℓ ∈ T.leaves) : 0 ≤ T.g ℓ := by
  have h1 := T.mass_ge ℓ hℓ
  have h2 : (T.I ℓ \ T.O).card ≤ (T.I ℓ).card := Finset.card_le_card Finset.sdiff_subset
  unfold g; omega

theorem pi_eq (v : List ℕ) : T.pi v = ∑ ℓ ∈ T.below v, (T.I ℓ \ T.O).card := by
  have : T.cells v \ T.O = (T.below v).biUnion (fun ℓ => T.I ℓ \ T.O) := by
    ext c
    simp only [cells, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨⟨ℓ, hℓ, hc⟩, hO⟩; exact ⟨ℓ, hℓ, hc, hO⟩
    · rintro ⟨ℓ, hℓ, hc, hO⟩; exact ⟨⟨ℓ, hℓ, hc⟩, hO⟩
  unfold pi
  rw [this, Finset.card_biUnion]
  intro ℓ hℓ ℓ' hℓ' hne
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro c hc hc'
  rw [mem_sdiff] at hc hc'
  have hl := (mem_filter.1 hℓ).1
  have hl' := (mem_filter.1 hℓ').1
  exact hne (T.leaf_unique hc.2 hl hl' hc.1 hc'.1)

theorem d_eq (v : List ℕ) : T.d v = ∑ ℓ ∈ T.below v, T.g ℓ := by
  unfold d mass g
  rw [pi_eq, Finset.sum_sub_distrib]
  push_cast
  rfl

theorem d_nonneg (v : List ℕ) : 0 ≤ T.d v := by
  rw [d_eq]
  exact Finset.sum_nonneg (fun ℓ hℓ => T.g_nonneg (mem_filter.1 hℓ).1)

/-- Splitting a sum over the leaves below a non-leaf `v` along its children. -/
theorem sum_below_children {M : Type*} [AddCommMonoid M] (f : List ℕ → M) {v : List ℕ}
    (hv : v ∉ T.leaves) :
    ∑ ℓ ∈ T.below v, f ℓ = ∑ w ∈ T.children v, ∑ ℓ ∈ T.below w, f ℓ := by
  have hmaps : ∀ ℓ ∈ T.below v, ℓ.take (v.length + 1) ∈ T.children v :=
    fun ℓ hℓ => mem_image_of_mem _ hℓ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  congr 1
  obtain ⟨ℓ', hℓ', rfl⟩ := mem_image.1 hw
  obtain ⟨hℓ'L, hvℓ'⟩ := mem_filter.1 hℓ'
  obtain ⟨s, rfl⟩ := hvℓ'
  have hs : s ≠ [] := by
    rintro rfl
    exact hv (by simpa using hℓ'L)
  have hw : (v ++ s).take (v.length + 1) = v ++ s.take 1 := by
    rw [List.take_append]; simp
  have hlen : (v ++ s.take 1).length = v.length + 1 := by
    cases s with
    | nil => exact absurd rfl hs
    | cons a t => simp
  ext ℓ
  simp only [below, mem_filter]
  constructor
  · rintro ⟨⟨hL, -⟩, hℓ⟩
    exact ⟨hL, hℓ ▸ List.take_prefix _ _⟩
  · rintro ⟨hL, hp⟩
    rw [hw] at hp ⊢
    refine ⟨⟨hL, (List.prefix_append v _).trans hp⟩, ?_⟩
    have := List.prefix_iff_eq_take.1 hp
    rw [hlen] at this
    exact this.symm

/-- Additivity of the mass over children. -/
theorem mass_additive {v : List ℕ} (hv : v ∉ T.leaves) :
    T.mass v = ∑ w ∈ T.children v, T.mass w :=
  T.sum_below_children T.m hv

/-- Additivity of the defect over children. -/
theorem d_additive {v : List ℕ} (hv : v ∉ T.leaves) :
    T.d v = ∑ w ∈ T.children v, T.d w := by
  rw [d_eq, T.sum_below_children T.g hv]
  exact Finset.sum_congr rfl (fun w _ => (T.d_eq w).symm)

/-- Additivity of `π` over children. -/
theorem pi_additive {v : List ℕ} (hv : v ∉ T.leaves) :
    T.pi v = ∑ w ∈ T.children v, T.pi w := by
  rw [pi_eq, T.sum_below_children (fun ℓ => (T.I ℓ \ T.O).card) hv]
  exact Finset.sum_congr rfl (fun w _ => (T.pi_eq w).symm)

/-- **Theorem 2.** `d root ≤ 2 Δ` (and `d root = Δ + card O`). -/
theorem d_root_eq : T.d [] = T.Delta + T.O.card := by
  unfold d Delta pi
  rw [Finset.card_sdiff_of_subset T.O_subset_cells]
  have : T.O.card ≤ (T.cells []).card := Finset.card_le_card T.O_subset_cells
  omega

theorem d_root_le : T.d [] ≤ 2 * T.Delta := by
  have := T.repeated_card_le
  rw [d_root_eq]; omega

/-- **Theorem 3.** The total defect over an antichain is at most `d root`. -/
theorem sum_d_antichain_le {A : Finset (List ℕ)} (hA : T.IsAntichain A) :
    ∑ v ∈ A, T.d v ≤ T.d [] := by
  have hcomm : ∑ v ∈ A, T.d v
      = ∑ ℓ ∈ T.leaves, ((A.filter (fun v => v <+: ℓ)).card : ℤ) * T.g ℓ := by
    simp only [d_eq, below]
    rw [Finset.sum_comm' (t' := T.leaves) (s' := fun ℓ => A.filter (fun v => v <+: ℓ))]
    · refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro v ℓ
      simp only [mem_filter]
      tauto
  rw [hcomm, d_eq, below_nil]
  refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
  have hcard : (A.filter (fun v => v <+: ℓ)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro v hv w hw
    obtain ⟨hvA, hvℓ⟩ := mem_filter.1 hv
    obtain ⟨hwA, hwℓ⟩ := mem_filter.1 hw
    by_contra hne
    have := hA.2 v hvA w hwA hne
    rcases List.prefix_or_prefix_of_prefix hvℓ hwℓ with h | h
    · exact this.1 h
    · exact this.2 h
  have hg := T.g_nonneg hℓ
  have : ((A.filter (fun v => v <+: ℓ)).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  nlinarith

/-- **Theorem 3.** For `0 < θ`, an antichain of nodes with `d v ≥ θ · m v` has total mass at
most `2Δ/θ`.  (`θ ≤ 1` is not needed.) -/
theorem dense_antichain {A : Finset (List ℕ)} (hA : T.IsAntichain A) {θ : ℝ} (hθ : 0 < θ)
    (hd : ∀ v ∈ A, θ * (T.mass v : ℝ) ≤ (T.d v : ℝ)) :
    (∑ v ∈ A, T.mass v : ℝ) ≤ 2 * (T.Delta : ℝ) / θ := by
  rw [le_div_iff₀ hθ]
  have h1 : θ * (∑ v ∈ A, T.mass v : ℝ) ≤ ∑ v ∈ A, (T.d v : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hd
  have h2 : (∑ v ∈ A, (T.d v : ℝ)) ≤ (T.d [] : ℝ) := by
    exact_mod_cast T.sum_d_antichain_le hA
  have h3 : (T.d [] : ℝ) ≤ 2 * (T.Delta : ℝ) := by exact_mod_cast T.d_root_le
  nlinarith

/-- **Theorem 4.** Incomparable positions share no cell outside `O`. -/
theorem incomparable_disjoint {v w : List ℕ} (h : Incomparable v w) :
    Disjoint (T.cells v \ T.O) (T.cells w \ T.O) := by
  rw [Finset.disjoint_left]
  intro c hv hw
  rw [mem_sdiff] at hv hw
  obtain ⟨ℓ, hℓ, hvℓ, hcℓ⟩ := (T.mem_cells).1 hv.1
  obtain ⟨ℓ', hℓ', hwℓ', hcℓ'⟩ := (T.mem_cells).1 hw.1
  have := T.leaf_unique hv.2 hℓ hℓ' hcℓ hcℓ'
  subst this
  rcases List.prefix_or_prefix_of_prefix hvℓ hwℓ' with h' | h'
  · exact h.1 h'
  · exact h.2 h'

end Tree

/-! ## Witness

Cells `Fin 5`.  Leaves `[0]` (cells `0..2`, mass 3), `[1,0]` (cells `2..3`, mass 2),
`[1,1]` (cell `4`, mass 1).  The first two overlap in cell `2`.  Root: cells `0..4`, `N = 6`,
`R = 5`, `Δ = 1`; `O = {2}`; `d root = 2 = 2Δ`.  The internal node `[1]` has cells `2..4`,
`m = 3`, `π = 2`, `d = 1`.  The antichain `{[0],[1]}` has `d v = 1 = (1/3) m v`, total mass
`6 = 2Δ/θ`, so the bound is attained. -/

/-- The witness tree. -/
def W : Tree 5 where
  leaves := {[0], [1, 0], [1, 1]}
  I := fun ℓ => if ℓ = [0] then Finset.Icc 0 2 else if ℓ = [1, 0] then Finset.Icc 2 3
    else if ℓ = [1, 1] then Finset.Icc 4 4 else ∅
  m := fun ℓ => if ℓ = [0] then 3 else if ℓ = [1, 0] then 2 else if ℓ = [1, 1] then 1 else 0
  prefixFree := by decide
  mass_ge := by decide

theorem W_three_leaves : 3 ≤ W.leaves.card := by decide

theorem W_overlap : (W.I [0] ∩ W.I [1, 0]).Nonempty := by decide

theorem W_O : W.O = {2} := by decide

theorem W_mass_root : W.mass [] = 6 := by decide

theorem W_cells_root : W.cells [] = Finset.univ := by decide

theorem W_Delta : W.Delta = 1 := by decide

theorem W_d_root : W.d [] = 2 := by decide

theorem W_node : W.cells [1] = Finset.Icc 2 4 ∧ W.mass [1] = 3 ∧ W.pi [1] = 2 ∧ W.d [1] = 1 := by
  decide

theorem W_children : W.children [1] = {[1, 0], [1, 1]} := by decide

/-- All nodes (prefixes of leaves) have interval cell sets. -/
theorem W_intervals : ∀ v, W.IsNode v → IsInterval (W.cells v) := by
  intro v ⟨ℓ, hℓ, hp⟩
  have hℓ' : ℓ = [0] ∨ ℓ = [1, 0] ∨ ℓ = [1, 1] := by simpa [W] using hℓ
  have hv : v ∈ ℓ.inits := (List.mem_inits _ _).2 hp
  have key : v = [] ∨ v = [0] ∨ v = [1] ∨ v = [1, 0] ∨ v = [1, 1] := by
    rcases hℓ' with rfl | rfl | rfl <;> simp [List.inits] at hv <;> tauto
  rcases key with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 4, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨2, 4, by decide⟩
  · exact ⟨2, 3, by decide⟩
  · exact ⟨4, 4, by decide⟩

/-- The antichain `{[0],[1]}` is dense for `θ = 1/3`, and the bound is attained. -/
theorem W_antichain : W.IsAntichain {[0], [1]} := by
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨[0], by simp [W], List.prefix_refl _⟩
    · exact ⟨[1, 0], by simp [W], by simp⟩
  · intro v hv w hw hne
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
      first | exact absurd rfl hne | (refine ⟨?_, ?_⟩ <;> decide)

theorem W_dense : ∀ v ∈ ({[0], [1]} : Finset (List ℕ)),
    (1 / 3 : ℝ) * (W.mass v : ℝ) ≤ (W.d v : ℝ) := by
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · have h1 : W.mass [0] = 3 := by decide
    have h2 : W.d [0] = 1 := by decide
    rw [h1, h2]; norm_num
  · have h1 : W.mass [1] = 3 := by decide
    have h2 : W.d [1] = 1 := by decide
    rw [h1, h2]; norm_num

theorem W_bound_attained :
    (∑ v ∈ ({[0], [1]} : Finset (List ℕ)), W.mass v : ℝ) = 2 * (W.Delta : ℝ) / (1 / 3) := by
  have h1 : (∑ v ∈ ({[0], [1]} : Finset (List ℕ)), W.mass v) = 6 := by decide
  have h2 : (∑ v ∈ ({[0], [1]} : Finset (List ℕ)), (W.mass v : ℝ)) = 6 := by
    exact_mod_cast h1
  rw [h2, W_Delta]; norm_num

end ImbrieModel.ActiveSpan
