import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Elementary combinatorics of an interval tree: abstract frontier estimates

Abstract finite-combinatorics lemmas (`TA.card_biUnion_le_sum`, `TA.abs_T3`, `TA.abs_T4` and their
double-counting helpers) used by `QUY1Frontier`, `QUY1Budget`, and `QUY1Sharp`.
-/

namespace TA

/-! ### Abstract finite combinatorics -/

section Abstract

set_option linter.unusedSectionVars false

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

theorem sum_card_swap (U : Finset ℕ) (cl : ι → Finset ℕ) (S : Finset ι)
    (hS : ∀ l ∈ S, cl l ⊆ U) :
    ∑ l ∈ S, (cl l).card = ∑ x ∈ U, (S.filter (fun l => x ∈ cl l)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := U) (fun l x => x ∈ cl l)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l hl => ?_
  congr 1
  rw [Finset.filter_mem_eq_inter]
  exact (Finset.inter_eq_right.2 (hS l hl)).symm

theorem one_le_mult (LP : Finset ι) (cl : ι → Finset ℕ) {x : ℕ} (hx : x ∈ LP.biUnion cl) :
    1 ≤ (LP.filter (fun l => x ∈ cl l)).card := by
  obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.1 hx
  exact Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hxl⟩⟩

theorem sum_mult_sub (LP : Finset ι) (cl : ι → Finset ℕ) :
    ∑ x ∈ LP.biUnion cl, ((LP.filter (fun l => x ∈ cl l)).card - 1) + (LP.biUnion cl).card
      = ∑ l ∈ LP, (cl l).card := by
  rw [sum_card_swap (LP.biUnion cl) cl LP (fun l hl => Finset.subset_biUnion_of_mem cl hl),
    Finset.card_eq_sum_ones (LP.biUnion cl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := one_le_mult LP cl hx
  omega

theorem card_biUnion_le_sum (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l) :
    (LP.biUnion cl).card ≤ ∑ l ∈ LP, ml l :=
  (Finset.card_biUnion_le).trans (Finset.sum_le_sum hle)

theorem abs_T3 (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l) :
    ((LP.biUnion cl).filter (fun x => 1 < (LP.filter (fun l => x ∈ cl l)).card)).card
      ≤ ∑ l ∈ LP, ml l - (LP.biUnion cl).card := by
  have h1 : ((LP.biUnion cl).filter (fun x => 1 < (LP.filter (fun l => x ∈ cl l)).card)).card
      ≤ ∑ x ∈ LP.biUnion cl, ((LP.filter (fun l => x ∈ cl l)).card - 1) := by
    calc _ = ∑ _x ∈ (LP.biUnion cl).filter
            (fun x => 1 < (LP.filter (fun l => x ∈ cl l)).card), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ (LP.biUnion cl).filter
            (fun x => 1 < (LP.filter (fun l => x ∈ cl l)).card),
            ((LP.filter (fun l => x ∈ cl l)).card - 1) :=
          Finset.sum_le_sum fun x hx => by
            have := (Finset.mem_filter.1 hx).2
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 := sum_mult_sub LP cl
  have h3 := Finset.sum_le_sum hle
  omega

theorem abs_T4 (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l)
    (F : Finset κ) (G : κ → Finset ι) (hG : ∀ p ∈ F, G p ⊆ LP)
    (hdisj : (↑F : Set κ).PairwiseDisjoint G) (Ox : Finset ℕ) :
    (LP.biUnion cl \ Ox).card
      + ∑ p ∈ F, (∑ l ∈ G p, ml l - ((G p).biUnion cl \ Ox).card) ≤ ∑ l ∈ LP, ml l := by
  have hHL : F.biUnion G ⊆ LP := Finset.biUnion_subset.2 hG
  have hH : ∑ p ∈ F, ∑ l ∈ G p, ml l = ∑ l ∈ F.biUnion G, ml l :=
    (Finset.sum_biUnion hdisj).symm
  have hsplit := Finset.sum_sdiff (f := ml) hHL
  have hpl : ∀ p ∈ F, ((G p).biUnion cl \ Ox).card ≤ ∑ l ∈ G p, ml l := fun p hp =>
    (Finset.card_le_card Finset.sdiff_subset).trans
      (card_biUnion_le_sum (G p) cl ml (fun l hl => hle l (hG p hp hl)))
  have hcover : LP.biUnion cl \ Ox ⊆
      F.biUnion (fun p => (G p).biUnion cl \ Ox) ∪ (LP \ F.biUnion G).biUnion cl := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.1 hx1
    by_cases hlH : l ∈ F.biUnion G
    · obtain ⟨p, hp, hlp⟩ := Finset.mem_biUnion.1 hlH
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_sdiff.2
        ⟨Finset.mem_biUnion.2 ⟨l, hlp, hxl⟩, hx2⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_sdiff.2 ⟨hl, hlH⟩, hxl⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (F.biUnion (fun p => (G p).biUnion cl \ Ox))
    ((LP \ F.biUnion G).biUnion cl)
  have h3 : (F.biUnion (fun p => (G p).biUnion cl \ Ox)).card
      ≤ ∑ p ∈ F, ((G p).biUnion cl \ Ox).card := Finset.card_biUnion_le
  have h4 : ((LP \ F.biUnion G).biUnion cl).card ≤ ∑ l ∈ LP \ F.biUnion G, ml l :=
    card_biUnion_le_sum _ cl ml (fun l hl => hle l (Finset.mem_sdiff.1 hl).1)
  have h5 : ∑ p ∈ F, (∑ l ∈ G p, ml l - ((G p).biUnion cl \ Ox).card)
      + ∑ p ∈ F, ((G p).biUnion cl \ Ox).card = ∑ p ∈ F, ∑ l ∈ G p, ml l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hpl p hp)
  omega

end Abstract

end TA
