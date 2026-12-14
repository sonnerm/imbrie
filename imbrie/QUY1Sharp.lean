import imbrie.QUY1Tree
import imbrie.QUY1Frontier
import imbrie.QUBxTree

/-! # QUY1Sharp · CP2-B (3.1) sharpened: fully covered ⊂ dense, one-cell nodes dense at `θ ≤ 2/3`

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

**Source.** `cell_budget.md` §3.2 ("a fully covered node has `|π I_v| = 0`, dense for every
`θ ≤ 1`"), §3.3 ("a node whose interval is one cell has `|π I_v| ≤ 1/3` and `m_v ≥ 1`, so
`m_v − |π I_v| ≥ (2/3) m_v ≥ θ m_v`; red origins (leaves inside one processed cell) and interior roots
(maximal real nodes inside one processed cell) are such nodes"), §3.4 ("`θ ≤ 2/3`: stopped
`≤ D′/θ ≤ 2Δ/θ`, independent of `j`").

**Proved.**
* `plen_covered`, `dense_of_covered` : a fully covered node has projected length `0` and is
  `θ`-dense for `θ ≤ 1`;
* `dense_of_one_cell` : a node with at most one root cell, leaves with at most `s · m` cells,
  `s ≥ 3`, is `θ`-dense for `0 ≤ θ ≤ 2/3`;
* `dense_sum` : an antichain of `θ`-dense nodes has `θ · mass ≤ 2Δ_c` (`TA.abs_T4`, `abs_T3`);
* `frontier_AT_23` (`θ ≤ 2/3`) : on an actual tree, stops that have one root cell (red origins,
  interior roots), are fully covered or are dense: `W ≤ (2/θ)·Δ`. No processed cell enters. -/

set_option autoImplicit false

noncomputable section
open Finset QUBxTree

namespace QUY1Sharp

open QUY1Frontier

section Abstract
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- **A fully covered node has projected length `0`** (`cell_budget.md` §3.2; `TA.T7`). -/
theorem plen_covered {LP G : Finset ι} {cl : ι → Finset ℕ} (hG : G ⊆ LP)
    (h : QUY1Frontier.Covered LP cl G) :
    plen LP cl G = 0 := by
  unfold plen
  rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  intro x hx
  obtain ⟨l0, hl0, hx0⟩ := mem_biUnion.1 hx
  obtain ⟨l, hl, hlG, hxl⟩ := h l0 hl0 x hx0
  have hne : l0 ≠ l := fun e => hlG (e ▸ hl0)
  unfold rep
  refine mem_filter.2 ⟨mem_biUnion.2 ⟨l0, hG hl0, hx0⟩, ?_⟩
  have hsub : ({l0, l} : Finset ι) ⊆ LP.filter fun l' => x ∈ cl l' := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_filter.2 ⟨hG hl0, hx0⟩
    · rw [mem_singleton.1 ha]
      exact mem_filter.2 ⟨hl, hxl⟩
  have := card_le_card hsub
  rw [card_pair hne] at this
  omega

/-- **Fully covered ⊂ dense** for `θ ≤ 1`. -/
theorem dense_of_covered {LP G : Finset ι} {cl : ι → Finset ℕ} {ml : ι → ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (hG : G ⊆ LP) (h : QUY1Frontier.Covered LP cl G) : QUY1Frontier.Dense LP cl ml θ G := by
  unfold QUY1Frontier.Dense
  rw [plen_covered hG h, Nat.cast_zero, sub_zero]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hθ

omit [DecidableEq ι] in
/-- **A node with at most one cell is dense for `θ ≤ 2/3`** (`cell_budget.md` §3.3): its leaves have
at most `s · m` cells, `s ≥ 3`. -/
theorem dense_of_one_cell {LP G : Finset ι} {cl : ι → Finset ℕ} {m : ι → ℕ} {s : ℕ} (hs : 3 ≤ s)
    (hle : ∀ l ∈ G, (cl l).card ≤ s * m l) (h1 : (G.biUnion cl).card ≤ 1) {θ : ℝ}
    (hθ : θ ≤ 2 / 3) : QUY1Frontier.Dense LP cl (fun l => s * m l) θ G := by
  unfold QUY1Frontier.Dense
  have hpl : plen LP cl G ≤ (G.biUnion cl).card := card_le_card sdiff_subset
  set M : ℕ := ∑ l ∈ G, s * m l with hM
  rcases Nat.eq_zero_or_pos (G.biUnion cl).card with h0 | hpos
  · -- no cell: projected length `0`
    have : plen LP cl G = 0 := by omega
    rw [this, Nat.cast_zero, sub_zero]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  · -- one cell: some leaf has a cell, so its mass is `≥ 1` and `M ≥ s ≥ 3`
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    obtain ⟨l, hl, hxl⟩ := mem_biUnion.1 hx
    have hml : 1 ≤ m l := by
      have h1' := hle l hl
      have : 0 < (cl l).card := card_pos.2 ⟨x, hxl⟩
      by_contra hc
      push Not at hc
      have : m l = 0 := by omega
      rw [this, mul_zero] at h1'
      omega
    have hM3 : 3 ≤ M := by
      have : s * m l ≤ M := single_le_sum (f := fun l => s * m l) (fun _ _ => Nat.zero_le _) hl
      have : s ≤ s * m l := Nat.le_mul_of_pos_right s hml
      omega
    have hpl1 : plen LP cl G ≤ 1 := hpl.trans h1
    have hM3' : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
    have hpl1' : (plen LP cl G : ℝ) ≤ 1 := by exact_mod_cast hpl1
    have hθM : θ * (M : ℝ) ≤ (2 / 3) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right hθ (by linarith)
    linarith

/-- **An antichain of dense nodes** has `θ · mass ≤ 2Δ_c` (`TA.abs_T4` with the repeated cells,
`TA.abs_T3`). -/
theorem dense_sum (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l) (F : Finset κ) (G : κ → Finset ι)
    (hG : ∀ p ∈ F, G p ⊆ LP) (hdisj : (↑F : Set κ).PairwiseDisjoint G) {θ : ℝ}
    (hd : ∀ p ∈ F, QUY1Frontier.Dense LP cl ml θ (G p)) :
    θ * ((∑ p ∈ F, ∑ l ∈ G p, ml l : ℕ) : ℝ) ≤ 2 * (defect LP cl ml : ℝ) := by
  have h4 := TA.abs_T4 LP cl ml hle F G hG hdisj (rep LP cl)
  have h3 : (rep LP cl).card ≤ defect LP cl ml := TA.abs_T3 LP cl ml hle
  have hrs : (LP.biUnion cl \ rep LP cl).card + (rep LP cl).card = (LP.biUnion cl).card :=
    card_sdiff_add_card_eq_card (rep_subset LP cl)
  have hsum : (∑ p ∈ F, (∑ l ∈ G p, ml l - plen LP cl (G p)) : ℕ) ≤ 2 * defect LP cl ml := by
    have e : ∑ p ∈ F, (∑ l ∈ G p, ml l - ((G p).biUnion cl \ rep LP cl).card) =
        ∑ p ∈ F, (∑ l ∈ G p, ml l - plen LP cl (G p)) := rfl
    rw [e] at h4
    have h3' : (rep LP cl).card ≤ ∑ l ∈ LP, ml l - (LP.biUnion cl).card := h3
    show _ ≤ 2 * (∑ l ∈ LP, ml l - (LP.biUnion cl).card)
    omega
  have hcast : ((∑ p ∈ F, (∑ l ∈ G p, ml l - plen LP cl (G p)) : ℕ) : ℝ) =
      ∑ p ∈ F, (((∑ l ∈ G p, ml l : ℕ) : ℝ) - (plen LP cl (G p) : ℝ)) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (plen_le LP (G p) cl ml fun l hl => hle l (hG p hp hl))]
  have hθsum : θ * ((∑ p ∈ F, ∑ l ∈ G p, ml l : ℕ) : ℝ) ≤
      ∑ p ∈ F, (((∑ l ∈ G p, ml l : ℕ) : ℝ) - (plen LP cl (G p) : ℝ)) := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun p hp => hd p hp
  have h2 : ((∑ p ∈ F, (∑ l ∈ G p, ml l - plen LP cl (G p)) : ℕ) : ℝ) ≤
      2 * (defect LP cl ml : ℝ) := by exact_mod_cast hsum
  rw [hcast] at h2
  linarith

end Abstract

/-! ## On actual trees -/

/-- **A one-cell node** of an actual tree (red origins, interior roots: `cell_budget.md` §3.3). -/
def OneCell (t : AT) (ρ : ℕ → ℕ) (p : List ℕ) : Prop :=
  ((QUY1Tree.below t p).biUnion (QUY1Tree.leafCells t ρ)).card ≤ 1

/-- **The weak-stop classes at `θ ≤ 2/3`**: one root cell (red origins, interior roots), fully covered,
or `θ`-dense. -/
def StopClass23 (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) (p : List ℕ) : Prop :=
  OneCell t ρ p ∨
    QUY1Frontier.Covered (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ) (QUY1Tree.below t p) ∨
    QUY1Frontier.Dense (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
      (fun l => s * QUY1Tree.leafMass t l) θ
      (QUY1Tree.below t p)

/-- **A weak-stop family at `θ ≤ 2/3`**: valid, pairwise incomparable positions in `StopClass23`. -/
structure Stops23 (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) (F : Finset (List ℕ)) : Prop where
  valid : ∀ p ∈ F, ∃ y, QUY1Tree.sub t p = some y
  anti : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ p <+: q
  cls : ∀ p ∈ F, StopClass23 t ρ s θ p

/-- **CP2-B (3.1) at `θ ≤ 2/3` on an actual tree** (`cell_budget.md` §3.4): `W ≤ (2/θ)·Δ`. -/
theorem frontier_AT_23 (t : AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 3 ≤ s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l)
    {θ : ℝ} (hθ : 0 < θ) (hθ23 : θ ≤ 2 / 3) {F : Finset (List ℕ)} (hF : Stops23 t ρ s θ F) :
    (QUY1Tree.wMass t F : ℝ) ≤ 2 / θ * QUY1Tree.defT t ρ s := by
  have hs0 : 0 < s := by omega
  rw [QUY1Tree.wMass_eq t hF.valid, QUY1Tree.defT_eq]
  have hdisj : (↑F : Set (List ℕ)).PairwiseDisjoint (QUY1Tree.below t) := by
    intro p hp q hq hpq
    exact QUY1Tree.below_disjoint t (hF.anti p hp q hq hpq) (hF.anti q hq p hp (Ne.symm hpq))
  have hd := dense_sum (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
    (fun l => s * QUY1Tree.leafMass t l) hlen F (QUY1Tree.below t)
    (fun p _ => QUY1Tree.below_sub t p) hdisj (θ := θ) (by
      intro p hp
      rcases hF.cls p hp with h | h | h
      · exact dense_of_one_cell hs (fun l hl => hlen l (QUY1Tree.below_sub t p hl)) h hθ23
      · exact dense_of_covered (by linarith) (QUY1Tree.below_sub t p) h
      · exact h)
  rw [defect_mul _ _ _ hs0 hlen] at hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have e : ((∑ p ∈ F, ∑ l ∈ QUY1Tree.below t p, s * QUY1Tree.leafMass t l : ℕ) : ℝ) =
      s * ((∑ p ∈ F, ∑ l ∈ QUY1Tree.below t p, QUY1Tree.leafMass t l : ℕ) : ℝ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  rw [e] at hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  exact le_of_mul_le_mul_left (a := (s : ℝ)) (by linarith) hs'

end QUY1Sharp
