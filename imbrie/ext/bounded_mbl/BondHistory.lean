import imbrie.ext.bounded_mbl.Collar
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-! # Counting integer placements of binary collar trees through a fixed bond -/

noncomputable section
namespace BoundedMBL.BondHistory

/-- Internal labels count the uncharged bonds between the two child intervals.
A leaf consists of one charged bond. -/
def span : BinaryTree ℕ → ℕ
  | .nil => 1
  | .node g l r => span l + span r + g

def Fits (κ : ℝ) : BinaryTree ℕ → Prop
  | .nil => True
  | .node g l r => Fits κ l ∧ Fits κ r ∧ (g : ℝ) ≤ κ * min (span l : ℝ) (span r : ℝ)

theorem geometry {κ : ℝ} (t : BinaryTree ℕ) (h : Fits κ t) :
    CollarTree κ (span t : ℝ) t.numLeaves := by
  induction t with
  | nil => simpa [span] using (CollarTree.site : CollarTree κ 1 1)
  | node g l r hl hr =>
    simpa only [span, Nat.cast_add, BinaryTree.numLeaves] using
      (CollarTree.merge (hl h.1) (hr h.2.1) g (Nat.cast_nonneg _) h.2.2)

private theorem gap_le {κ : ℝ} {g : ℕ} {l r : BinaryTree ℕ}
    (h : Fits κ (.node g l r)) (hκ : κ ≤ 1) : g ≤ min (span l) (span r) := by
  exact_mod_cast h.2.2.trans (mul_le_of_le_one_left (by positivity) hκ)

theorem span_le_sq {κ : ℝ} (t : BinaryTree ℕ) (h : Fits κ t) (hκ : κ ≤ 1) :
    span t ≤ t.numLeaves ^ 2 := by
  induction t with
  | nil => simp [span]
  | node g l r hl hr =>
    have hg := gap_le h hκ
    have hleft := hl h.1
    have hright := hr h.2.1
    simp only [span, BinaryTree.numLeaves]
    rcases le_total l.numLeaves r.numLeaves with hle | hle
    · have hga := (hg.trans (min_le_left ..)).trans hleft
      nlinarith [Nat.mul_le_mul_left l.numLeaves hle]
    · have hgb := (hg.trans (min_le_right ..)).trans hright
      nlinarith [Nat.mul_le_mul_left r.numLeaves hle]

/-- The actual bond indices charged by a history starting at `o`. -/
def bonds : BinaryTree ℕ → ℕ → Finset ℕ
  | .nil, o => {o}
  | .node g l r, o => bonds l o ∪ bonds r (o + span l + g)

theorem mem_bonds_bounds (t : BinaryTree ℕ) (o : ℕ) {j : ℕ} (hj : j ∈ bonds t o) :
    o ≤ j ∧ j < o + span t := by
  induction t generalizing o with
  | nil => simp_all [bonds, span]
  | node g l r hl hr =>
    simp only [bonds, Finset.mem_union] at hj
    rcases hj with hj | hj
    · have := hl o hj; simp only [span]; omega
    · have := hr _ hj; simp only [span]; omega

theorem card_bonds (t : BinaryTree ℕ) (o : ℕ) : (bonds t o).card = t.numLeaves := by
  induction t generalizing o with
  | nil => simp [bonds]
  | node g l r hl hr =>
    rw [bonds, Finset.card_union_of_disjoint, hl, hr, BinaryTree.numLeaves]
    refine Finset.disjoint_left.mpr fun j hj hk => ?_
    have := mem_bonds_bounds l o hj
    have := mem_bonds_bounds r _ hk
    omega

private abbrev shape (t : BinaryTree ℕ) := t.map fun _ => ()

private theorem shape_leaves (t : BinaryTree ℕ) : (shape t).numLeaves = t.numLeaves := by
  induction t <;> simp_all [shape, BinaryTree.map]

/-- A finite overcount of the gap labels for a given shape when `κ ≤ 1`. -/
private def layouts : BinaryTree Unit → Finset (BinaryTree ℕ)
  | .nil => {.nil}
  | .node _ l r =>
    ((Finset.range ((min l.numLeaves r.numLeaves)^2 + 1) ×ˢ layouts l) ×ˢ layouts r).image
      fun p => BinaryTree.node p.1.1 p.1.2 p.2

private theorem mem_layouts {κ : ℝ} (t : BinaryTree ℕ) (h : Fits κ t) (hκ : κ ≤ 1) :
    t ∈ layouts (shape t) := by
  induction t with
  | nil => simp [shape, BinaryTree.map, layouts]
  | node g l r hl hr =>
    change BinaryTree.node g l r ∈ (layouts (.node () (shape l) (shape r)))
    rw [layouts]
    refine Finset.mem_image.mpr ⟨((g,l),r), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hl h.1⟩, hr h.2.1⟩, rfl⟩
    rw [shape_leaves, shape_leaves]
    have hg := gap_le h hκ
    rcases le_total l.numLeaves r.numLeaves with hle | hle
    · rw [min_eq_left hle]
      exact Nat.lt_succ_of_le ((hg.trans (min_le_left ..)).trans (span_le_sq l h.1 hκ))
    · rw [min_eq_right hle]
      exact Nat.lt_succ_of_le ((hg.trans (min_le_right ..)).trans (span_le_sq r h.2.1 hκ))

/-- Amortize the number of gap choices with the square of the leaf count.
This also pays for all translations whose interval contains a prescribed bond. -/
private theorem layouts_card (t : BinaryTree Unit) :
    (layouts t).card * t.numLeaves^2 ≤ 8^t.numNodes := by
  induction t with
  | nil => simp [layouts]
  | node v l r hl hr =>
    have hmin : min l.numLeaves r.numLeaves * (l.numLeaves+r.numLeaves) ≤
        2 * l.numLeaves * r.numLeaves := by
      rcases le_total l.numLeaves r.numLeaves with hab | hab
      · rw [min_eq_left hab]; nlinarith [Nat.mul_le_mul_left l.numLeaves hab]
      · rw [min_eq_right hab]; nlinarith [Nat.mul_le_mul_left r.numLeaves hab]
    have hpos : 0 < min l.numLeaves r.numLeaves := lt_min l.numLeaves_pos r.numLeaves_pos
    have hfactor : ((min l.numLeaves r.numLeaves)^2+1) * (l.numLeaves+r.numLeaves)^2 ≤
        8*l.numLeaves^2*r.numLeaves^2 := by
      calc
        _ ≤ (2*(min l.numLeaves r.numLeaves)^2) * (l.numLeaves+r.numLeaves)^2 := by
          gcongr; nlinarith
        _ = 2*(min l.numLeaves r.numLeaves * (l.numLeaves+r.numLeaves))^2 := by ring
        _ ≤ 2*(2*l.numLeaves*r.numLeaves)^2 := by gcongr
        _ = _ := by ring
    have hc : (layouts (.node v l r)).card ≤
        ((min l.numLeaves r.numLeaves)^2+1) * (layouts l).card * (layouts r).card := by
      rw [layouts]
      exact Finset.card_image_le.trans_eq (by simp [Finset.card_product])
    simp only [BinaryTree.numLeaves, BinaryTree.numNodes, pow_succ, pow_add]
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ hc
      _ = (layouts l).card * (layouts r).card *
          (((min l.numLeaves r.numLeaves)^2+1) * (l.numLeaves+r.numLeaves)^2) := by ring
      _ ≤ (layouts l).card * (layouts r).card * (8*l.numLeaves^2*r.numLeaves^2) :=
        Nat.mul_le_mul_left _ hfactor
      _ = ((layouts l).card*l.numLeaves^2) * ((layouts r).card*r.numLeaves^2) * 8 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hr)

/-- Pairs of a candidate history and its left endpoint through bond `i`, for
all shapes with `n` mergers. Offsets near the left boundary are truncated at zero. -/
def candidates (i n : ℕ) : Finset (BinaryTree ℕ × ℕ) :=
  (BinaryTree.treesOfNumNodesEq n).biUnion fun t =>
    layouts t ×ˢ (Finset.range (t.numLeaves^2)).image (fun d => i-d)

theorem mem_candidates_of_offset {κ : ℝ} {t : BinaryTree ℕ} (h : Fits κ t) (hκ : κ ≤ 1)
    {i o : ℕ} (ho : o ≤ i) (hi : i < o + t.numLeaves^2) : (t,o) ∈ candidates i t.numNodes := by
  have hn : (shape t).numNodes = t.numNodes := by
    have := shape_leaves t
    simpa only [BinaryTree.numLeaves_eq_numNodes_succ, Nat.add_right_cancel_iff] using this
  refine Finset.mem_biUnion.mpr ⟨shape t, BinaryTree.mem_treesOfNumNodesEq.mpr hn,
    Finset.mem_product.mpr ⟨mem_layouts t h hκ, Finset.mem_image.mpr ⟨i-o, ?_, by omega⟩⟩⟩
  rw [Finset.mem_range, shape_leaves]
  omega

theorem mem_candidates {κ : ℝ} {t : BinaryTree ℕ} (h : Fits κ t) (hκ : κ ≤ 1)
    {i o : ℕ} (ho : o ≤ i) (hi : i < o + span t) : (t,o) ∈ candidates i t.numNodes :=
  mem_candidates_of_offset h hκ ho (by have := span_le_sq t h hκ; omega)

theorem candidates_card (i n : ℕ) : (candidates i n).card ≤ 32^n := by
  calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ BinaryTree.treesOfNumNodesEq n, 8^n := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.card_product, ← BinaryTree.mem_treesOfNumNodesEq.mp ht]
      exact (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq (Finset.card_range _))).trans
        (layouts_card t)
    _ = (BinaryTree.treesOfNumNodesEq n).card * 8^n := by simp
    _ ≤ 4^n * 8^n := by
      rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div]
      exact Nat.mul_le_mul_right _ ((Nat.div_le_self ..).trans (Nat.centralBinom_le_four_pow n))
    _ = _ := by rw [← mul_pow]; norm_num

end BoundedMBL.BondHistory
