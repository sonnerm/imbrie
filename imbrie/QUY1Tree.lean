import imbrie.QUY1Frontier
import imbrie.QUBxTree

/-! # QUY1Tree · CP2-B (3.1) on the actual expansion trees of the run (`QUBxTree.AT`)

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

**Positions.** A node of an actual tree `t : QUBxTree.AT` is a path `p : List ℕ` of child indices
(`child`: a word has the children seed `0`, colleagues `1`; a colleague has principal `0`, connectors
`1`, the rest of the chain `2`; a connector chain head `0`, rest `1`; a split its child `0`),
`sub t p` the subtree there. `lpos t` are the positions of the leaves, `below t p` those under `p`.
Proved: `mem_lpos` (a leaf position is a path to a `leaf`), `below_eq` (the leaves under a node
are the leaves of its subtree, shifted), `mass_eq_sum` (the mass of a tree is the sum of its leaf
masses, CP2-B §1.1 "leaf masses add to `n`"), `msub_eq_sum` (the same at every node),
`below_disjoint` (an antichain of positions has disjoint leaf sets).

**Root cells and defect:** `leafCells`, `rootCells`, `defT` (`Δ = mass t − |root cells of the
leaves| / s`, matching `QUY1Frontier.defectN` via `defT_eq`), `wMass` (`wMass_eq`), and `rootCell`
(the site-to-cell map of a state's partition). -/

set_option autoImplicit false

noncomputable section
open Finset
open PX QUBxTree

namespace QUY1Tree

/-! ## Positions in an actual tree -/

/-- The children of a node, by index. -/
def child : AT → ℕ → Option AT
  | .word _ _ _ _ s _, 0 => some s
  | .word _ _ _ _ _ g, 1 => some g
  | .gcons _ _ _ p _ _, 0 => some p
  | .gcons _ _ _ _ c _, 1 => some c
  | .gcons _ _ _ _ _ r, 2 => some r
  | .ccons y _, 0 => some y
  | .ccons _ r, 1 => some r
  | .split _ y, 0 => some y
  | _, _ => none

/-- The subtree at a position. -/
def sub : AT → List ℕ → Option AT
  | t, [] => some t
  | t, i :: p => (child t i).bind fun c => sub c p

/-- The positions of the leaves. -/
def lpos : AT → Finset (List ℕ)
  | .leaf .. => {[]}
  | .word _ _ _ _ s g => (lpos s).image (List.cons 0) ∪ (lpos g).image (List.cons 1)
  | .gnil => ∅
  | .gcons _ _ _ p c r =>
      (lpos p).image (List.cons 0) ∪ (lpos c).image (List.cons 1) ∪ (lpos r).image (List.cons 2)
  | .cnil => ∅
  | .ccons y r => (lpos y).image (List.cons 0) ∪ (lpos r).image (List.cons 1)
  | .split _ y => (lpos y).image (List.cons 0)

/-- A leaf, as a predicate on trees. -/
def IsLeaf : AT → Prop
  | .leaf .. => True
  | _ => False

/-- The mass of the leaf at a position (`0` if there is none). -/
def leafMass (t : AT) (l : List ℕ) : ℕ :=
  match sub t l with
  | some (.leaf _ m _ _) => m
  | _ => 0

/-- The creation interval (sites) of the leaf at a position (`∅` if there is none). -/
def leafIv (t : AT) (l : List ℕ) : Finset ℕ :=
  match sub t l with
  | some (.leaf _ _ _ iv) => iv
  | _ => ∅

/-- The mass of the subtree at a position (`0` if the position is not valid). -/
def msub (t : AT) (p : List ℕ) : ℕ :=
  match sub t p with
  | some s => s.mass
  | none => 0

/-- The leaves under a position. -/
def below (t : AT) (p : List ℕ) : Finset (List ℕ) := (lpos t).filter fun l => p <+: l

theorem sub_nil (t : AT) : sub t [] = some t := rfl

theorem sub_cons (t : AT) (i : ℕ) (p : List ℕ) :
    sub t (i :: p) = (child t i).bind fun c => sub c p := rfl

theorem sub_append (t : AT) (p q : List ℕ) :
    sub t (p ++ q) = (sub t p).bind fun s => sub s q := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    show (child t i).bind (fun c => sub c (p ++ q)) = ((child t i).bind fun c => sub c p).bind _
    cases child t i with
    | none => rfl
    | some c => exact ih c

/-- **Leaf positions are exactly the paths to a leaf.** -/
theorem mem_lpos : ∀ (t : AT) (l : List ℕ),
    l ∈ lpos t ↔ ∃ y, sub t l = some y ∧ IsLeaf y
  | .leaf k m c iv, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l => simp [lpos, sub, child]
  | .word c sk iv x s g, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l =>
      have hs := mem_lpos s l
      have hg := mem_lpos g l
      rcases i with _ | _ | i
      · simp [lpos, sub, child, hs]
      · simp [lpos, sub, child, hg]
      · simp [lpos, sub, child]
  | .gnil, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l => simp [lpos, sub, child]
  | .gcons d iv x p c r, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l =>
      have hp := mem_lpos p l
      have hc := mem_lpos c l
      have hr := mem_lpos r l
      rcases i with _ | _ | _ | i
      · simp [lpos, sub, child, hp]
      · simp [lpos, sub, child, hc]
      · simp [lpos, sub, child, hr]
      · simp [lpos, sub, child]
  | .cnil, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l => simp [lpos, sub, child]
  | .ccons y r, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l =>
      have hy := mem_lpos y l
      have hr := mem_lpos r l
      rcases i with _ | _ | i
      · simp [lpos, sub, child, hy]
      · simp [lpos, sub, child, hr]
      · simp [lpos, sub, child]
  | .split b y, l => by
    cases l with
    | nil => simp [lpos, sub, IsLeaf]
    | cons i l =>
      have hy := mem_lpos y l
      rcases i with _ | i
      · simp [lpos, sub, child, hy]
      · simp [lpos, sub, child]

theorem leafMass_cons {t c : AT} {i : ℕ} (h : child t i = some c) (l : List ℕ) :
    leafMass t (i :: l) = leafMass c l := by
  unfold leafMass
  rw [sub_cons, h]
  rfl

theorem leafIv_cons {t c : AT} {i : ℕ} (h : child t i = some c) (l : List ℕ) :
    leafIv t (i :: l) = leafIv c l := by
  unfold leafIv
  rw [sub_cons, h]
  rfl

theorem sum_image_cons {t c : AT} {i : ℕ} (h : child t i = some c) (S : Finset (List ℕ)) :
    ∑ l ∈ S.image (List.cons i), leafMass t l = ∑ l ∈ S, leafMass c l := by
  rw [sum_image (fun a _ b _ hab => List.cons_injective hab)]
  exact sum_congr rfl fun l _ => leafMass_cons h l

theorem disj_cons {i j : ℕ} (hij : i ≠ j) (S T : Finset (List ℕ)) :
    Disjoint (S.image (List.cons i)) (T.image (List.cons j)) := by
  rw [disjoint_left]
  intro l h1 h2
  obtain ⟨a, -, rfl⟩ := mem_image.1 h1
  obtain ⟨b, -, hb⟩ := mem_image.1 h2
  exact hij (List.cons_eq_cons.1 hb).1.symm

/-- **The mass of a tree is the sum of the masses of its leaves** (CP2-B §1.1). -/
theorem mass_eq_sum : ∀ t : AT, t.mass = ∑ l ∈ lpos t, leafMass t l
  | .leaf k m c iv => by simp [AT.mass, lpos, leafMass, sub]
  | .word c sk iv x s g => by
    have e1 := mass_eq_sum s
    have e2 := mass_eq_sum g
    rw [lpos, sum_union (disj_cons (by norm_num) _ _),
      sum_image_cons (t := .word c sk iv x s g) (c := s) (i := 0) rfl,
      sum_image_cons (t := .word c sk iv x s g) (c := g) (i := 1) rfl, ← e1, ← e2]
    rfl
  | .gnil => by simp [AT.mass, lpos]
  | .gcons d iv x p c r => by
    have e1 := mass_eq_sum p
    have e2 := mass_eq_sum c
    have e3 := mass_eq_sum r
    have hd : Disjoint ((lpos p).image (List.cons 0) ∪ (lpos c).image (List.cons 1))
        ((lpos r).image (List.cons 2)) :=
      disjoint_union_left.2 ⟨disj_cons (by norm_num) _ _, disj_cons (by norm_num) _ _⟩
    rw [lpos, sum_union hd, sum_union (disj_cons (by norm_num) _ _),
      sum_image_cons (t := .gcons d iv x p c r) (c := p) (i := 0) rfl,
      sum_image_cons (t := .gcons d iv x p c r) (c := c) (i := 1) rfl,
      sum_image_cons (t := .gcons d iv x p c r) (c := r) (i := 2) rfl, ← e1, ← e2, ← e3]
    rfl
  | .cnil => by simp [AT.mass, lpos]
  | .ccons y r => by
    have e1 := mass_eq_sum y
    have e2 := mass_eq_sum r
    rw [lpos, sum_union (disj_cons (by norm_num) _ _),
      sum_image_cons (t := .ccons y r) (c := y) (i := 0) rfl,
      sum_image_cons (t := .ccons y r) (c := r) (i := 1) rfl, ← e1, ← e2]
    rfl
  | .split b y => by
    have e1 := mass_eq_sum y
    rw [lpos, sum_image_cons (t := .split b y) (c := y) (i := 0) rfl, ← e1]
    rfl

theorem leafMass_append {t s : AT} {p : List ℕ} (h : sub t p = some s) (l : List ℕ) :
    leafMass t (p ++ l) = leafMass s l := by
  unfold leafMass
  rw [sub_append, h]
  rfl

/-- **The leaves under a node are the leaves of its subtree, shifted.** -/
theorem below_eq {t s : AT} {p : List ℕ} (h : sub t p = some s) :
    below t p = (lpos s).image (fun l => p ++ l) := by
  ext l
  simp only [below, mem_filter, mem_image]
  constructor
  · rintro ⟨hl, r, rfl⟩
    refine ⟨r, ?_, rfl⟩
    obtain ⟨y, hy, hleaf⟩ := (mem_lpos t (p ++ r)).1 hl
    rw [sub_append, h] at hy
    exact (mem_lpos s r).2 ⟨y, hy, hleaf⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, List.prefix_append p r⟩
    obtain ⟨y, hy, hleaf⟩ := (mem_lpos s r).1 hr
    refine (mem_lpos t (p ++ r)).2 ⟨y, ?_, hleaf⟩
    rw [sub_append, h]
    exact hy

/-- **The mass of a node is the sum of the masses of the leaves under it.** -/
theorem msub_eq_sum {t s : AT} {p : List ℕ} (h : sub t p = some s) :
    msub t p = ∑ l ∈ below t p, leafMass t l := by
  rw [below_eq h, sum_image (fun a _ b _ hab => List.append_cancel_left hab)]
  have e : msub t p = s.mass := by unfold msub; rw [h]
  rw [e, mass_eq_sum s]
  exact sum_congr rfl fun l _ => (leafMass_append h l).symm

theorem below_sub (t : AT) (p : List ℕ) : below t p ⊆ lpos t := filter_subset _ _

/-- **Incomparable positions have disjoint leaf sets.** -/
theorem below_disjoint (t : AT) {p q : List ℕ} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    Disjoint (below t p) (below t q) := by
  rw [disjoint_left]
  intro l h1 h2
  have h1' := (mem_filter.1 h1).2
  have h2' := (mem_filter.1 h2).2
  rcases List.prefix_or_prefix_of_prefix h1' h2' with h | h
  · exact hpq h
  · exact hqp h

/-! ## CP2-B (3.1) on an actual tree -/

/-- The root cells of the leaf at a position, through the site-to-cell map `ρ`. -/
def leafCells (t : AT) (ρ : ℕ → ℕ) (l : List ℕ) : Finset ℕ := (leafIv t l).image ρ

/-- The root cells of a whole tree (the union over its leaves: CP2-B's `I_root`). -/
def rootCells (t : AT) (ρ : ℕ → ℕ) : Finset ℕ := (lpos t).biUnion (leafCells t ρ)

/-- **The defect of a tree** `Δ = mass − |I_root|/s` (CP2-B §1.2). -/
def defT (t : AT) (ρ : ℕ → ℕ) (s : ℕ) : ℝ := (t.mass : ℝ) - ((rootCells t ρ).card : ℝ) / s

theorem defT_eq (t : AT) (ρ : ℕ → ℕ) (s : ℕ) :
    defT t ρ s = QUY1Frontier.defectN (lpos t) (leafCells t ρ) (leafMass t) s := by
  unfold defT QUY1Frontier.defectN rootCells
  rw [mass_eq_sum t]

/-- **The weak-stop mass** `W = Σ_{stops} m_v`. -/
def wMass (t : AT) (F : Finset (List ℕ)) : ℕ := ∑ p ∈ F, msub t p

theorem wMass_eq (t : AT) {F : Finset (List ℕ)} (hv : ∀ p ∈ F, ∃ y, sub t p = some y) :
    wMass t F = ∑ p ∈ F, ∑ l ∈ below t p, leafMass t l := by
  unfold wMass
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨y, hy⟩ := hv p hp
  exact msub_eq_sum hy

/-! ## On the run -/

/-- **The root cell of a site** at a state: the cell of the state's partition containing it (`0` for
a site outside `Λ`, which no booking of the run contains). -/
def rootCell {L : ℕ} (X : State L) (x : ℕ) : ℕ :=
  if h : x < L then (X.part.cellOf ⟨x, h⟩ : ℕ) else 0

end QUY1Tree
