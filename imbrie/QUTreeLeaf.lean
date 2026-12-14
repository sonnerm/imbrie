import imbrie.QUY1Tree
import imbrie.QUBxTree
import imbrie.QPT2Cover
import imbrie.QUBxTreeRun

/-! # QUTreeLeaf · every leaf of an ordinary record's tree has at most `s · mass` root cells

Round QA against upstream (2026-12-07), task TREE. Log: `imbrie/QU_TREE_log.md` §2.

**Target.** The first half of `QUY1Iface.TreeHyp` (CP2-B §1.1 (1.1)): every leaf of the principal's
tree (`QUBxTree.runTrees`) has at most `s · mass` root cells, root cells read in the partition of the
current state (`QUY1Tree.rootCell`).

**Proved** (`lGood_run`, `lGood_runTrees`): along the rule's (ZN) run, for every ordinary record and
every positive atom, every leaf `(m, iv)` of its tree has `|cells meeting iv| ≤ s m` in the current
partition; for every pending record `q` with origin interval `I_o`, every leaf has this bound or the
**reduced bound** `|cells meeting iv ∖ I_o| + 1 ≤ s m`. The leaves:
* start leaves of ordinary records and positive atoms: (J3) at the start (`|Σ| ≤ s p`);
* start leaves of pending records: (P3) at the start in the singleton partition
  (`|ext ∖ I_o| + s n_o ≤ s p`, `n_o ≥ 1`): the reduced bound;
* crowd leaves (the paid principal `P_g` of a crowded `g`): `|Σ_g| ≤ s ⌈|Σ_g|/s⌉ ≤ s P_g`;
* residual leaves `R_g` (iv `= I(B_g) = I_{o_g}`): the reduced bound `0 + 1 ≤ s n` (`n ≥ a_k ≥ 1`);
  they occur only in the trees of pending records of the origin `o_g` (`R_g`, `R`-words, (ZN)
  words, and the `q`-words, which inherit their seed's origin);
* tables (mass `0`) occur only in the trees of table atoms, which are never positive.
The bound passes through a gated step because the partition only coarsens (S1: the count of cells
meeting a fixed set of sites does not grow, `card_image_rootCell_le`), and a released record's origin
is retired, so its interval lies in one new cell (S5′, S6′): the reduced bound becomes the bound
(`lb_release`). This is CP2-B §1.1's "aggregate origins: one cell after retirement".

Hypotheses of the run version: `P.Valid`, (J3) and (P3) at the start, and singleton cells at the
start; every step of `runStW` is gated (`RP.safeZ_isGated`). On the canonical run: `FC.LegalRunHyp` and
the unit box (through `QPFacts.run_inv` at step `0`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX PX.PW PX.RS PX.RP QUBxTree

namespace QUTreeLeaf

/-! ## Leaves of a tree -/

/-- **All leaves of a tree satisfy `p`** (mass, creation interval). -/
def AllL (p : ℕ → Finset ℕ → Prop) : AT → Prop
  | .leaf _ m _ iv => p m iv
  | .word _ _ _ _ s g => AllL p s ∧ AllL p g
  | .gnil => True
  | .gcons _ _ _ pr cs r => AllL p pr ∧ AllL p cs ∧ AllL p r
  | .cnil => True
  | .ccons y r => AllL p y ∧ AllL p r
  | .split _ y => AllL p y

theorem AllL.mono {p p' : ℕ → Finset ℕ → Prop} (h : ∀ m iv, p m iv → p' m iv) :
    ∀ t : AT, AllL p t → AllL p' t
  | .leaf _ m _ iv, h1 => h m iv h1
  | .word _ _ _ _ s g, ⟨h1, h2⟩ => ⟨AllL.mono h s h1, AllL.mono h g h2⟩
  | .gnil, _ => trivial
  | .gcons _ _ _ pr cs r, ⟨h1, h2, h3⟩ =>
      ⟨AllL.mono h pr h1, AllL.mono h cs h2, AllL.mono h r h3⟩
  | .cnil, _ => trivial
  | .ccons y r, ⟨h1, h2⟩ => ⟨AllL.mono h y h1, AllL.mono h r h2⟩
  | .split _ y, h1 => AllL.mono h y h1

theorem allL_gChain {p : ℕ → Finset ℕ → Prop} : ∀ l : List Gen,
    (∀ g ∈ l, AllL p g.pr ∧ AllL p g.cs) → AllL p (gChain l)
  | [], _ => trivial
  | g :: gs, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      allL_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem allL_cChain {p : ℕ → Finset ℕ → Prop} : ∀ l : List AT, (∀ y ∈ l, AllL p y) →
    AllL p (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), allL_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **`AllL` read at the leaf positions of `QUY1Tree`** (mass `leafMass`, interval `leafIv`). -/
theorem allL_lpos {p : ℕ → Finset ℕ → Prop} : ∀ t : AT, AllL p t →
    ∀ l ∈ QUY1Tree.lpos t, p (QUY1Tree.leafMass t l) (QUY1Tree.leafIv t l)
  | .leaf k m c iv, h, l, hl => by
    rw [QUY1Tree.lpos, Finset.mem_singleton] at hl
    subst hl
    exact h
  | .word c sk iv x s g, ⟨h1, h2⟩, l, hl => by
    rw [QUY1Tree.lpos, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · rw [QUY1Tree.leafMass_cons (t := .word c sk iv x s g) (c := s) (i := 0) rfl,
        QUY1Tree.leafIv_cons (t := .word c sk iv x s g) (c := s) (i := 0) rfl]
      exact allL_lpos s h1 l' hl'
    · rw [QUY1Tree.leafMass_cons (t := .word c sk iv x s g) (c := g) (i := 1) rfl,
        QUY1Tree.leafIv_cons (t := .word c sk iv x s g) (c := g) (i := 1) rfl]
      exact allL_lpos g h2 l' hl'
  | .gnil, _, l, hl => by simp [QUY1Tree.lpos] at hl
  | .gcons d iv x pr cs r, ⟨h1, h2, h3⟩, l, hl => by
    rw [QUY1Tree.lpos, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image,
      Finset.mem_image] at hl
    rcases hl with (⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩) | ⟨l', hl', rfl⟩
    · rw [QUY1Tree.leafMass_cons (t := .gcons d iv x pr cs r) (c := pr) (i := 0) rfl,
        QUY1Tree.leafIv_cons (t := .gcons d iv x pr cs r) (c := pr) (i := 0) rfl]
      exact allL_lpos pr h1 l' hl'
    · rw [QUY1Tree.leafMass_cons (t := .gcons d iv x pr cs r) (c := cs) (i := 1) rfl,
        QUY1Tree.leafIv_cons (t := .gcons d iv x pr cs r) (c := cs) (i := 1) rfl]
      exact allL_lpos cs h2 l' hl'
    · rw [QUY1Tree.leafMass_cons (t := .gcons d iv x pr cs r) (c := r) (i := 2) rfl,
        QUY1Tree.leafIv_cons (t := .gcons d iv x pr cs r) (c := r) (i := 2) rfl]
      exact allL_lpos r h3 l' hl'
  | .cnil, _, l, hl => by simp [QUY1Tree.lpos] at hl
  | .ccons y r, ⟨h1, h2⟩, l, hl => by
    rw [QUY1Tree.lpos, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · rw [QUY1Tree.leafMass_cons (t := .ccons y r) (c := y) (i := 0) rfl,
        QUY1Tree.leafIv_cons (t := .ccons y r) (c := y) (i := 0) rfl]
      exact allL_lpos y h1 l' hl'
    · rw [QUY1Tree.leafMass_cons (t := .ccons y r) (c := r) (i := 1) rfl,
        QUY1Tree.leafIv_cons (t := .ccons y r) (c := r) (i := 1) rfl]
      exact allL_lpos r h2 l' hl'
  | .split b y, h, l, hl => by
    rw [QUY1Tree.lpos, Finset.mem_image] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    rw [QUY1Tree.leafMass_cons (t := .split b y) (c := y) (i := 0) rfl,
      QUY1Tree.leafIv_cons (t := .split b y) (c := y) (i := 0) rfl]
    exact allL_lpos y h l' hl'

/-! ## Root cells under coarsening -/

variable {L : ℕ}

theorem rootCell_val (X : State L) (y : Fin L) :
    QUY1Tree.rootCell X (y : ℕ) = (X.part.cellOf y : ℕ) := by
  unfold QUY1Tree.rootCell
  split_ifs with h
  · rfl
  · exact absurd y.isLt h

/-- The cell of site `0` is cell `0`. -/
theorem cellOf_zero (Q : Partition L) (h0 : 0 < L) :
    ∃ hQ : 0 < Q.n, Q.cellOf ⟨0, h0⟩ = ⟨0, hQ⟩ := by
  have hQ : 0 < Q.n := by
    by_contra hn
    have hn0 : Q.n = 0 := by omega
    have h1 := Q.last
    have e : (Fin.last Q.n : Fin (Q.n + 1)) = 0 := by ext; simp [hn0]
    rw [e, Q.zero] at h1
    omega
  refine ⟨hQ, Q.cellOf_eq ?_⟩
  rw [Q.mem_cell]
  have e1 : (Fin.castSucc (⟨0, hQ⟩ : Fin Q.n) : Fin (Q.n + 1)) = 0 := by ext; simp
  have e2 : Q.cut 0 < Q.cut (Fin.succ (⟨0, hQ⟩ : Fin Q.n)) := Q.mono (Fin.succ_pos _)
  rw [e1, Q.zero]
  rw [Q.zero] at e2
  exact ⟨le_rfl, e2⟩

/-- **Root cells of a coarser partition factor through those of a finer one.** -/
theorem rootCell_factor {X X' : State L} (hR : X.part.Refines X'.part) :
    ∃ φ : ℕ → ℕ, ∀ x, QUY1Tree.rootCell X' x = φ (QUY1Tree.rootCell X x) := by
  refine ⟨fun c => if h : c < X.part.n then
    QUY1Tree.rootCell X' (X.part.cut (Fin.castSucc ⟨c, h⟩)) else 0, ?_⟩
  intro x
  by_cases hx : x < L
  · set y : Fin L := ⟨x, hx⟩ with hy
    have e : QUY1Tree.rootCell X x = (X.part.cellOf y : ℕ) := rootCell_val X y
    rw [e]
    simp only [(X.part.cellOf y).isLt, ↓reduceDIte]
    set c := X.part.cellOf y with hc
    have hz : X.part.cut c.castSucc < L := by
      have h1 : X.part.cut c.castSucc < X.part.cut c.succ := X.part.mono Fin.castSucc_lt_succ
      have h2 : X.part.cut c.succ ≤ X.part.cut (Fin.last X.part.n) :=
        X.part.mono.monotone (Fin.le_last _)
      rw [X.part.last] at h2
      omega
    obtain ⟨c', hc'⟩ := hR c
    have hyc : y ∈ X.part.cell c := X.part.mem_cellOf y
    have hzc : (⟨X.part.cut c.castSucc, hz⟩ : Fin L) ∈ X.part.cell c := by
      rw [X.part.mem_cell]
      exact ⟨le_rfl, X.part.mono Fin.castSucc_lt_succ⟩
    have e1 : X'.part.cellOf y = c' := X'.part.cellOf_eq (hc' hyc)
    have e2 : X'.part.cellOf ⟨X.part.cut c.castSucc, hz⟩ = c' := X'.part.cellOf_eq (hc' hzc)
    have e3 : QUY1Tree.rootCell X' x = (X'.part.cellOf y : ℕ) := rootCell_val X' y
    have e4 : QUY1Tree.rootCell X' (X.part.cut (Fin.castSucc ⟨c.val, c.isLt⟩)) =
        (X'.part.cellOf ⟨X.part.cut c.castSucc, hz⟩ : ℕ) :=
      rootCell_val X' ⟨X.part.cut c.castSucc, hz⟩
    rw [e3, e4, e1, e2]
  · have e : QUY1Tree.rootCell X x = 0 := by unfold QUY1Tree.rootCell; simp only [hx, ↓reduceDIte]
    have e' : QUY1Tree.rootCell X' x = 0 := by
      unfold QUY1Tree.rootCell; simp only [hx, ↓reduceDIte]
    rw [e, e']
    by_cases hn : 0 < X.part.n
    · simp only [hn, ↓reduceDIte]
      have e1 : (Fin.castSucc (⟨0, hn⟩ : Fin X.part.n) : Fin (X.part.n + 1)) = 0 := by ext; simp
      rw [e1, X.part.zero]
      by_cases h0 : 0 < L
      · obtain ⟨hQ, hq⟩ := cellOf_zero X'.part h0
        have := rootCell_val X' ⟨0, h0⟩
        rw [hq] at this
        exact this.symm
      · unfold QUY1Tree.rootCell; simp only [h0, ↓reduceDIte]
    · simp [hn]

/-- **The number of cells meeting a set of sites does not grow under coarsening.** -/
theorem card_image_rootCell_le {X X' : State L} (hR : X.part.Refines X'.part) (S : Finset ℕ) :
    (S.image (QUY1Tree.rootCell X')).card ≤ (S.image (QUY1Tree.rootCell X)).card := by
  obtain ⟨φ, hφ⟩ := rootCell_factor hR
  have : S.image (QUY1Tree.rootCell X') = (S.image (QUY1Tree.rootCell X)).image φ := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x _ => hφ x)
  rw [this]
  exact Finset.card_image_le

/-- If `I` lies in one cell `c'`, the cells meeting `iv` are `c'` and those meeting `iv ∖ I`. -/
theorem image_rootCell_sub_insert {X : State L} {I : Finset (Fin L)} {c' : Fin X.part.n}
    (hI : I ⊆ X.part.cell c') (iv : Finset ℕ) :
    iv.image (QUY1Tree.rootCell X) ⊆
      insert (c' : ℕ) ((iv \ I.image Fin.val).image (QUY1Tree.rootCell X)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  by_cases hxI : x ∈ I.image Fin.val
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxI
    rw [rootCell_val, X.part.cellOf_eq (hI hy)]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hx, hxI⟩))

/-! ## The bounds -/

/-- **The leaf bound** at a state: `|cells meeting iv| ≤ s m`. -/
def LB (X : State L) (s m : ℕ) (iv : Finset ℕ) : Prop :=
  (iv.image (QUY1Tree.rootCell X)).card ≤ s * m

/-- **The pending leaf bound** relative to the origin interval `I`: the bound, or the reduced bound
`|cells meeting iv ∖ I| + 1 ≤ s m` (which becomes the bound once `I` lies in one cell). -/
def LBp (X : State L) (s : ℕ) (I : Finset (Fin L)) (m : ℕ) (iv : Finset ℕ) : Prop :=
  LB X s m iv ∨ ((iv \ I.image Fin.val).image (QUY1Tree.rootCell X)).card + 1 ≤ s * m

theorem lb_coarsen {X X' : State L} (hR : X.part.Refines X'.part) {s m : ℕ} {iv : Finset ℕ}
    (h : LB X s m iv) : LB X' s m iv :=
  (card_image_rootCell_le hR iv).trans h

theorem lbp_coarsen {X X' : State L} (hR : X.part.Refines X'.part) {s : ℕ} {I : Finset (Fin L)}
    {m : ℕ} {iv : Finset ℕ} (h : LBp X s I m iv) : LBp X' s I m iv := by
  rcases h with h | h
  · exact Or.inl (lb_coarsen hR h)
  · exact Or.inr ((Nat.add_le_add_right (card_image_rootCell_le hR _) 1).trans h)

/-- **Release**: once the origin interval lies in one cell, the pending bound is the bound. -/
theorem lb_release {X X' : State L} (hR : X.part.Refines X'.part) {s : ℕ} {I : Finset (Fin L)}
    {c' : Fin X'.part.n} (hI : I ⊆ X'.part.cell c') {m : ℕ} {iv : Finset ℕ}
    (h : LBp X s I m iv) : LB X' s m iv := by
  rcases h with h | h
  · exact lb_coarsen hR h
  · unfold LB
    calc (iv.image (QUY1Tree.rootCell X')).card
        ≤ (insert (c' : ℕ) ((iv \ I.image Fin.val).image (QUY1Tree.rootCell X'))).card :=
          card_le_card (image_rootCell_sub_insert hI iv)
      _ ≤ ((iv \ I.image Fin.val).image (QUY1Tree.rootCell X')).card + 1 := card_insert_le _ _
      _ ≤ ((iv \ I.image Fin.val).image (QUY1Tree.rootCell X)).card + 1 :=
          Nat.add_le_add_right (card_image_rootCell_le hR _) 1
      _ ≤ s * m := h

/-- A leaf on a booking `B` with `|B| ≤ s m` has the bound. -/
theorem lb_sitesN (X : State L) {s m : ℕ} (B : Finset (Fin X.part.n)) (h : B.card ≤ s * m) :
    LB X s m (sitesN X B) := by
  have hsub : (sitesN X B).image (QUY1Tree.rootCell X) ⊆ B.image Fin.val := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [rootCell_val]
    exact Finset.mem_image_of_mem _ ((Partition.mem_phys X.part).1 hy)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans h)

/-- A leaf on `B` whose origin interval is `I(B)` has the reduced bound as soon as `s m ≥ 1`. -/
theorem lbp_base (X : State L) {s m : ℕ} (B : Finset (Fin X.part.n)) (h : 1 ≤ s * m) :
    LBp X s (X.part.phys B) m (sitesN X B) := by
  right
  have e : sitesN X B \ (X.part.phys B).image Fin.val = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.2 subset_rfl
  rw [e, Finset.image_empty, Finset.card_empty, zero_add]
  exact h

/-- **The start's pending leaves in a partition of single sites**: `(P3)`'s count gives the reduced
bound. -/
theorem lbp_single {X : State L} (hX : ∀ c, (X.part.cell c).card = 1) {s m : ℕ}
    (B : Finset (Fin X.part.n)) (I : Finset (Fin L))
    (h : (B \ X.part.meeting I).card + 1 ≤ s * m) : LBp X s I m (sitesN X B) := by
  right
  refine le_trans (Nat.add_le_add_right ?_ 1) h
  have hsub : (sitesN X B \ I.image Fin.val).image (QUY1Tree.rootCell X) ⊆
      (B \ X.part.meeting I).image Fin.val := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hxB, hxI⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxB
    rw [rootCell_val]
    refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨(Partition.mem_phys X.part).1 hy, ?_⟩)
    intro hm
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hm).2
    rw [Finset.mem_inter] at hw
    have hyc : y ∈ X.part.cell (X.part.cellOf y) := X.part.mem_cellOf y
    have hwy : w = y := Finset.card_le_one.1 (hX _).le w hw.1 y hyc
    exact hxI (Finset.mem_image_of_mem _ (hwy ▸ hw.2))
  exact (card_le_card hsub).trans Finset.card_image_le

/-! ## The invariant -/

/-- **The leaf invariant of the trees of a state.** -/
structure LGood (s : ℕ) {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, AllL (LB Y.st s) (T.ord i)
  pend : ∀ q, AllL (LBp Y.st s (Y.ori q).I) (T.pend q)
  atom : ∀ j, (Y.st.atom j).IsPos → AllL (LB Y.st s) (T.atom j)

theorem one_le_s_mul {P : Params} (hP : P.Valid) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ P.s * m := by
  have h1 : 1 ≤ P.s := by have := hP.three_le_s; omega
  simpa using Nat.mul_le_mul h1 hm

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

theorem gen_lb (hP : P.Valid) (h : LGood P.s T) (a : Weak.AccIx P Y.st) :
    AllL (LB Y.st P.s) (genOf P T a).pr ∧ AllL (LB Y.st P.s) (genOf P T a).cs := by
  refine ⟨?_, ?_⟩
  · simp only [genOf, prinT]
    split_ifs with hc
    · show LB Y.st P.s (Weak.reset P Y.st a.1.1) (sitesN Y.st (Y.st.ord.entry a.1.1).book)
      apply lb_sitesN
      rw [Weak.reset_of_crowded P Y.st hc]
      exact (Weak.le_ceilDiv (by have := hP.three_le_s; omega)).trans
        (Nat.mul_le_mul_left _ (le_max_left _ _))
    · exact h.ord a.1.1
  · simp only [genOf]
    refine allL_cChain _ fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact h.atom j (QUBxTreeRun.accIx_conn_pos P a hj)

theorem gens_lb (hP : P.Valid) (h : LGood P.s T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    AllL (LB Y.st P.s) (gensOf P T w) := by
  apply allL_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact gen_lb P T hP h a

theorem gens_lbp (hP : P.Valid) (h : LGood P.s T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st)
    (I : Finset (Fin L)) : AllL (LBp Y.st P.s I) (gensOf P T w) :=
  AllL.mono (fun _ _ hh => Or.inl hh) _ (gens_lb P T hP h w)

theorem seed_lb (h : LGood P.s T) (s : Weak.Seed P Y.st) (hk : OrdKind s.1.2 = true) :
    AllL (LB Y.st P.s) (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact absurd hk (by simp [OrdKind])
  · exact absurd hk (by simp [OrdKind])

theorem seed_lbp (hP : P.Valid) (h : LGood P.s T) (s : Weak.Seed P Y.st)
    (hk : ¬ OrdKind s.1.2 = true) :
    AllL (LBp Y.st P.s (Y.st.part.phys (Weak.base Y.st s.1.1))) (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact absurd rfl hk
  · exact absurd rfl hk
  · exact absurd rfl hk
  · have hsel : i ∈ Weak.sel P Y.st := (Finset.mem_filter.1 hv.1).1
    exact lbp_base Y.st _ (one_le_s_mul hP (QUBxTreeRun.one_le_of_sel P hP hsel))
  · exact AllL.mono (fun _ _ hh => Or.inl hh) _ (h.ord i)

theorem word_lb (hP : P.Valid) (h : LGood P.s T) (w : OWord P Y.st) :
    AllL (LB Y.st P.s) (wordT P T w.1) :=
  ⟨seed_lb P T h _ w.2, gens_lb P T hP h _⟩

theorem word_lbp (hP : P.Valid) (h : LGood P.s T) (w : RWord P Y.st) :
    AllL (LBp Y.st P.s (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1))) (wordT P T w.1) :=
  ⟨seed_lbp P T hP h _ w.2, gens_lbp P T hP h _ _⟩

theorem lGood_pass (hP : P.Valid) (h : LGood P.s T) : LGood P.s (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact word_lb P T hP h w
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact lbp_base Y.st _ (one_le_s_mul hP (QUBxTreeRun.one_le_of_sel P hP i.2))
    · exact word_lbp P T hP h w
    · exact ⟨h.pend w.seed, gens_lbp P T hP h _ _⟩
    · exact ⟨lbp_base Y.st _ (one_le_s_mul hP (QUBxTreeRun.one_le_of_sel P hP z.seed_sel)),
        gens_lbp P T hP h _ _⟩
  atom := by
    rintro (j | i) hj
    · exact h.atom j hj
    · exact h.ord i.1

end Pass

/-! ## The gated step, the start, the run -/

theorem lGood_step {P : Params} {Z : GState L} (g : GData Z) (hg : IsGated P g) {s : ℕ}
    {T : Trees Z} (h : LGood s T) : LGood s (stepTrees g T) where
  ord := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (i | q)
    · exact AllL.mono (fun _ _ hh => lb_coarsen hR hh) _ (h.ord i)
    · obtain ⟨c', hc'⟩ := hg.retCell _ (hg.rel q.1 q.2.2).1
      exact AllL.mono (fun _ _ hh => lb_release hR hc' hh) _ (h.pend q.1)
  pend q := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    show AllL (LBp g.out.st s (g.geo'.origin (g.omap (Z.orig q.1))).I) (T.pend q.1)
    rw [hg.origin']
    exact AllL.mono (fun _ _ hh => lbp_coarsen hR hh) _ (h.pend q.1)
  atom := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (j | τ) hj
    · exact AllL.mono (fun _ _ hh => lb_coarsen hR hh) _ (h.atom j.1 hj)
    · obtain ⟨p, x, α, I0, hk⟩ := hj
      exact absurd hk (by simp [GData.out, GData.outSt, StrongData.out])

theorem lGood_start (P : Params) (Y0 : GState L) (h3 : J3 P Y0.st)
    (hpend : ∀ q, LBp Y0.st P.s (Y0.ori q).I (Y0.st.pend.entry q).grade
      (sitesN Y0.st (Y0.st.pend.entry q).base)) :
    LGood P.s (startTrees Y0) where
  ord i := lb_sitesN _ _ (h3.ord i)
  pend q := hpend q
  atom j hj := by
    obtain ⟨p, x, α, I0, hk⟩ := hj
    show LB Y0.st P.s (Y0.st.atom j).grade (sitesN Y0.st (Y0.st.atom j).book)
    apply lb_sitesN
    have := h3.pos j p x α I0 hk
    simpa [Atom.grade, hk] using this

/-- **The start's pending leaves from (P3)** in a partition of single sites. -/
theorem start_pend (P : Params) (Y0 : GState L) (hX : ∀ c, (Y0.st.part.cell c).card = 1)
    (hP : P.Valid) (h3 : PX.PW.P3 P Y0) (q : Y0.st.pend.idx) :
    LBp Y0.st P.s (Y0.ori q).I (Y0.st.pend.entry q).grade
      (sitesN Y0.st (Y0.st.pend.entry q).base) := by
  apply lbp_single hX
  have h1 := h3.reach q
  have h2 := h3.npos q
  have h3' : P.s * 1 ≤ P.s * (Y0.ori q).n := Nat.mul_le_mul_left _ h2
  have hs := hP.three_le_s
  omega

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The leaf invariant along the rule's (ZN) run from a start with (J3), (P3) and single-site
cells.** -/
theorem lGood_run (hP : P.Valid) (h3 : J3 P Y0.st) (hp3 : PX.PW.P3 P Y0)
    (hX : ∀ c, (Y0.st.part.cell c).card = 1) :
    ∀ j, LGood P.s (runTreesW P par D gate Y0 R0 j)
  | 0 => lGood_start P Y0 h3 (start_pend P Y0 hX hP hp3)
  | j + 1 => lGood_step _ (safeZ_isGated P par D gate hP.a_mono _ _)
      (lGood_pass P _ hP (lGood_run hP h3 hp3 hX j))

end Run

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The cells of the start `startY` are single sites. -/
theorem startY_cells (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (c : Fin (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.part.n) :
    ((I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.part.cell c).card = 1 := by
  have key : ∀ c' : Fin (Partition.single L).n, ((Partition.single L).cell c').card = 1 :=
    fun c' => by rw [Partition.single_cell]; exact Finset.card_singleton _
  exact key c

/-- **The leaf invariant along upstream's canonical run** (`FC.LegalRunHyp`, unit box). -/
theorem lGood_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    LGood (F.Pr γ ω).s (runTrees F γ ω L j) := by
  have hG := (QPFacts.run_inv h hω L 0).1
  exact lGood_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (SH.withRq_valid F.bp h.valid)
    hG.wf.j3 hG.pend.p3 (startY_cells F γ ω L) j

/-- **The first half of `TreeHyp`, closed**: at every state of the canonical run, every leaf of the
tree of every ordinary record has at most `s · mass` root cells. -/
theorem leaf_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx) :
    ∀ l ∈ QUY1Tree.lpos ((runTrees F γ ω L j).ord i),
      (QUY1Tree.leafCells ((runTrees F γ ω L j).ord i)
        (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) l).card ≤
        (F.P γ).s * QUY1Tree.leafMass ((runTrees F γ ω L j).ord i) l :=
  fun l hl => allL_lpos _ ((lGood_runTrees h hω L j).ord i) l hl

end Canon

end QUTreeLeaf
