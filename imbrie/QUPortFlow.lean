import imbrie.QUPortWord
import imbrie.QUBxCount
import imbrie.QPRun
import imbrie.QUBxTree
import imbrie.QUBxTreeRun
import imbrie.QUPortLen
import imbrie.QPT2Code
import imbrie.QPT2CatCode
import imbrie.QUBxSize
import imbrie.QUBxOrder

/-! # QUPortFlow · sorted colleagues with sibling-relative positions: the bit count of the flows

Round QA against upstream (2026-12-07), package **QUPort** (log `imbrie/QU_PORT_log.md`): the encoding
that `QUBxGoal3.not_spec_of_ordered` forces (CP2-T §6: the colleagues of a word in canonical sorted
slots; BX 17 (r2)), in upstream's flow model (`QPT2Code.Flow`, `compile`, `fbits`, `wlen`).

**1. The bit cost of a number** (`nbits_le_add_div`): `nbits x ≤ b + x / 2^b` for every `b`.

**2. Sorted gaps** (`sum_nbits_gaps_le`): positions `x₁ ≤ … ≤ x_M` in `[a, a + ℓ]`, written as the
gaps from `a` and from the previous position, cost `Σ nbits(gap) ≤ M b + ℓ / 2^b` bits, for every
`b`. (Order-faithful positions cost `≳ M log M`: `QUBxOrder.kids_cost_ge`.)

**3. The chain flow** (`chain`): kids at sibling-relative displacements as a chain of word nodes
`node d₁ word [k₁, node d₂ word [k₂, …] []] []`; its program has exactly `4(M + 1) + Σ ops(k)`
operations, `Σ nbits|d_i| + Σ bits(k)` numeric bits and `Σ wlen(k)` window bits (`chain_length`,
`chain_fbits`, `chain_wlen`). The machine's `ret` restores the cursor and the left label of the node
it closes and keeps the running right label, so a kid visited inside the chain sees the cursor and
the running label it would see as a flat kid at its absolute displacement, in the same visiting
order (argued in the log; not formalized).

**4. The colleagues of every word of the actual tree** (`gapCost`, `gapCost_runTrees`): sort the
anchors of the colleagues of each word and encode them by gaps from the left end of the word's
creation booking. On upstream's canonical run (`FC.LegalRunHyp`, unit box) the total over all words
of the actual tree of a record of grade `n` is
  `Σ_w Σ nbits(gaps) ≤ Λ_{j+1} n`,  `Λ_b = Σ_{c < b} λ(c)`,  `λ(c) = (b_c + 1)/a′_c`,
`b_c = nbits(⌈B₀⌉ a′_c)` (so `2^{b_c} > B₀ a′_c`), `B₀ = QUPortLen.B0 par β′`. Inputs: the colleague
floor (a word of mass `p` at clock `c` has `≤ p/a′_c` colleagues; `QUBxTreeRun.good_runTrees`), the
anchors inside the word's booking (`QUBxGeo.geo_runTrees`), the word booking `≤ B₀ p` and an interval
(`QUPortWord.word_runTrees`, Lemma N), the weighted antichain (`QUBxCount.wsum_le`). This is the
`wsum λ` term of `QUBxCount.BXShape.bits` for the colleague positions (CP2-T (6.2)). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QUBxTree QUBxTreeRun QUPortLen QUPortWord
  QPT2Code
open QPT2Cat (nbits)

namespace QUPortFlow

/-! ## 1. The bit cost of a number -/

theorem nbits_le_half (x : ℕ) : nbits x ≤ nbits (x / 2) + 1 := by
  cases x with
  | zero => simp [nbits]
  | succ m => rw [nbits]

theorem nbits_le_div (x b : ℕ) : nbits x ≤ nbits (x / 2 ^ b) + b := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    have h1 := ih x
    have h2 := nbits_le_half (x / 2 ^ b)
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at h2
    omega

/-- **`nbits x ≤ b + x / 2^b`** for every `b`. -/
theorem nbits_le_add_div (x b : ℕ) : nbits x ≤ b + x / 2 ^ b := by
  have := nbits_le_div x b
  have := nbits_le_self (x / 2 ^ b)
  omega

theorem nbits_le_add_div_real (x b : ℕ) : (nbits x : ℝ) ≤ b + (x : ℝ) / 2 ^ b := by
  have h1 : (nbits x : ℝ) ≤ ((b + x / 2 ^ b : ℕ) : ℝ) := by exact_mod_cast nbits_le_add_div x b
  have h2 : ((x / 2 ^ b : ℕ) : ℝ) ≤ (x : ℝ) / 2 ^ b := by
    have := Nat.cast_div_le (α := ℝ) (m := x) (n := 2 ^ b)
    simpa using this
  push_cast at h1
  linarith

/-- `x < 2^{nbits x}`. -/
theorem lt_two_pow_nbits (x : ℕ) : x < 2 ^ nbits x := QUBxOrder.lt_pow_of_nbits_le x _ le_rfl

/-! ## 2. Sorted gaps -/

/-- **The gaps** of a list of positions from a start `a`: `x₁ − a, x₂ − x₁, …`. -/
def gaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, x :: xs => (x - a) :: gaps x xs

theorem length_gaps : ∀ (a : ℕ) (xs : List ℕ), (gaps a xs).length = xs.length
  | _, [] => rfl
  | _, x :: xs => by simp [gaps, length_gaps x xs]

/-- **Sorted positions in `[a, a + ℓ]` have gaps summing to `≤ ℓ`.** -/
theorem sum_gaps_le : ∀ (xs : List ℕ) (a ℓ : ℕ), xs.Pairwise (· ≤ ·) →
    (∀ y ∈ xs, a ≤ y ∧ y ≤ a + ℓ) → (gaps a xs).sum ≤ ℓ
  | [], _, _, _, _ => by simp [gaps]
  | x :: xs, a, ℓ, hs, hin => by
    have hx := hin x List.mem_cons_self
    have hs' := List.pairwise_cons.1 hs
    have ih := sum_gaps_le xs x (a + ℓ - x) hs'.2 fun y hy =>
      ⟨hs'.1 y hy, by have := (hin y (List.mem_cons_of_mem _ hy)).2; omega⟩
    simp only [gaps, List.sum_cons]
    omega

/-- **The bit cost of sorted positions**: `Σ nbits(gap) ≤ M b + ℓ / 2^b` for every `b`. -/
theorem sum_nbits_gaps_le (xs : List ℕ) (a ℓ b : ℕ) (hs : xs.Pairwise (· ≤ ·))
    (hin : ∀ y ∈ xs, a ≤ y ∧ y ≤ a + ℓ) :
    (((gaps a xs).map nbits).sum : ℝ) ≤ xs.length * b + (ℓ : ℝ) / 2 ^ b := by
  have hsum := sum_gaps_le xs a ℓ hs hin
  have key : ∀ l : List ℕ, (((l.map nbits).sum : ℕ) : ℝ) ≤ l.length * b + ((l.sum : ℕ) : ℝ) / 2 ^ b := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      have h1 := nbits_le_add_div_real y b
      have e1 : ((((y :: l).map nbits).sum : ℕ) : ℝ) = (nbits y : ℝ) + (((l.map nbits).sum : ℕ) : ℝ) := by
        rw [List.map_cons, List.sum_cons, Nat.cast_add]
      have e2 : (((y :: l).sum : ℕ) : ℝ) = (y : ℝ) + ((l.sum : ℕ) : ℝ) := by
        rw [List.sum_cons, Nat.cast_add]
      have e3 : ((y :: l).length : ℝ) = (l.length : ℝ) + 1 := by
        rw [List.length_cons, Nat.cast_succ]
      rw [e1, e2, e3, add_div]
      linarith
  have h1 := key (gaps a xs)
  rw [length_gaps] at h1
  have h2 : ((gaps a xs).sum : ℝ) / 2 ^ b ≤ (ℓ : ℝ) / 2 ^ b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hsum) (by positivity)
  linarith

/-! ## 3. The chain flow -/

/-- **The chain of kids at sibling-relative displacements.** -/
def chain : List (ℤ × Flow) → Flow
  | [] => .node 0 .word [] []
  | (d, f) :: rest => .node d .word [f, chain rest] []

theorem compile_chain_cons (d : ℤ) (f : Flow) (rest : List (ℤ × Flow)) :
    QPT2Code.compile (chain ((d, f) :: rest)) =
      [QPT2Cat.Op.push, QPT2Cat.Op.move d, QPT2Cat.Op.copyRL] ++
        (QPT2Code.compile f ++ (QPT2Code.compile (chain rest) ++ [])) ++ [] ++ [] ++
        [QPT2Cat.Op.ret] := by
  simp [chain, QPT2Code.compile, QPT2Code.compileL, Kind.pre, Kind.post, rowOps]

/-- **Operations of a chain**: `4(M + 1) + Σ ops(kid)`. -/
theorem chain_length : ∀ l : List (ℤ × Flow),
    (QPT2Code.compile (chain l)).length = 4 * (l.length + 1) + (l.map fun p => (QPT2Code.compile p.2).length).sum
  | [] => by simp [chain, QPT2Code.compile, QPT2Code.compileL, Kind.pre, Kind.post, rowOps]
  | (d, f) :: rest => by
    rw [compile_chain_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, List.map_cons,
      List.sum_cons, chain_length rest]
    ring

/-- **Numeric bits of a chain**: `Σ (nbits |d| + bits(kid))`. -/
theorem chain_fbits : ∀ l : List (ℤ × Flow),
    ((QPT2Code.compile (chain l)).map fbits).sum =
      (l.map fun p => nbits p.1.natAbs + ((QPT2Code.compile p.2).map fbits).sum).sum
  | [] => by simp [chain, QPT2Code.compile, QPT2Code.compileL, Kind.pre, Kind.post, rowOps, fbits, nbits]
  | (d, f) :: rest => by
    rw [compile_chain_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, fbits, chain_fbits rest]
    ring

/-- **Window bits of a chain**: `Σ wlen(kid)`. -/
theorem chain_wlen : ∀ l : List (ℤ × Flow),
    ((QPT2Code.compile (chain l)).map wlen).sum = (l.map fun p => ((QPT2Code.compile p.2).map wlen).sum).sum
  | [] => by simp [chain, QPT2Code.compile, QPT2Code.compileL, Kind.pre, Kind.post, rowOps, wlen]
  | (d, f) :: rest => by
    rw [compile_chain_cons]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, wlen, chain_wlen rest]
    ring

/-- The gaps as integer displacements. -/
def intGaps (a : ℕ) (xs : List ℕ) : List ℤ := List.map (fun x : ℕ => (x : ℤ)) (gaps a xs)

/-- **The sorted chain of kids at positions `xs`** (sorted, from `a`): its displacements are the gaps. -/
def sortedChain (a : ℕ) (xs : List ℕ) (kids : List Flow) : Flow :=
  chain (List.zip (intGaps a xs) kids)

theorem sum_zip_fbits : ∀ (g : List ℕ) (kids : List Flow), g.length = kids.length →
    ((List.zip (List.map (fun x : ℕ => (x : ℤ)) g) kids).map
        fun p => nbits p.1.natAbs + ((QPT2Code.compile p.2).map fbits).sum).sum =
      (g.map nbits).sum + (kids.map fun f => ((QPT2Code.compile f).map fbits).sum).sum
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: g, f :: kids, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, Int.natAbs_natCast]
    rw [sum_zip_fbits g kids (by simpa using h)]
    ring

/-- The displacement bits of a sorted chain are the gap bits. -/
theorem sortedChain_fbits (a : ℕ) (xs : List ℕ) (kids : List Flow) (hl : kids.length = xs.length) :
    ((QPT2Code.compile (sortedChain a xs kids)).map fbits).sum =
      ((gaps a xs).map nbits).sum + (kids.map fun f => ((QPT2Code.compile f).map fbits).sum).sum := by
  unfold sortedChain intGaps
  rw [chain_fbits]
  exact sum_zip_fbits _ _ (by rw [length_gaps, hl])

/-! ## 4. The colleagues of the words of the actual tree -/

open AT

/-- The anchors of the colleagues of a colleague chain. -/
def anchorsG : AT → List ℕ
  | gcons _ _ x _ _ r => x :: anchorsG r
  | _ => []

theorem length_anchorsG : ∀ t : AT, (anchorsG t).length = t.top
  | gcons _ _ _ _ _ r => by simp [anchorsG, AT.top, length_anchorsG r]
  | leaf .. => rfl
  | word .. => rfl
  | gnil => rfl
  | cnil => rfl
  | ccons .. => rfl
  | split .. => rfl

/-- The left end of a set of sites (`0` if empty). -/
def minN (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- **The gap cost of one word**: the colleague anchors, sorted, as gaps from the left end of the
word's creation booking `iv`. -/
def wgap (iv : Finset ℕ) (gs : AT) : ℕ :=
  ((gaps (minN iv) ((anchorsG gs).insertionSort (· ≤ ·))).map nbits).sum

/-- **The gap cost of a tree**: the sum of the gap costs of its words. -/
def gapCost : AT → ℕ
  | leaf .. => 0
  | word _ _ iv _ s gs => gapCost s + gapCost gs + wgap iv gs
  | gnil => 0
  | gcons _ _ _ p cs r => gapCost p + gapCost cs + gapCost r
  | cnil => 0
  | ccons y r => gapCost y + gapCost r
  | split _ y => gapCost y

/-- The colleagues of a chain are at most `mass / g` under the floor `g`. -/
theorem top_mul_le {g : ℕ → ℕ} {c : ℕ} : ∀ t : AT, Fl g c t → Sh .gens t → t.top * g c ≤ t.mass
  | gcons _ _ _ p cs r, ⟨hfl, _, _, hr⟩, ⟨_, _, hsr⟩ => by
    rw [AT.top, Nat.succ_mul, Nat.add_comm, AT.mass]
    exact Nat.add_le_add hfl (top_mul_le r hr hsr)
  | gnil, _, _ => by simp [AT.top]
  | leaf _ _ _ _, _, h => h.elim
  | word _ _ _ _ _ _, _, h => h.elim
  | cnil, _, h => h.elim
  | ccons _ _, _, h => h.elim
  | split _ _, _, h => h.elim

/-- The anchors of a colleague chain lie in the word's booking (clause (d), `AT.Geo`). -/
theorem anchors_sub {Cph : ℝ} {ub : ℕ → ℕ} {c : ℕ} {W : Finset ℕ} :
    ∀ t : AT, Geo Cph ub c W t → ∀ x ∈ anchorsG t, x ∈ W
  | gcons _ iv x _ _ r, ⟨hx, hsub, _, _, _, _, hr⟩, y, hy => by
    simp only [anchorsG, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hsub hx
    · exact anchors_sub r hr y hy
  | gnil, _, y, hy => by simp [anchorsG] at hy
  | leaf _ _ _ _, _, y, hy => by simp [anchorsG] at hy
  | word _ _ _ _ _ _, _, y, hy => by simp [anchorsG] at hy
  | cnil, _, y, hy => by simp [anchorsG] at hy
  | ccons _ _, _, y, hy => by simp [anchorsG] at hy
  | split _ _, _, y, hy => by simp [anchorsG] at hy

/-- The exponent of a clock: `b_c = nbits(⌈B⌉ g c)`, so `B g c < 2^{b_c}`. -/
def bexp (B : ℝ) (g : ℕ → ℕ) (c : ℕ) : ℕ := nbits (⌈B⌉₊ * g c)

/-- **The weight of a clock**: `λ(c) = (b_c + 1)/g c`. -/
def lamGap (B : ℝ) (g : ℕ → ℕ) (c : ℕ) : ℝ := ((bexp B g c : ℝ) + 1) / g c

theorem lamGap_nonneg (B : ℝ) (g : ℕ → ℕ) (c : ℕ) : 0 ≤ lamGap B g c := by
  unfold lamGap; positivity

/-- **One word**: the gap cost of a word of clock `c` and mass `p` whose booking is an interval with
`≤ B p` sites containing the anchors of its `≤ p / g c` colleagues is `≤ λ(c) p`. -/
theorem wgap_le {B : ℝ} {g : ℕ → ℕ} (hg : ∀ c, 1 ≤ g c) {c p : ℕ} {iv : Finset ℕ}
    {gs : AT} (hok : LeafOK B p iv) (hin : ∀ x ∈ anchorsG gs, x ∈ iv)
    (htop : gs.top * g c ≤ p) : (wgap iv gs : ℝ) ≤ lamGap B g c * p := by
  obtain ⟨hI, hne, hcard⟩ := hok
  set xs := (anchorsG gs).insertionSort (· ≤ ·) with hxs
  have hperm : xs.Perm (anchorsG gs) := List.perm_insertionSort _ _
  have hsorted : xs.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hmin : minN iv = iv.min' hne := by unfold minN; simp [hne]
  have hint : ∀ y ∈ xs, minN iv ≤ y ∧ y ≤ minN iv + iv.card := by
    intro y hy
    have hy' : y ∈ iv := hin y (hperm.mem_iff.1 hy)
    rw [hmin]
    refine ⟨iv.min'_le y hy', ?_⟩
    -- an interval: `max' − min' + 1 = card`
    have hsub : iv ⊆ Finset.Icc (iv.min' hne) (iv.max' hne) := fun x hx =>
      Finset.mem_Icc.2 ⟨iv.min'_le x hx, iv.le_max' x hx⟩
    have hsup : Finset.Icc (iv.min' hne) (iv.max' hne) ⊆ iv := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
      exact hI _ (iv.min'_mem hne) _ (iv.max'_mem hne) x h1 h2
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_le_card hsup
    rw [Nat.card_Icc] at hc1 hc2
    have := iv.le_max' y hy'
    omega
  have hb := sum_nbits_gaps_le xs (minN iv) iv.card (bexp B g c) hsorted hint
  have hlen : xs.length = gs.top := by rw [hperm.length_eq, length_anchorsG]
  rw [hlen] at hb
  have hgc0 : (0 : ℝ) < g c := Nat.cast_pos.mpr (hg c)
  have htop' : (gs.top : ℝ) ≤ (p : ℝ) / g c := by
    rw [le_div_iff₀ hgc0]; exact_mod_cast htop
  -- `2^{b_c} > ⌈B⌉ g c ≥ B g c`
  have hpow : B * g c ≤ (2 : ℝ) ^ bexp B g c := by
    have h1 : ⌈B⌉₊ * g c < 2 ^ bexp B g c := lt_two_pow_nbits _
    have h2 : (⌈B⌉₊ * g c : ℝ) < (2 : ℝ) ^ bexp B g c := by exact_mod_cast h1
    have h3 : B ≤ ⌈B⌉₊ := Nat.le_ceil B
    exact (mul_le_mul_of_nonneg_right h3 hgc0.le).trans h2.le
  have h2pos : (0 : ℝ) < 2 ^ bexp B g c := by positivity
  have hcard' : (iv.card : ℝ) / 2 ^ bexp B g c ≤ (p : ℝ) / g c := by
    rw [div_le_div_iff₀ h2pos hgc0]
    calc
      _ ≤ B * p * g c := mul_le_mul_of_nonneg_right hcard hgc0.le
      _ = (p : ℝ) * (B * g c) := by rw [mul_comm B, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hbc : (0 : ℝ) ≤ bexp B g c := Nat.cast_nonneg _
  have hw : (wgap iv gs : ℝ) = (((gaps (minN iv) xs).map nbits).sum : ℝ) := by
    unfold wgap; rw [← hxs]
  rw [hw]
  calc (((gaps (minN iv) xs).map nbits).sum : ℝ) ≤ gs.top * bexp B g c + iv.card / 2 ^ bexp B g c := hb
    _ ≤ (p : ℝ) / g c * bexp B g c + (p : ℝ) / g c :=
        add_le_add (mul_le_mul_of_nonneg_right htop' hbc) hcard'
    _ = lamGap B g c * p := by unfold lamGap; field_simp

/-- **The gap cost of a tree is at most `wsum λ`** (every word: `wgap ≤ λ(c) · mass`), for trees with
the colleague floor, the shape of the grammar, the geometry (d) and bounded word bookings; `c`, `W` are
the clock and booking of the nearest word above. -/
theorem gapCost_le {B : ℝ} {g : ℕ → ℕ} (hg : ∀ c, 1 ≤ g c) {Cph : ℝ}
    {ub : ℕ → ℕ} : ∀ (t : AT) (c : ℕ) (W : Finset ℕ),
    Fl g c t → Geo Cph ub c W t → WordLen B t →
      (Sh .coef t ∨ Sh .gens t ∨ ∃ k, Sh (.conns k) t) →
      (gapCost t : ℝ) ≤ QUBxCount.wsum (lamGap B g) t
  | leaf _ _ _ _, _, _, _, _, _, _ => by simp [gapCost, QUBxCount.wsum]
  | word c _ iv _ s gs, _, _, hf, hgeo, hw, hsh => by
    have hsh' : Sh .coef s ∧ Sh .gens gs := by
      rcases hsh with h | h | ⟨k, h⟩
      · exact ⟨h.1, h.2.1⟩
      · exact h.elim
      · exact h.elim
    have h1 := gapCost_le hg s c iv hf.1 hgeo.1 hw.2.1 (Or.inl hsh'.1)
    have h2 := gapCost_le hg gs c iv hf.2 hgeo.2 hw.2.2 (Or.inr (Or.inl hsh'.2))
    have htop : gs.top * g c ≤ s.mass + gs.mass := by
      have := top_mul_le gs hf.2 hsh'.2
      omega
    have h3 := wgap_le hg hw.1 (anchors_sub gs hgeo.2) htop
    push_cast at h3
    simp only [gapCost, QUBxCount.wsum]
    push_cast
    linarith
  | gnil, _, _, _, _, _, _ => by simp [gapCost, QUBxCount.wsum]
  | gcons _ _ _ p cs r, c, W, hf, hgeo, hw, hsh => by
    have hsh' : Sh .coef p ∧ Sh (.conns 2) cs ∧ Sh .gens r := by
      rcases hsh with h | h | ⟨k, h⟩
      · exact h.elim
      · exact h
      · cases h
    have h1 := gapCost_le hg p c W hf.2.1 hgeo.2.2.2.2.1 hw.1 (Or.inl hsh'.1)
    have h2 := gapCost_le hg cs c W hf.2.2.1 hgeo.2.2.2.2.2.1 hw.2.1
      (Or.inr (Or.inr ⟨2, hsh'.2.1⟩))
    have h3 := gapCost_le hg r c W hf.2.2.2 hgeo.2.2.2.2.2.2 hw.2.2 (Or.inr (Or.inl hsh'.2.2))
    simp only [gapCost, QUBxCount.wsum]
    push_cast
    linarith
  | cnil, _, _, _, _, _, _ => by simp [gapCost, QUBxCount.wsum]
  | ccons y r, c, W, hf, hgeo, hw, hsh => by
    obtain ⟨k, hk⟩ : ∃ k, Sh (.conns k) (ccons y r) := by
      rcases hsh with h | h | h
      · exact h.elim
      · exact h.elim
      · exact h
    cases k with
    | zero => exact hk.elim
    | succ k =>
      have h1 := gapCost_le hg y c W hf.1 hgeo.1 hw.1 (Or.inl hk.1)
      have h2 := gapCost_le hg r c W hf.2 hgeo.2 hw.2 (Or.inr (Or.inr ⟨k, hk.2⟩))
      simp only [gapCost, QUBxCount.wsum]
      push_cast
      linarith
  | split _ y, c, W, hf, hgeo, hw, hsh => by
    have hy : Sh .coef y := by
      rcases hsh with h | h | ⟨k, h⟩
      · exact h
      · exact h.elim
      · exact h.elim
    simpa [gapCost, QUBxCount.wsum] using gapCost_le hg y c W hf hgeo hw (Or.inl hy)

/-! ## On upstream's canonical run -/

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The sorted-gap bound on the actual run**: for the actual tree of a record `i` of the state after
`j` steps (grade `n`), the colleague anchors of all words, sorted and encoded by gaps, cost
`Σ_w wgap ≤ wsum λ t ≤ Λ_{j+1} n` bits, `λ(c) = (b_c + 1)/a′_c`, `b_c = nbits(⌈B₀⌉ a′_c)`.
Hypotheses: `FC.LegalRunHyp`, the unit box. -/
theorem gapCost_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (F.runAt γ ω L j).1.st.ord.idx) :
    (gapCost ((runTrees F γ ω L j).ord i) : ℝ) ≤
      QUBxCount.Lsum (lamGap (B0 F.par β') (F.Pr γ ω).ashell) (j + 1) *
        ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
  have hG := good_runTrees h hω L j
  have hgeo := QUBxGeo.geo_runTrees h hω L j
  have hw := word_runTrees h hω L j
  have hg : ∀ c, 1 ≤ (F.Pr γ ω).ashell c := fun c =>
    (SH.withRq_valid F.bp h.valid).one_le_ashell c
  have h1 := gapCost_le hg _ 0 ∅ (hG.ford i 0) (hgeo.ord i 0 ∅)
    (hw.ord i) (Or.inl (hG.sord i))
  have h2 := QUBxCount.wsum_le (lamGap_nonneg (B0 F.par β') (F.Pr γ ω).ashell) _ (j + 1)
    (hG.cord i)
  rw [hG.mord i] at h2
  linarith

end Canon

end QUPortFlow
