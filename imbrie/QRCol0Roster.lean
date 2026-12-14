import imbrie.QULaRoster
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YRoster

/-! # QRCol0Roster · chain words of the prefix roster over every hard interval (D1, fact (1))

Round of 2026-12-09, item `QRCol0`. Log: `QR_COL0_log.md`.

`QUSw.Chain0` (fact (1) behind `QUSup.Cover0`, i.e. behind the plain clause at clock 0) asks the start
roster to contain, for every hard interval `V` shorter than `a_2`, a selected ordinary record with visit
`V`. Here is the roster half, with no sample and no mask other than the leaves.

* Stage 1 of `yRun`: every hard leaf is a generator (`yOff` of a leaf is the leaf, weight `1`) and a
  principal seed. The depth-`p` words `[g_p, [g_{p−1}, …, [g_1, leaf]]]` of `rLayer gs off p` are
  the principal words of `rCorrection … (p − 1)` (coefficient `p/(p+1)!`), degree `p + 1`, weight `> 0`.
  Such a word with generators at the sites `a + 1, …, b` and then `p − (b − a)` times at `a` has visit
  `[a, b]` (`chain_layer`).
* A depth `p ≤ N` word is in the finite words (`k = p − 1 < N`), a depth `p > N` word is in the tail
  series; both survive the later stages `j ≤ N` as soon as their degree exceeds `N` (they are not
  selected; the tail keeps its words by the layer of depth `0`, `inOrd_yRun`).
* So at every degree `d ≥ N + 1` and every hard interval `V` of length `≤ d`, the ordinary family of
  `yRun N mask o L k` (`1 ≤ k ≤ N`) has a live term of visit `V` and degree `d` (`inOrd_yRun`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCol0

open MBL ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YRoster
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Words of a layer -/

/-- A live term with visit `V` and degree `d`. -/
abbrev Live (V : Ival) (d : ℕ) (t : RT L) : Prop := t.visit = V ∧ t.deg = d ∧ 0 < t.wt

theorem joins_of_point_right {a : ℤ} {T : ℕ} (c : ℤ) (h1 : a ≤ c) (h2 : c ≤ a + T + 1) :
    rJoins (Ival.point c) ⟨a, T⟩ = true := by
  simp only [rJoins, QULa.point_hi, QULa.point_lo, decide_eq_true_eq]
  show c ≤ a + (T : ℤ) + 1 ∧ a ≤ c + 1
  omega

theorem bracket_mem_layer {gs xs : List (RT L)} {g x : RT L} {t : ℕ} (hg : g ∈ gs)
    (hx : x ∈ rLayer gs xs t) (hj : rJoins g.visit x.visit = true) :
    rBracket g x ∈ rLayer gs xs (t + 1) := by
  show rBracket g x ∈ gs.flatMap fun g => rChildren g (rLayer gs xs t)
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
  rw [hj]
  exact List.mem_singleton_self _

theorem hull_point_left {a : ℤ} {T : ℕ} :
    (Ival.point (a + T + 1)).hull ⟨a, T⟩ = ⟨a, T + 1⟩ := by
  unfold Ival.hull
  rw [QULa.point_lo, QULa.point_hi]
  have h1 : min (a + (T : ℤ) + 1) a = a := by omega
  have h2 : max (a + (T : ℤ) + 1) (⟨a, T⟩ : Ival).hi = a + T + 1 := by
    show max (a + (T : ℤ) + 1) (a + T) = _
    omega
  rw [show (⟨a, T⟩ : Ival).lo = a from rfl, h1, h2]
  have h3 : (a + (T : ℤ) + 1 - a).toNat = T + 1 := by omega
  show Ival.ofEnds a (a + T + 1) = _
  unfold Ival.ofEnds
  rw [h3]

theorem hull_point_pad (a : ℤ) (T : ℕ) : (Ival.point a).hull ⟨a, T⟩ = ⟨a, T⟩ := by
  unfold Ival.hull
  rw [QULa.point_lo, QULa.point_hi]
  have h1 : min a (⟨a, T⟩ : Ival).lo = a := by
    show min a a = a
    exact min_self a
  have h2 : max a (⟨a, T⟩ : Ival).hi = a + T := by
    show max a (a + (T : ℤ)) = _
    omega
  rw [h1, h2]
  have h3 : (a + (T : ℤ) - a).toNat = T := by omega
  unfold Ival.ofEnds
  rw [h3]

theorem joins_pad (a : ℤ) (T : ℕ) : rJoins (Ival.point a) ⟨a, T⟩ = true := by
  simp only [rJoins, QULa.point_hi, QULa.point_lo, decide_eq_true_eq]
  show a ≤ a + (T : ℤ) + 1 ∧ a ≤ a + 1
  omega

/-- **The chain**: `[g_T, …, [g_1, seed]]` over the sites `a + 1, …, a + T`, with the seed at `a`. -/
theorem chain_layer {gs xs : List (RT L)} {a : ℤ}
    (hseed : ∃ z ∈ xs, Live (Ival.point a) 1 z) :
    ∀ T : ℕ, (∀ y : ℤ, a ≤ y → y ≤ a + T → ∃ z ∈ gs, Live (Ival.point y) 1 z) →
      ∃ x ∈ rLayer gs xs T, Live (⟨a, T⟩ : Ival) (T + 1) x := by
  intro T
  induction T with
  | zero =>
    intro _
    obtain ⟨z, hz, hl⟩ := hseed
    exact ⟨z, hz, by simpa [Live, Ival.point] using hl⟩
  | succ T ih =>
    intro hg
    obtain ⟨x, hx, hxv, hxd, hxw⟩ := ih (fun y h1 h2 => hg y h1 (by push_cast; omega))
    obtain ⟨g, hgm, hgv, hgd, hgw⟩ := hg (a + T + 1) (by omega) (by push_cast; omega)
    refine ⟨rBracket g x, bracket_mem_layer hgm hx ?_, ?_, ?_, ?_⟩
    · rw [hgv, hxv]
      exact joins_of_point_right _ (by omega) le_rfl
    · show g.visit.hull x.visit = _
      rw [hgv, hxv]
      exact hull_point_left
    · show g.deg + x.deg = T + 1 + 1
      rw [hgd, hxd]
      omega
    · show 0 < 2 * g.wt * x.wt
      positivity

/-- **Padding**: `q` more generators at the left end do not change the visit. -/
theorem pad_layer {gs xs : List (RT L)} {a : ℤ} {T : ℕ}
    (hga : ∃ z ∈ gs, Live (Ival.point a) 1 z) {t : ℕ}
    (h : ∃ x ∈ rLayer gs xs t, Live (⟨a, T⟩ : Ival) (t + 1) x) :
    ∀ q : ℕ, ∃ x ∈ rLayer gs xs (t + q), Live (⟨a, T⟩ : Ival) (t + q + 1) x := by
  intro q
  induction q with
  | zero => exact h
  | succ q ih =>
    obtain ⟨x, hx, hxv, hxd, hxw⟩ := ih
    obtain ⟨g, hgm, hgv, hgd, hgw⟩ := hga
    refine ⟨rBracket g x, bracket_mem_layer hgm hx ?_, ?_, ?_, ?_⟩
    · rw [hgv, hxv]
      exact joins_pad a T
    · show g.visit.hull x.visit = _
      rw [hgv, hxv]
      exact hull_point_pad a T
    · show g.deg + x.deg = t + (q + 1) + 1
      rw [hgd, hxd]
      omega
    · show 0 < 2 * g.wt * x.wt
      positivity

/-- **A word of every depth `p ≥ T` over `[a, a + T]`** (`T + 1` sites, degree `p + 1`). -/
theorem word_layer {gs xs : List (RT L)} {a : ℤ} {T p : ℕ} (hp : T ≤ p)
    (hseed : ∃ z ∈ xs, Live (Ival.point a) 1 z)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a + T → ∃ z ∈ gs, Live (Ival.point y) 1 z) :
    ∃ x ∈ rLayer gs xs p, Live (⟨a, T⟩ : Ival) (p + 1) x := by
  obtain ⟨x, hx, hl⟩ := chain_layer hseed T hg
  have := pad_layer (gs := gs) (xs := xs) (a := a) (T := T) (hg a le_rfl (by omega)) ⟨x, hx, hl⟩ (p - T)
  have e : T + (p - T) = p := by omega
  rw [e] at this
  exact this

/-! ## 2. The principal words are in the ordinary family after a stage -/

/-- **A depth-`k + 1` principal word of a stage is a term of the ordinary family after the stage**
(finite words if `k < N`, tail series if `N ≤ k`), scaled by `(k + 1)/(k + 2)!`. -/
theorem principal_mem_adv (s : RState L) (N j k : ℕ) {x : RT L}
    (hx : x ∈ rLayer (yGens j s) ((s.regular.filter (rSelect j)).map yOff) (k + 1)) :
    ∃ i, (ordFamR (yAdvance N j s)).term i =
      rScale (((k : ℚ) + 1) / (((k + 2).factorial : ℕ) : ℚ)) x := by
  have hy : rScale (((k : ℚ) + 1) / (((k + 2).factorial : ℕ) : ℚ)) x ∈
      rCorrection (yGens j s) ((s.regular.filter (rSelect j)).map yOff)
        ((s.diagonal ++ (s.regular.filter (rSelect j)).map yDiag) ++
          s.regular.filter (fun x => !rSelect j x)) k :=
    List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  by_cases hk : k < N
  · have hm : rScale (((k : ℚ) + 1) / (((k + 2).factorial : ℕ) : ℚ)) x ∈ (yAdvance N j s).regular := by
      unfold yAdvance
      refine List.mem_append_right _ ?_
      unfold rFiniteWords
      exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hy⟩
    obtain ⟨m, hm⟩ := List.get_of_mem hm
    exact ⟨Sum.inl m, hm⟩
  · have e : k - N + N = k := by omega
    have hm : rScale (((k : ℚ) + 1) / (((k + 2).factorial : ℕ) : ℚ)) x ∈
        rCorrection (yGens j s) ((s.regular.filter (rSelect j)).map yOff)
          ((s.diagonal ++ (s.regular.filter (rSelect j)).map yDiag) ++
            s.regular.filter (fun x => !rSelect j x)) (k - N + N) := by
      rw [e]
      exact hy
    obtain ⟨m, hm⟩ := List.get_of_mem hm
    exact ⟨Sum.inr (Sum.inr ⟨k - N, m⟩), hm⟩

/-- **Words of degree `≠ j` survive the stage `j`** in the ordinary family. -/
theorem inOrd_adv {N j d : ℕ} {V : Ival} (hjd : j < d) (s : RState L)
    (h : ∃ i, Live V d ((ordFamR s).term i)) :
    ∃ i, Live V d ((ordFamR (yAdvance N j s)).term i) := by
  obtain ⟨i, hv, hd, hw⟩ := h
  rcases i with i | i
  · have hm : s.regular.get i ∈ (yAdvance N j s).regular := by
      unfold yAdvance
      refine List.mem_append_left _ (List.mem_filter.2 ⟨List.get_mem _ _, ?_⟩)
      have : (s.regular.get i).deg = d := hd
      simp [rSelect, this]
      omega
    obtain ⟨m, hm⟩ := List.get_of_mem hm
    exact ⟨Sum.inl m, by rw [show (ordFamR (yAdvance N j s)).term (Sum.inl m) = (yAdvance N j s).regular.get m from rfl, hm]; exact ⟨hv, hd, hw⟩⟩
  · refine ⟨Sum.inr (Sum.inl ⟨i, 0, ⟨0, by simp [rLayer]⟩⟩), ?_⟩
    show Live V d (rScale (((0 : ℕ).factorial : ℚ)⁻¹) ((rLayer (yGens j s) [(rTailFam s.tail).term i] 0).get ⟨0, by simp [rLayer]⟩))
    simp only [rLayer, List.get_eq_getElem, List.getElem_cons_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, rScale, one_mul]
    exact ⟨hv, hd, hw⟩

/-! ## 3. Stage 1 -/

section Stage1
variable {N : ℕ} {mask : ℤ → Bool} {o : ℤ}

/-- A hard leaf is a live generator of stage 1. -/
theorem leaf_mem_gens1 (x : Fin L) (hx : mask (o + (x.val : ℤ)) = true) :
    rLeaf x ∈ yGens 1 (rInitial mask o L) := by
  have hl := QULa.leaf_mem_initial (mask := mask) (o := o) x hx
  have hsel : rSelect 1 (rLeaf x) = true := by simp [rSelect, rLeaf]
  exact List.mem_map.2 ⟨rLeaf x, List.mem_filter.2 ⟨hl, hsel⟩, QULa.yOff_leaf x⟩

theorem leaf_live (x : Fin L) : Live (Ival.point (x.val : ℤ)) 1 (rLeaf x) :=
  ⟨rfl, rfl, by simp [rLeaf]⟩

/-- Hard sites of the volume give live generators. -/
theorem gens1_of_hard {a b : ℤ} (ha : 0 ≤ a) (hb : b < (L : ℤ))
    (hh : ∀ y : ℤ, a ≤ y → y ≤ b → mask (o + y) = true) :
    ∀ y : ℤ, a ≤ y → y ≤ b → ∃ z ∈ yGens 1 (rInitial mask o L), Live (Ival.point y) 1 z := by
  intro y h1 h2
  refine ⟨rLeaf ⟨y.toNat, by omega⟩, leaf_mem_gens1 _ ?_, ?_⟩
  · have : ((⟨y.toNat, by omega⟩ : Fin L).val : ℤ) = y := by
      show ((y.toNat : ℕ) : ℤ) = y
      omega
    rw [this]
    exact hh y h1 h2
  · have := leaf_live (L := L) ⟨y.toNat, by omega⟩
    have e : ((⟨y.toNat, by omega⟩ : Fin L).val : ℤ) = y := by
      show ((y.toNat : ℕ) : ℤ) = y
      omega
    rw [e] at this
    exact this

/-- **The words of stage 1 are in the ordinary family of the state after stage 1**, at every degree
`d ≥ N + 1`, over every hard interval of at most `d` sites. -/
theorem inOrd_stage1 (hN : 1 ≤ N) {a : ℤ} {T d : ℕ} (hd : N + 1 ≤ d) (hTd : T + 1 ≤ d)
    (ha : 0 ≤ a) (hb : a + T < (L : ℤ))
    (hh : ∀ y : ℤ, a ≤ y → y ≤ a + T → mask (o + y) = true) :
    ∃ i, Live (⟨a, T⟩ : Ival) d ((ordFamR (yRun N mask o L 1)).term i) := by
  have hg := gens1_of_hard (mask := mask) (o := o) (L := L) ha (b := a + T) hb hh
  have hseed := hg a le_rfl (by omega)
  -- the depth-`p` word, `p = d - 1`
  obtain ⟨x, hx, hxv, hxd, hxw⟩ := word_layer (gs := yGens 1 (rInitial mask o L))
    (xs := ((rInitial mask o L).regular.filter (rSelect 1)).map yOff) (a := a) (T := T) (p := d - 1)
    (by omega) hseed hg
  have e : d - 1 = (d - 2) + 1 := by omega
  rw [e] at hx
  have hc : (0 : ℚ) < (((d - 2 : ℕ) : ℚ) + 1) / (((d - 2 + 2).factorial : ℕ) : ℚ) := by positivity
  obtain ⟨i, hi⟩ := principal_mem_adv (rInitial mask o L) N 1 (d - 2) hx
  refine ⟨i, ?_⟩
  show Live _ d ((ordFamR (yAdvance N 1 (rInitial mask o L))).term i)
  rw [hi]
  refine ⟨hxv, ?_, ?_⟩
  · show x.deg = d
    rw [hxd]
    omega
  · show 0 < _ * x.wt
    positivity

/-- **Every stage `1 ≤ k ≤ N` of the roster has the word**: the later stages `j ≤ N < d` do not select it. -/
theorem inOrd_yRun (hN : 1 ≤ N) {a : ℤ} {T d : ℕ} (hd : N + 1 ≤ d) (hTd : T + 1 ≤ d)
    (ha : 0 ≤ a) (hb : a + T < (L : ℤ))
    (hh : ∀ y : ℤ, a ≤ y → y ≤ a + T → mask (o + y) = true) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N → ∃ i, Live (⟨a, T⟩ : Ival) d ((ordFamR (yRun N mask o L k)).term i) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; exact inOrd_stage1 hN hd hTd ha hb hh
  | succ k hk ih =>
    intro hkN
    exact inOrd_adv (by omega) _ (ih (by omega))

end Stage1

end QRCol0
