import imbrie.FCStart
import imbrie.I1YDefs
import imbrie.I1YRoster
import imbrie.I1ZDefs
import imbrie.I1ZRoster

/-! # QULaRoster · the start roster at a free mask: a live positive atom at every hard site, and
the visits of the roster terms inside the hard sites (worker QULa)

Round of 2026-12-07 19:00, item 3 (root locality): the defect F0 of `QU_GSEP_log.md`.
Log `QU_LA_log.md`.

* §1 (step 2 of F0, roster half). `selfTerm x` is the bracket of the leaf at a hard site `x` with its
  own off part, scaled by the principal coefficient `1/2`: degree `2`, visit `{x}`, flip `0`, weight
  `1`. It is a regular term after stage 1 (`selfTerm_mem_yRun_one`), diagonal from stage 2 on
  (`selfTerm_mem_yRun_two`, `yRun_diag_mono'`), hence a diagonal term of the paper's roster `yOut`
  as soon as the prefix depth `K P = a_1 − 1 ≥ 2` (`selfTerm_mem_yOut`), and a LIVE positive atom of
  the canonical start `FC.fstartY` (`exists_posIx`), with kind `pos 2 x 1 (buf {x})` and booking
  `buf {x} = {x − 1, x, x + 1} ∩ Λ` (`start_posAtom_book`, `start_posAtom_kind`).
* §2 (input of step 3). Every roster term of `yRun` (diagonal, regular list, tail family) has its
  visit inside the hard sites of the mask (`yRun_hard`, `ordFamR_hard`): a word never crosses a soft
  site (two visits are joined only if they meet or abut).

Everything here is proved; nothing is a hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULa

open MBL ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YRoster I1YDefs
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 0. Intervals -/

theorem ival_hi_ge (I : Ival) : I.lo ≤ I.hi := by
  unfold Ival.hi
  omega

theorem ofEnds_hi {a b : ℤ} (h : a ≤ b) : (Ival.ofEnds a b).hi = b := by
  simp only [Ival.ofEnds, Ival.hi]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem hull_lo (I J : Ival) : (I.hull J).lo = min I.lo J.lo := rfl

theorem hull_hi (I J : Ival) : (I.hull J).hi = max I.hi J.hi := by
  unfold Ival.hull
  have := ival_hi_ge I
  have := ival_hi_ge J
  exact ofEnds_hi (by omega)

theorem point_lo (a : ℤ) : (Ival.point a).lo = a := rfl

theorem point_hi (a : ℤ) : (Ival.point a).hi = a := by
  simp [Ival.point, Ival.hi]

theorem hull_point (a : ℤ) : (Ival.point a).hull (Ival.point a) = Ival.point a := by
  simp [Ival.hull, Ival.ofEnds, Ival.point, Ival.hi]

/-! ## 1. The self-bracket of a leaf -/

/-- **The self-bracket of the leaf at `x`**: `[a_x, off(a_x)]` with the principal coefficient
`1/2`: degree `2`, visit `{x}`, flip `X_x X_x = 0` (diagonal), weight `1`. -/
def selfTerm (x : Fin L) : RT L := ⟨2, Ival.point (x.val : ℤ), 0, 1⟩

theorem leaf_flip_ne (x : Fin L) : (rLeaf x).flip ≠ 0 := by
  intro h
  have h1 := congrFun h x
  simp [rLeaf] at h1

theorem yOff_leaf (x : Fin L) : yOff (rLeaf x) = rLeaf x := by
  unfold yOff oFlag rScale
  split_ifs with h
  · exact absurd h (leaf_flip_ne x)
  · simp [rLeaf]

theorem config_add_self (f : Config L) : f + f = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize f i = a
  revert a
  decide

theorem bracket_leaf_self (x : Fin L) :
    rScale ((0 + 1 : ℚ) / ((0 + 2).factorial : ℚ)) (rBracket (rLeaf x) (rLeaf x)) = selfTerm x := by
  simp only [rScale, rBracket, rLeaf, selfTerm, hull_point, config_add_self]
  norm_num [Nat.factorial]

theorem yDiag_selfTerm (x : Fin L) : yDiag (selfTerm x) = selfTerm x := by
  unfold yDiag dFlag rScale
  simp [selfTerm]

theorem rJoins_self (I : Ival) : rJoins I I = true := by
  have := ival_hi_ge I
  simp only [rJoins, decide_eq_true_eq]
  omega

/-- A hard leaf is a regular term of the initial roster. -/
theorem leaf_mem_initial {mask : ℤ → Bool} {o : ℤ} (x : Fin L) (hx : mask (o + (x.val : ℤ)) = true) :
    rLeaf x ∈ (rInitial mask o L).regular := by
  show rLeaf x ∈ (rLeaves L).filter (fun t => mask (o + t.visit.lo))
  rw [List.mem_filter]
  exact ⟨List.mem_ofFn.mpr ⟨x, rfl⟩, hx⟩

/-- **Stage 1**: the self-bracket of every hard leaf is a regular term (principal word of depth 1,
coefficient `1/2`, weight `2 · 1 · 1`). -/
theorem selfTerm_mem_yRun_one {N : ℕ} (hN : 1 ≤ N) {mask : ℤ → Bool} {o : ℤ} (x : Fin L)
    (hx : mask (o + (x.val : ℤ)) = true) : selfTerm x ∈ (yRun N mask o L 1).regular := by
  have hl := leaf_mem_initial x hx
  have hsel : rSelect 1 (rLeaf x) = true := by simp [rSelect, rLeaf]
  have hoff : rLeaf x ∈ ((rInitial mask o L).regular.filter (rSelect 1)).map yOff :=
    List.mem_map.2 ⟨rLeaf x, List.mem_filter.2 ⟨hl, hsel⟩, yOff_leaf x⟩
  have hlay : rBracket (rLeaf x) (rLeaf x) ∈
      rLayer (yGens 1 (rInitial mask o L)) (((rInitial mask o L).regular.filter (rSelect 1)).map yOff)
        (0 + 1) := by
    show rBracket (rLeaf x) (rLeaf x) ∈ (yGens 1 (rInitial mask o L)).flatMap fun g =>
      rChildren g (((rInitial mask o L).regular.filter (rSelect 1)).map yOff)
    refine List.mem_flatMap.2 ⟨rLeaf x, hoff, ?_⟩
    refine List.mem_flatMap.2 ⟨rLeaf x, hoff, ?_⟩
    rw [rJoins_self]
    exact List.mem_singleton_self _
  show selfTerm x ∈ (yAdvance N 1 (rInitial mask o L)).regular
  unfold yAdvance
  refine List.mem_append_right _ ?_
  unfold rFiniteWords
  refine List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), ?_⟩
  unfold rCorrection
  refine List.mem_append_left _ (List.mem_map.2 ⟨_, hlay, bracket_leaf_self x⟩)

/-- **Stage 2**: the self-bracket (flip `0`) is diagonal. -/
theorem selfTerm_mem_yRun_two {N : ℕ} (hN : 1 ≤ N) {mask : ℤ → Bool} {o : ℤ} (x : Fin L)
    (hx : mask (o + (x.val : ℤ)) = true) : selfTerm x ∈ (yRun N mask o L 2).diagonal := by
  show selfTerm x ∈ (yAdvance N 2 (yRun N mask o L 1)).diagonal
  unfold yAdvance
  refine List.mem_append_right _ (List.mem_map.2 ⟨selfTerm x, ?_, yDiag_selfTerm x⟩)
  refine List.mem_filter.2 ⟨selfTerm_mem_yRun_one hN x hx, ?_⟩
  simp [rSelect, selfTerm]

/-- The diagonal list only grows. -/
theorem yRun_diag_mono {N : ℕ} {mask : ℤ → Bool} {o : ℤ} {k : ℕ} {t : RT L}
    (h : t ∈ (yRun N mask o L k).diagonal) : t ∈ (yRun N mask o L (k + 1)).diagonal := by
  show t ∈ (yAdvance N (k + 1) (yRun N mask o L k)).diagonal
  exact List.mem_append_left _ h

theorem yRun_diag_mono' {N : ℕ} {mask : ℤ → Bool} {o : ℤ} {k m : ℕ} (hkm : k ≤ m) {t : RT L}
    (h : t ∈ (yRun N mask o L k).diagonal) : t ∈ (yRun N mask o L m).diagonal := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact yRun_diag_mono ih

/-- **The self-bracket of a hard site is a diagonal term of the paper's roster** of the prefix,
as soon as the prefix depth `K P = a_1 − 1` is at least `2`. -/
theorem selfTerm_mem_yOut {P : Params} (hK : 2 ≤ PX.SB.K P) {μ : ℤ → Bool} {o : ℤ} (x : Fin L)
    (hx : μ (o + (x.val : ℤ)) = true) : selfTerm x ∈ (yOut P μ o L).diagonal :=
  yRun_diag_mono' hK (selfTerm_mem_yRun_two (by omega) x hx)

/-- **A live positive atom of the start at every hard site**: an index of `PosIdxY` (anchor in `Λ`,
syntactic weight `1 ≠ 0`) whose roster term is the self-bracket. -/
theorem exists_posIx {P : Params} (hK : 2 ≤ PX.SB.K P) {μ : ℤ → Bool} {o : ℤ} (x : Fin L)
    (hx : μ (o + (x.val : ℤ)) = true) :
    ∃ i : PosIdxY (yOut P μ o L), posRT (yOut P μ o L) i.1 = selfTerm x := by
  obtain ⟨m, hm⟩ := List.get_of_mem (selfTerm_mem_yOut hK x hx)
  have hk : KeepZ ((yOut P μ o L).diagonal.get m) := by
    rw [hm]
    exact ⟨x, rfl⟩
  refine ⟨⟨⟨m, hk⟩, ?_⟩, hm⟩
  show ((yOut P μ o L).diagonal.get m).wt ≠ 0
  rw [hm]
  simp [selfTerm]

section Start
variable {P : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ}
  {plus : Config L}

/-- **The booking of the positive atom at `x`**: `buf {x}`. -/
theorem start_posAtom_book (i : PosIdxY (yOut P μ o L)) {x : Fin L}
    (hi : posRT (yOut P μ o L) i.1 = selfTerm x) :
    ((FC.fstartY P n μ ω o L plus).st.atom (Sum.inr i)).book = buf (Ival.point (x.val : ℤ)) := by
  show buf (posRT (yOut P μ o L) i.1).visit = _
  rw [hi]
  rfl

/-- **The kind of the positive atom at `x`**: `pos 2 a 1 (buf {x})`. -/
theorem start_posAtom_kind (i : PosIdxY (yOut P μ o L)) {x : Fin L}
    (hi : posRT (yOut P μ o L) i.1 = selfTerm x) :
    ∃ a, ((FC.fstartY P n μ ω o L plus).st.atom (Sum.inr i)).kind =
      AtomKind.pos 2 a 1 (buf (Ival.point (x.val : ℤ))) := by
  refine ⟨rlo _ i.1.2, ?_⟩
  show AtomKind.pos (posRT (yOut P μ o L) i.1).deg (rlo _ i.1.2) ((posRT (yOut P μ o L) i.1).wt : ℝ)
    (buf (posRT (yOut P μ o L) i.1).visit) = _
  simp only [hi, selfTerm]
  norm_num

end Start

/-- **The one-site buffer of a site**: `x − 1` and `x + 1` are in `buf {x}` when they are sites. -/
theorem mem_buf_point {x y : Fin L} (h1 : (y.val : ℤ) + 1 ≥ x.val) (h2 : (y.val : ℤ) ≤ x.val + 1) :
    y ∈ (buf (Ival.point (x.val : ℤ)) : Finset (Fin L)) := by
  rw [buf, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold Prefix.InBuffer
  rw [point_lo, point_hi]
  omega

/-! ## 2. Visits inside the hard sites -/

/-- **The visit of a roster term lies in the hard sites** of the mask (box coordinates, offset `o`). -/
def HardRT (mask : ℤ → Bool) (o : ℤ) (t : RT L) : Prop :=
  ∀ y : ℤ, t.visit.lo ≤ y → y ≤ t.visit.hi → mask (o + y) = true

/-- Every term of the list has its visit in the hard sites. -/
def HL (mask : ℤ → Bool) (o : ℤ) (xs : List (RT L)) : Prop := ∀ t ∈ xs, HardRT mask o t

/-- Every word of a roster tail has its visit in the hard sites. -/
def TH (mask : ℤ → Bool) (o : ℤ) : RTail L → Prop
  | .zero => True
  | .series w => ∀ k, HL mask o (w k)
  | .rotate gs t => HL mask o gs ∧ TH mask o t
  | .add t u => TH mask o t ∧ TH mask o u

/-- The lists and the tail of a roster state have their visits in the hard sites. -/
def SH (mask : ℤ → Bool) (o : ℤ) (s : RState L) : Prop :=
  HL mask o s.diagonal ∧ HL mask o s.regular ∧ TH mask o s.tail

section Hard
variable {mask : ℤ → Bool} {o : ℤ}

theorem hardRT_scale {c : ℚ} {t : RT L} (h : HardRT mask o t) : HardRT mask o (rScale c t) := h

/-- **A bracket of two joined hard visits is hard**: the hull of two meeting or abutting intervals is
their union. -/
theorem hardRT_bracket {g t : RT L} (hg : HardRT mask o g) (ht : HardRT mask o t)
    (hj : rJoins g.visit t.visit = true) : HardRT mask o (rBracket g t) := by
  intro y h1 h2
  have e1 : (rBracket g t).visit.lo = min g.visit.lo t.visit.lo := hull_lo _ _
  have e2 : (rBracket g t).visit.hi = max g.visit.hi t.visit.hi := hull_hi _ _
  rw [e1] at h1
  rw [e2] at h2
  simp only [rJoins, decide_eq_true_eq] at hj
  have := ival_hi_ge g.visit
  have := ival_hi_ge t.visit
  by_cases hy : g.visit.lo ≤ y ∧ y ≤ g.visit.hi
  · exact hg y hy.1 hy.2
  · refine ht y ?_ ?_ <;> omega

theorem hl_append {xs ys : List (RT L)} (hx : HL mask o xs) (hy : HL mask o ys) :
    HL mask o (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hx t h
  · exact hy t h

theorem hl_filter {xs : List (RT L)} (p : RT L → Bool) (hx : HL mask o xs) :
    HL mask o (xs.filter p) := fun t ht => hx t (List.mem_filter.1 ht).1

theorem hl_map_scale {xs : List (RT L)} (f : RT L → ℚ) (hx : HL mask o xs) :
    HL mask o (xs.map fun t => rScale (f t) t) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact hardRT_scale (hx u hu)

theorem hl_map_scale' {xs : List (RT L)} (c : ℚ) (hx : HL mask o xs) :
    HL mask o (xs.map (rScale c)) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact hardRT_scale (hx u hu)

theorem hl_diag {xs : List (RT L)} (hx : HL mask o xs) : HL mask o (xs.map yDiag) :=
  hl_map_scale dFlag hx

theorem hl_off {xs : List (RT L)} (hx : HL mask o xs) : HL mask o (xs.map yOff) :=
  hl_map_scale oFlag hx

theorem hl_children {g : RT L} {xs : List (RT L)} (hg : HardRT mask o g) (hx : HL mask o xs) :
    HL mask o (rChildren g xs) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  split at ht
  · rename_i hj
    rw [List.mem_singleton] at ht
    subst ht
    exact hardRT_bracket hg (hx u hu) hj
  · simp at ht

theorem hl_layer {gs xs : List (RT L)} (hg : HL mask o gs) (hx : HL mask o xs) (p : ℕ) :
    HL mask o (rLayer gs xs p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro t ht
    obtain ⟨g, hgm, ht⟩ := List.mem_flatMap.1 ht
    exact hl_children (hg g hgm) ih t ht

theorem hl_correction {gs off ord : List (RT L)} (hg : HL mask o gs) (ho : HL mask o off)
    (hr : HL mask o ord) (k : ℕ) : HL mask o (rCorrection gs off ord k) :=
  hl_append (hl_map_scale' _ (hl_layer hg ho _)) (hl_map_scale' _ (hl_layer hg hr _))

theorem hl_finiteWords {N : ℕ} {f : ℕ → List (RT L)} (hf : ∀ k, HL mask o (f k)) :
    HL mask o (rFiniteWords N f) := by
  intro t ht
  obtain ⟨k, -, ht⟩ := List.mem_flatMap.1 ht
  exact hf k t ht

theorem hl_leaves_filter : HL mask o ((rLeaves L).filter (fun t => mask (o + t.visit.lo))) := by
  intro t ht
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
  unfold rLeaves at h1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
  intro y hy1 hy2
  have e1 : (rLeaf i).visit.lo = (i.val : ℤ) := rfl
  have e2 : (rLeaf i).visit.hi = (i.val : ℤ) := point_hi _
  rw [e1] at hy1 h2
  rw [e2] at hy2
  have : y = (i.val : ℤ) := by omega
  subst this
  exact h2

theorem sh_initial : SH mask o (rInitial mask o L) :=
  ⟨fun t ht => by simp [rInitial] at ht, hl_leaves_filter, trivial⟩

theorem sh_yAdvance {N j : ℕ} {s : RState L} (h : SH mask o s) : SH mask o (yAdvance N j s) := by
  obtain ⟨hd, hr, ht⟩ := h
  have hc := hl_filter (rSelect j) hr
  have hn := hl_filter (fun x => !rSelect j x) hr
  have hds := hl_append hd (hl_diag hc)
  have hord := hl_append hds hn
  have hg : HL mask o (yGens j s) := hl_off hc
  refine ⟨hds, hl_append hn (hl_finiteWords fun k => hl_correction hg (hl_off hc) hord k),
    ⟨hg, ht⟩, fun k => hl_correction hg (hl_off hc) hord _⟩

/-- **Every roster term of `yRun` has its visit in the hard sites.** -/
theorem yRun_hard (N : ℕ) (k : ℕ) : SH mask o (yRun N mask o L k) := by
  induction k with
  | zero => exact sh_initial
  | succ k ih => exact sh_yAdvance ih

theorem tailFam_hard {t : RTail L} (ht : TH mask o t) : ∀ i, HardRT mask o ((rTailFam t).term i) := by
  induction t with
  | zero => exact fun e => e.elim
  | series w => exact fun x => ht x.1 _ (List.get_mem _ _)
  | rotate gs t ih =>
    rintro ⟨i, m, q⟩
    exact hardRT_scale (hl_layer ht.1 (fun u hu => by
      rw [List.mem_singleton] at hu
      subst hu
      exact ih ht.2 i) m _ (List.get_mem _ _))
  | add t u iht ihu =>
    rintro (i | i)
    · exact iht ht.1 i
    · exact ihu ht.2 i

/-- **Every ordinary term (regular list and tail family) has its visit in the hard sites.** -/
theorem ordFamR_hard {s : RState L} (h : SH mask o s) : ∀ i, HardRT mask o ((ordFamR s).term i) := by
  rintro (i | i)
  · exact h.2.1 _ (List.get_mem _ _)
  · exact tailFam_hard h.2.2 i

end Hard

end QULa
