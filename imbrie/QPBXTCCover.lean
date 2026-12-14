import imbrie.QPBXYRule
import imbrie.QUBxTree
import imbrie.QUTreeCover
import imbrie.QUTreeWord
import imbrie.QUBxGeo
import imbrie.QXFinal3

/-! # QPBXTCCover · NodeCover (C6): the leaves below a keyed node cover the node's declared sites

Task C6 of `BX_workorder5_termsC.md`. Log: `imbrie/QP_TCCOVER_log.md`.

The statement `QPBXTC.NodeCoverStmt` (a node of the root's tree with key `(c, m, iv)`: the root cells of
the leaves below it are the root cells of `iv`) is NOT a corollary of `QUTreeCover.cover_run` and
`QUTreeWord.prin_run`: those talk about the root of a tree against the booking, while the statement is
about EVERY keyed node (words nested in the seed and the colleagues), with the creation interval `iv`
(sites of the word's booking at its creation).  The proof is the same run induction as `cGood_run`,
with the node-level invariant

* `NT Q t`: at every word node of `t`, the leaf sites below it lie in its `iv` and every site of `iv`
  shares its `Q`-cell with a leaf site below it (`Cv`);
* for pending records the spine of seeds is relaxed (`NR Q J t`): a site of `iv` shares its cell with a
  leaf site or with a site of the origin interval `J = I_o`, and each spine node has a leaf site in `J`;
  at release (S6'), `J` lies in one cell and `NR` becomes `NT`;
* `lsites t ⊆ sitesN book` for every tree (so the new word's leaf sites lie in its booking).

The unit box is needed for the run invariants `(J2)`, `(P2)` (`QPFacts.run_inv`); the frozen statement
quantifies over all `ω`.  See `NodeCoverUStmt` and `nodeCoverU_F3`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QUBxTree QUTreeCover QUTreeWord

namespace QPBXTCCover

variable {L : ℕ}

/-! ## 1. Same cell -/

/-- Two sites (as naturals) lie in one cell of `Q`. -/
def SC (Q : Partition L) (x y : ℕ) : Prop :=
  ∃ (hx : x < L) (hy : y < L), Q.cellOf ⟨x, hx⟩ = Q.cellOf ⟨y, hy⟩

theorem SC.trans {Q : Partition L} {x y z : ℕ} (h : SC Q x y) (h' : SC Q y z) : SC Q x z := by
  obtain ⟨hx, hy, he⟩ := h
  obtain ⟨hy', hz, he'⟩ := h'
  exact ⟨hx, hz, he.trans he'⟩

theorem SC.mono {P Q : Partition L} (hR : P.Refines Q) {x y : ℕ} (h : SC P x y) : SC Q x y := by
  obtain ⟨hx, hy, he⟩ := h
  refine ⟨hx, hy, ?_⟩
  obtain ⟨c', hc'⟩ := hR (P.cellOf ⟨x, hx⟩)
  have h1 := hc' (P.mem_cellOf ⟨x, hx⟩)
  have h2 : (⟨y, hy⟩ : Fin L) ∈ P.cell (P.cellOf ⟨x, hx⟩) := by
    rw [he]; exact P.mem_cellOf _
  rw [Q.cellOf_eq h1, Q.cellOf_eq (hc' h2)]

theorem SC.of_cell {Q : Partition L} {c : Fin Q.n} {z y : Fin L} (hz : z ∈ Q.cell c)
    (hy : y ∈ Q.cell c) : SC Q z.val y.val :=
  ⟨z.2, y.2, by rw [Q.cellOf_eq hz]; exact (Q.cellOf_eq hy).symm⟩

theorem rootCell_eq_of_SC {X : State L} {x y : ℕ} (h : SC X.part x y) :
    QUY1Tree.rootCell X x = QUY1Tree.rootCell X y := by
  obtain ⟨hx, hy, he⟩ := h
  unfold QUY1Tree.rootCell
  simp only [hx, hy, dite_true, he]

/-- A node's interval is covered by its leaf sites (up to cells). -/
def Cv (Q : Partition L) (iv S : Finset ℕ) : Prop :=
  S ⊆ iv ∧ ∀ x ∈ iv, ∃ y ∈ S, SC Q x y

/-- The relaxed form (pending spine): or in a cell of the origin `J`. -/
def CvJ (Q : Partition L) (J : Finset (Fin L)) (iv S : Finset ℕ) : Prop :=
  S ⊆ iv ∧ ∀ x ∈ iv, (∃ y ∈ S, SC Q x y) ∨ ∃ w ∈ J, SC Q x w.val

theorem Cv.mono {P Q : Partition L} (hR : P.Refines Q) {iv S : Finset ℕ} (h : Cv P iv S) :
    Cv Q iv S :=
  ⟨h.1, fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h.2 x hx
    exact ⟨y, hy, hxy.mono hR⟩⟩

theorem CvJ.mono {P Q : Partition L} (hR : P.Refines Q) {J : Finset (Fin L)} {iv S : Finset ℕ}
    (h : CvJ P J iv S) : CvJ Q J iv S :=
  ⟨h.1, fun x hx => by
    rcases h.2 x hx with ⟨y, hy, hxy⟩ | ⟨w, hw, hxw⟩
    · exact Or.inl ⟨y, hy, hxy.mono hR⟩
    · exact Or.inr ⟨w, hw, hxw.mono hR⟩⟩

theorem cv_sitesN {X : State L} {B : Finset (Fin X.part.n)} {S : Finset ℕ}
    (hS : S ⊆ sitesN X B) (hH : ∀ c ∈ B, Hit X.part S c) : Cv X.part (sitesN X B) S := by
  refine ⟨hS, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy, hyS⟩ := hH _ ((X.part.mem_phys).1 hz)
  exact ⟨y, hyS, SC.of_cell (X.part.mem_cellOf z) hy⟩

theorem cvJ_sitesN {X : State L} {B : Finset (Fin X.part.n)} {S : Finset ℕ} {J : Finset (Fin L)}
    (hS : S ⊆ sitesN X B)
    (hH : ∀ c ∈ B, Hit X.part S c ∨ (X.part.cell c ∩ J).Nonempty) :
    CvJ X.part J (sitesN X B) S := by
  refine ⟨hS, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  rcases hH _ ((X.part.mem_phys).1 hz) with ⟨y, hy, hyS⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨y, hyS, SC.of_cell (X.part.mem_cellOf z) hy⟩
  · rw [Finset.mem_inter] at hw
    exact Or.inr ⟨w, hw.2, SC.of_cell (X.part.mem_cellOf z) hw.1⟩

/-! ## 2. The tree invariants -/

/-- **Node cover at every word node.** -/
def NT (Q : Partition L) : AT → Prop
  | .leaf .. => True
  | .word _ _ iv _ s g => Cv Q iv (lsites s ∪ lsites g) ∧ NT Q s ∧ NT Q g
  | .gnil => True
  | .gcons _ _ _ p cs r => NT Q p ∧ NT Q cs ∧ NT Q r
  | .cnil => True
  | .ccons y r => NT Q y ∧ NT Q r
  | .split _ y => NT Q y

/-- **The relaxed form along the spine of a pending tree.** -/
def NR (Q : Partition L) (J : Finset (Fin L)) : AT → Prop
  | .leaf .. => True
  | .word _ _ iv _ s g => CvJ Q J iv (lsites s ∪ lsites g) ∧
      (∃ y ∈ J, (y : ℕ) ∈ lsites s ∪ lsites g) ∧ (NT Q s ∨ NR Q J s) ∧ NT Q g
  | .gnil => True
  | .gcons _ _ _ p cs r => NT Q p ∧ NT Q cs ∧ NT Q r
  | .cnil => True
  | .ccons y r => NT Q y ∧ NT Q r
  | .split _ y => NT Q y

theorem NT.mono {P Q : Partition L} (hR : P.Refines Q) : ∀ t : AT, NT P t → NT Q t
  | .leaf .., _ => trivial
  | .word _ _ _ _ s g, ⟨h1, h2, h3⟩ => ⟨h1.mono hR, NT.mono hR s h2, NT.mono hR g h3⟩
  | .gnil, _ => trivial
  | .gcons _ _ _ p cs r, ⟨h1, h2, h3⟩ =>
      ⟨NT.mono hR p h1, NT.mono hR cs h2, NT.mono hR r h3⟩
  | .cnil, _ => trivial
  | .ccons y r, ⟨h1, h2⟩ => ⟨NT.mono hR y h1, NT.mono hR r h2⟩
  | .split _ y, h => NT.mono hR y h

theorem NR.mono {P Q : Partition L} (hR : P.Refines Q) {J : Finset (Fin L)} :
    ∀ t : AT, NR P J t → NR Q J t
  | .leaf .., _ => trivial
  | .word _ _ _ _ s g, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.mono hR, h2, h3.imp (NT.mono hR s) (NR.mono hR s), NT.mono hR g h4⟩
  | .gnil, _ => trivial
  | .gcons _ _ _ p cs r, ⟨h1, h2, h3⟩ =>
      ⟨NT.mono hR p h1, NT.mono hR cs h2, NT.mono hR r h3⟩
  | .cnil, _ => trivial
  | .ccons y r, ⟨h1, h2⟩ => ⟨NT.mono hR y h1, NT.mono hR r h2⟩
  | .split _ y, h => NT.mono hR y h

/-- **Release**: once `J` lies in one cell, the relaxed form is the full one. -/
theorem NR.toNT {Q : Partition L} {J : Finset (Fin L)} {c' : Fin Q.n} (hI : J ⊆ Q.cell c') :
    ∀ t : AT, NR Q J t → NT Q t
  | .leaf .., _ => trivial
  | .word _ _ _ _ s g, ⟨h1, ⟨y, hyJ, hy⟩, h3, h4⟩ => by
      refine ⟨⟨h1.1, fun x hx => ?_⟩, ?_, h4⟩
      · rcases h1.2 x hx with h | ⟨w, hw, hxw⟩
        · exact h
        · exact ⟨y, hy, hxw.trans (SC.of_cell (hI hw) (hI hyJ))⟩
      · rcases h3 with h | h
        · exact h
        · exact NR.toNT hI s h
  | .gnil, _ => trivial
  | .gcons _ _ _ _ _ _, h => h
  | .cnil, _ => trivial
  | .ccons _ _, h => h
  | .split _ _, h => h

/-! ## 3. Positions: children, `lsites`, `NT` -/

theorem lsites_child {t c : AT} {i : ℕ} (hc : QUY1Tree.child t i = some c) :
    lsites c ⊆ lsites t := by
  cases t with
  | leaf _ _ _ _ => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | word _ _ _ _ s g =>
    rcases i with _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_left
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_right
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | gnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | gcons _ _ _ p cs r =>
    rcases i with _ | _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_left.trans Finset.subset_union_left
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_right.trans Finset.subset_union_left
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_right
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | cnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | ccons y r =>
    rcases i with _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_left
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact Finset.subset_union_right
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | split _ y =>
    rcases i with _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc
      exact fun _ hx => hx
    · simp only [QUY1Tree.child, reduceCtorEq] at hc

theorem lsites_sub : ∀ (l : List ℕ) (t z : AT), QUY1Tree.sub t l = some z → lsites z ⊆ lsites t
  | [], t, z, h => by
    have : t = z := Option.some.inj h
    subst this; exact fun _ hx => hx
  | i :: l, t, z, h => by
    rw [QUY1Tree.sub_cons] at h
    cases hc : QUY1Tree.child t i with
    | none => simp only [hc, Option.bind_none, reduceCtorEq] at h
    | some c =>
      rw [hc] at h
      exact (lsites_sub l c z h).trans (lsites_child hc)

theorem NT.child {Q : Partition L} {t c : AT} {i : ℕ} (h : NT Q t)
    (hc : QUY1Tree.child t i = some c) : NT Q c := by
  cases t with
  | leaf _ _ _ _ => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | word _ _ _ _ s g =>
    simp only [NT] at h
    rcases i with _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.2.1
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.2.2
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | gnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | gcons _ _ _ p cs r =>
    simp only [NT] at h
    rcases i with _ | _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.1
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.2.1
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.2.2
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | cnil => simp only [QUY1Tree.child, reduceCtorEq] at hc
  | ccons y r =>
    simp only [NT] at h
    rcases i with _ | _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.1
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h.2
    · simp only [QUY1Tree.child, reduceCtorEq] at hc
  | split _ y =>
    simp only [NT] at h
    rcases i with _ | i
    · simp only [QUY1Tree.child, Option.some.injEq] at hc; subst hc; exact h
    · simp only [QUY1Tree.child, reduceCtorEq] at hc

theorem NT.sub {Q : Partition L} : ∀ (p : List ℕ) (t y : AT), NT Q t →
    QUY1Tree.sub t p = some y → NT Q y
  | [], t, y, h, hs => by
    have : t = y := Option.some.inj hs
    subst this; exact h
  | i :: p, t, y, h, hs => by
    rw [QUY1Tree.sub_cons] at hs
    cases hc : QUY1Tree.child t i with
    | none => simp only [hc, Option.bind_none, reduceCtorEq] at hs
    | some c =>
      rw [hc] at hs
      exact NT.sub p c y (h.child hc) hs

theorem leafIv_sub (t : AT) (l : List ℕ) : ∀ x ∈ QUY1Tree.leafIv t l, x ∈ lsites t := by
  intro x hx
  rcases hs : QUY1Tree.sub t l with _ | z
  · simp [QUY1Tree.leafIv, hs] at hx
  · cases z with
    | leaf k m c iv =>
      simp [QUY1Tree.leafIv, hs] at hx
      exact lsites_sub l t _ hs (by simpa [lsites] using hx)
    | _ => all_goals simp [QUY1Tree.leafIv, hs] at hx

/-- The root cells of the leaves below a node are the cells of the node's leaf sites. -/
theorem below_cells (t : AT) (p : List ℕ) (y : AT) (hy : QUY1Tree.sub t p = some y)
    (ρ : ℕ → ℕ) :
    (QUY1Tree.below t p).biUnion (QUY1Tree.leafCells t ρ) = (lsites y).image ρ := by
  have hiv : ∀ l', QUY1Tree.leafIv t (p ++ l') = QUY1Tree.leafIv y l' := by
    intro l'; simp only [QUY1Tree.leafIv, QUY1Tree.sub_append, hy, Option.bind_some]
  ext z
  simp only [Finset.mem_biUnion, QUY1Tree.leafCells, Finset.mem_image, QUY1Tree.below,
    Finset.mem_filter]
  constructor
  · rintro ⟨l, ⟨hl, ⟨l', rfl⟩⟩, x, hx, rfl⟩
    rw [hiv] at hx
    exact ⟨x, leafIv_sub y l' x hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l', hl', hxl⟩ := lsites_lpos y x hx
    refine ⟨p ++ l', ⟨?_, List.prefix_append _ _⟩, x, ?_, rfl⟩
    · rw [QUY1Tree.mem_lpos] at hl' ⊢
      obtain ⟨z, hz, hl⟩ := hl'
      exact ⟨z, by rw [QUY1Tree.sub_append, hy]; exact hz, hl⟩
    · rw [hiv]; exact hxl

/-- **NodeCover from `NT`.** -/
theorem nodeCover_of_NT {X : State L} {t : AT} (h : NT X.part t) {p : List ℕ} {y : AT}
    {c ms : ℕ} {iv : Finset ℕ} (hy : QUY1Tree.sub t p = some y)
    (hk : QPBXY.atKey y = some (c, ms, iv)) :
    (QUY1Tree.below t p).biUnion (QUY1Tree.leafCells t (QUY1Tree.rootCell X)) =
      iv.image (QUY1Tree.rootCell X) := by
  rw [below_cells t p y hy]
  have hN := NT.sub p t y h hy
  cases y with
  | leaf k m c' iv' =>
    simp only [QPBXY.atKey, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, -, rfl⟩ := hk
    rfl
  | word c' sk iv' x s g =>
    simp only [QPBXY.atKey, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, -, rfl⟩ := hk
    have hc : Cv X.part iv' (lsites s ∪ lsites g) := hN.1
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hc.1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := hc.2 x hx
      exact ⟨y, hy, (rootCell_eq_of_SC hxy).symm⟩
  | gnil => simp only [QPBXY.atKey, reduceCtorEq] at hk
  | gcons _ _ _ _ _ _ => simp only [QPBXY.atKey, reduceCtorEq] at hk
  | cnil => simp only [QPBXY.atKey, reduceCtorEq] at hk
  | ccons _ _ => simp only [QPBXY.atKey, reduceCtorEq] at hk
  | split _ _ => simp only [QPBXY.atKey, reduceCtorEq] at hk

/-! ## 4. The run invariant -/

/-- **The invariant of the trees of a state.** -/
structure NGood {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, lsites (T.ord i) ⊆ sitesN Y.st (Y.st.ord.entry i).book ∧ NT Y.st.part (T.ord i)
  pend : ∀ q, lsites (T.pend q) ⊆ sitesN Y.st (Y.st.pend.entry q).base ∧
    NR Y.st.part (Y.ori q).I (T.pend q)
  atom : ∀ j, lsites (T.atom j) ⊆ sitesN Y.st (Y.st.atom j).book ∧ NT Y.st.part (T.atom j)

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

theorem cChain_ng {W : Finset ℕ} : ∀ l : List AT,
    (∀ y ∈ l, lsites y ⊆ W ∧ NT Y.st.part y) → lsites (cChain l) ⊆ W ∧ NT Y.st.part (cChain l)
  | [], _ => ⟨by simp [cChain, lsites], trivial⟩
  | y :: ys, h => by
    have h1 := h y (by simp)
    have h2 := cChain_ng ys fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨Finset.union_subset h1.1 h2.1, h1.2, h2.2⟩

theorem gChain_ng {W : Finset ℕ} : ∀ l : List Gen,
    (∀ g ∈ l, lsites g.pr ⊆ W ∧ lsites g.cs ⊆ W ∧ NT Y.st.part g.pr ∧ NT Y.st.part g.cs) →
    lsites (gChain l) ⊆ W ∧ NT Y.st.part (gChain l)
  | [], _ => ⟨by simp [gChain, lsites], trivial⟩
  | g :: gs, h => by
    have h1 := h g (by simp)
    have h2 := gChain_ng gs fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨Finset.union_subset (Finset.union_subset h1.1 h1.2.1) h2.1, h1.2.2.1, h1.2.2.2, h2.2⟩

theorem gen_ng (h : NGood T) (a : Weak.AccIx P Y.st) {W : Finset ℕ}
    (hW : sitesN Y.st (Weak.tBook Y.st a.1.1 a.1.2) ⊆ W) :
    lsites (genOf P T a).pr ⊆ W ∧ lsites (genOf P T a).cs ⊆ W ∧
      NT Y.st.part (genOf P T a).pr ∧ NT Y.st.part (genOf P T a).cs := by
  have hpr : lsites (genOf P T a).pr ⊆ W ∧ NT Y.st.part (genOf P T a).pr := by
    simp only [genOf, prinT]
    split_ifs
    · exact ⟨(QUBxGeo.sitesN_mono (QUTreeWord.book_sub_tBook _ _ _)).trans hW, trivial⟩
    · exact ⟨(h.ord _).1.trans ((QUBxGeo.sitesN_mono (QUTreeWord.book_sub_tBook _ _ _)).trans hW),
        (h.ord _).2⟩
  have hcs : lsites (genOf P T a).cs ⊆ W ∧ NT Y.st.part (genOf P T a).cs := by
    simp only [genOf]
    refine cChain_ng _ fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact ⟨(h.atom j).1.trans ((QUBxGeo.sitesN_mono (QUTreeWord.conn_sub_tBook _ _ _ hj)).trans hW),
      (h.atom j).2⟩
  exact ⟨hpr.1, hcs.1, hpr.2, hcs.2⟩

theorem gens_ng (h : NGood T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) {W : Finset ℕ}
    (hW : ∀ k, sitesN Y.st (Weak.tBook Y.st (w k).1.1 (w k).1.2) ⊆ W) :
    lsites (gensOf P T w) ⊆ W ∧ NT Y.st.part (gensOf P T w) := by
  apply gChain_ng
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
  exact gen_ng P T h (w k) (hW k)

theorem seed_ng (h : NGood T) (s : Weak.Seed P Y.st) :
    lsites (seedT P T s) ⊆ sitesN Y.st (Weak.sBook P Y.st s) ∧ NT Y.st.part (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact ⟨fun _ hx => hx, trivial⟩
  · exact ⟨(h.ord i).1.trans (QUBxGeo.sitesN_mono (book_sub_base _ _)), (h.ord i).2⟩

/-- The pieces of a word node. -/
theorem word_parts (h : NGood T) (w : Weak.Word P Y.st) :
    lsites (seedT P T w.2.1.1) ⊆ sitesN Y.st (Weak.wBook P Y.st w) ∧
    lsites (gensOf P T w.2.1.2) ⊆ sitesN Y.st (Weak.wBook P Y.st w) ∧
    NT Y.st.part (seedT P T w.2.1.1) ∧ NT Y.st.part (gensOf P T w.2.1.2) := by
  have hs := seed_ng P T h w.2.1.1
  have hg := gens_ng P T h w.2.1.2 (QUBxGeo.tBook_sub_wBook P w)
  exact ⟨hs.1.trans (QUBxGeo.sitesN_mono Finset.subset_union_left), hg.1, hs.2, hg.2⟩

theorem word_ng (h : NGood T) (hC : CGood T) (w : OWord P Y.st) :
    lsites (wordT P T w.1) ⊆ sitesN Y.st (Weak.wBook P Y.st w.1) ∧
      NT Y.st.part (wordT P T w.1) := by
  obtain ⟨h1, h2, h3, h4⟩ := word_parts P T h w.1
  have hl : lsites (wordT P T w.1) ⊆ sitesN Y.st (Weak.wBook P Y.st w.1) :=
    Finset.union_subset h1 h2
  exact ⟨hl, cv_sitesN hl (word_hit P T hC w), h3, h4⟩

theorem rword_ng (hJ : J2 Y.st) (h : NGood T) (hC : CGood T) (w : RWord P Y.st) :
    lsites (wordT P T w.1) ⊆ sitesN Y.st (Weak.wBook P Y.st w.1) ∧
      NR Y.st.part (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)) (wordT P T w.1) := by
  obtain ⟨h1, h2, h3, h4⟩ := word_parts P T h w.1
  have hl : lsites (wordT P T w.1) ⊆ sitesN Y.st (Weak.wBook P Y.st w.1) :=
    Finset.union_subset h1 h2
  have hr := rword_hit P T hJ hC w
  exact ⟨hl, cvJ_sitesN hl hr.1, hr.2, Or.inl h3, h4⟩

theorem nGood_pass (hJ : J2 Y.st) (hC : CGood T) (h : NGood T) : NGood (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact word_ng P T h hC w
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact ⟨fun _ hx => hx, trivial⟩
    · exact rword_ng P T hJ h hC w
    · -- the word seeded by an old pending record
      have hg := gens_ng P T h w.shells
        (shell_sub_ext P w.shells (Y.st.pend.entry w.seed).base)
      have hs := h.pend w.seed
      have hl : lsites (qwordT P T w) ⊆ sitesN Y.st w.ext :=
        Finset.union_subset (hs.1.trans (QUBxGeo.sitesN_mono Finset.subset_union_left)) hg.1
      refine ⟨hl, cvJ_sitesN hl (fun c hc => ?_), ?_, Or.inr hs.2, hg.2⟩
      · rcases Finset.mem_union.1 hc with hc | hc
        · rcases (hC.pend w.seed).1 c hc with h1 | h1
          · exact Or.inl (Hit.mono Finset.subset_union_left h1)
          · exact Or.inr h1
        · exact Or.inl (Hit.mono Finset.subset_union_right (gensU_hit P T hC _ c hc))
      · obtain ⟨y, hy, hyS⟩ := (hC.pend w.seed).2
        exact ⟨y, hy, Finset.mem_union_left _ hyS⟩
    · -- the word of a zero residual
      have hg := gens_ng P T h z.shells (shell_sub_ext P z.shells (Weak.base Y.st z.seed))
      have hl : lsites (zwordT P T z) ⊆ sitesN Y.st z.ext :=
        Finset.union_subset (QUBxGeo.sitesN_mono Finset.subset_union_left) hg.1
      refine ⟨hl, cvJ_sitesN hl (fun c hc => ?_), ?_, Or.inl trivial, hg.2⟩
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact Or.inr (meets_phys _ hc)
        · exact Or.inl (Hit.mono Finset.subset_union_right (gensU_hit P T hC _ c hc))
      · obtain ⟨y, hy, hyS⟩ := base_site hJ z.seed
        exact ⟨y, hy, Finset.mem_union_left _ hyS⟩
  atom := by
    rintro (j | i)
    · exact h.atom j
    · exact h.ord i.1

end Pass

/-! ## 5. The step, the start, the run -/

theorem nGood_step {P : Params} {Z : GState L} (g : GData Z) (hg : IsGated P g) {T : Trees Z}
    (h : NGood T) : NGood (stepTrees g T) where
  ord := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (i | q)
    · exact ⟨(h.ord i).1.trans (sitesN_rebook g _), (h.ord i).2.mono hR _⟩
    · obtain ⟨c', hc'⟩ := hg.retCell _ (hg.rel q.1 q.2.2).1
      exact ⟨(h.pend q.1).1.trans (sitesN_rebook g _),
        NR.toNT hc' _ (NR.mono hR _ (h.pend q.1).2)⟩
  pend q := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    show lsites (T.pend q.1) ⊆ sitesN g.out.st (Z.st.part.rebook g.part (Z.st.pend.entry q.1).base) ∧
      NR g.out.st.part (g.geo'.origin (g.omap (Z.orig q.1))).I (T.pend q.1)
    rw [hg.origin']
    exact ⟨(h.pend q.1).1.trans (sitesN_rebook g _), NR.mono hR _ (h.pend q.1).2⟩
  atom := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (j | τ)
    · exact ⟨(h.atom j.1).1.trans (sitesN_rebook g _), (h.atom j.1).2.mono hR _⟩
    · refine ⟨?_, trivial⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact QUBxGeo.mem_sitesN (g.out.st.part.cell_subset_phys (Finset.mem_singleton_self _) hi)

theorem nGood_start (Y0 : GState L) : NGood (startTrees Y0) where
  ord _ := ⟨fun _ hx => hx, trivial⟩
  pend _ := ⟨fun _ hx => hx, trivial⟩
  atom _ := ⟨fun _ hx => hx, trivial⟩

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The node invariant along the rule's (ZN) run**, given (J2) before every pass and (P2) at the
start. -/
theorem nGood_run (hmono : StrictMono P.a) (h2 : PX.PW.P2 Y0)
    (hJ : ∀ j, J2 (runStW P par D gate Y0 R0 j).1.st) :
    ∀ j, NGood (runTreesW P par D gate Y0 R0 j)
  | 0 => nGood_start Y0
  | j + 1 => nGood_step _ (safeZ_isGated P par D gate hmono _ _)
      (nGood_pass P _ (hJ j) (cGood_run P par D gate Y0 R0 hmono h2 hJ j) (nGood_run hmono h2 hJ j))

end Run

/-- The body of `NodeCoverStmt` at one sample. -/
def NodeCoverAt (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) : Prop :=
  ∀ (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx) (p : List ℕ) (y : AT) (c ms : ℕ)
    (iv : Finset ℕ),
    QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y → QPBXY.atKey y = some (c, ms, iv) →
      (QUY1Tree.below (QPBXY.rootT F γ L ω j i) p).biUnion
          (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i)
            (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))) =
        iv.image (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))

/-- `NodeCover` restricted to the unit box (where the run invariants are available). -/
def NodeCoverUStmt (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → NodeCoverAt F γ L ω

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The node invariant along upstream's canonical run** (`FC.LegalRunHyp`, unit box). -/
theorem nGood_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : NGood (runTrees F γ ω L j) :=
  nGood_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (SH.withRq_valid F.bp h.valid).a_mono
    (QPFacts.run_inv h hω L 0).1.pend.p2 (fun j' => (QPFacts.run_inv h hω L j').1.wf.j2) j

/-- **`NodeCover` on the unit box**, for every family with a legal run. -/
theorem nodeCover_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) :
    NodeCoverUStmt F γ :=
  fun L _ hω j i _ _ _ _ _ hy hk =>
    nodeCover_of_NT ((nGood_runTrees h hω L j).ord i).2 hy hk

end Canon

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **NodeCover at `F3` on the unit box.** -/
theorem nodeCoverU_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    NodeCoverUStmt (QXFinal3.F3 P q) γ :=
  nodeCover_of_legal (QXFinal.legal_X P.densityBound hγ)

end F3

end QPBXTCCover

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPBXTCCover
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem nodeCoverU_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    NodeCoverUStmt (QXFinal3.F3g Crec P q) γ :=
  nodeCover_of_legal (QXFinal.legal_X P.densityBound hγ)

end QPBXTCCover
