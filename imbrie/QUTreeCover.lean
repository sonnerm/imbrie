import imbrie.QUTreeLeaf
import imbrie.QUTreeWord
import imbrie.QUY1Defect
import imbrie.QUBxTree

/-! # QUTreeCover · the leaves of an ordinary record's tree cover its booking (root cover)

Round QA against upstream (2026-12-07), task TREE. Log: `imbrie/QU_TREE_log.md` §3.

**Target.** The second half of `QUY1Iface.TreeHyp`, `QUY1Defect.RootCover` (CP2-B §1.1, CP-P3): every
cell of the principal's current booking contains a site of some leaf of its tree.

**Proved** (`cGood_run`, `cGood_runTrees`, `cover_run`): along the rule's (ZN) run,
* for every ordinary record and every atom, every cell of its booking contains a leaf site of its tree;
* for every pending record `q` with origin interval `I_o`, every cell of its extent contains a leaf site
  or meets `I_o`, and `I_o` contains a leaf site.
The second clause is the retirement geometry of the paper: the extent of an `R`-word with a long seed
is `B_g ∪ ⋃ Σ_t`, two layers wider than the seed's tree covers (`QU_Y1_log.md` §0 item 3), but
`B_g ⊆ I_{o_g}`; at release the origin is retired, `I_o` lies in one new cell (S6′), and that cell
contains a leaf site. Through a step the partition coarsens (S1), so the cover passes to the
rebooked booking (`hit_rebook`).

Hypotheses of the run version: (J2) before every pass (bookings are nonempty), (P2) at the start
(origin intervals nonempty, inside the extent); every step of `runStW` is gated. On the canonical run:
`FC.LegalRunHyp` and the unit box (`QPFacts.run_inv`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QUBxTree

namespace QUTreeCover

/-- **The leaf sites of a tree.** -/
def lsites : AT → Finset ℕ
  | .leaf _ _ _ iv => iv
  | .word _ _ _ _ s g => lsites s ∪ lsites g
  | .gnil => ∅
  | .gcons _ _ _ p cs r => lsites p ∪ lsites cs ∪ lsites r
  | .cnil => ∅
  | .ccons y r => lsites y ∪ lsites r
  | .split _ y => lsites y

/-- A leaf site lies in the interval of a leaf position of `QUY1Tree`. -/
theorem lsites_lpos : ∀ t : AT, ∀ x ∈ lsites t,
    ∃ l ∈ QUY1Tree.lpos t, x ∈ QUY1Tree.leafIv t l
  | .leaf k m c iv, x, hx => ⟨[], by simp [QUY1Tree.lpos], hx⟩
  | .word c sk iv y s g, x, hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨l, hl, hxl⟩ := lsites_lpos s x hx
      refine ⟨0 :: l, ?_, ?_⟩
      · rw [QUY1Tree.lpos]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)
      · rw [QUY1Tree.leafIv_cons (t := .word c sk iv y s g) (c := s) (i := 0) rfl]; exact hxl
    · obtain ⟨l, hl, hxl⟩ := lsites_lpos g x hx
      refine ⟨1 :: l, ?_, ?_⟩
      · rw [QUY1Tree.lpos]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
      · rw [QUY1Tree.leafIv_cons (t := .word c sk iv y s g) (c := g) (i := 1) rfl]; exact hxl
  | .gnil, x, hx => by simp [lsites] at hx
  | .gcons d iv y p cs r, x, hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨l, hl, hxl⟩ := lsites_lpos p x hx
        refine ⟨0 :: l, ?_, ?_⟩
        · rw [QUY1Tree.lpos]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
        · rw [QUY1Tree.leafIv_cons (t := .gcons d iv y p cs r) (c := p) (i := 0) rfl]; exact hxl
      · obtain ⟨l, hl, hxl⟩ := lsites_lpos cs x hx
        refine ⟨1 :: l, ?_, ?_⟩
        · rw [QUY1Tree.lpos]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))
        · rw [QUY1Tree.leafIv_cons (t := .gcons d iv y p cs r) (c := cs) (i := 1) rfl]; exact hxl
    · obtain ⟨l, hl, hxl⟩ := lsites_lpos r x hx
      refine ⟨2 :: l, ?_, ?_⟩
      · rw [QUY1Tree.lpos]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
      · rw [QUY1Tree.leafIv_cons (t := .gcons d iv y p cs r) (c := r) (i := 2) rfl]; exact hxl
  | .cnil, x, hx => by simp [lsites] at hx
  | .ccons y r, x, hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨l, hl, hxl⟩ := lsites_lpos y x hx
      refine ⟨0 :: l, ?_, ?_⟩
      · rw [QUY1Tree.lpos]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)
      · rw [QUY1Tree.leafIv_cons (t := .ccons y r) (c := y) (i := 0) rfl]; exact hxl
    · obtain ⟨l, hl, hxl⟩ := lsites_lpos r x hx
      refine ⟨1 :: l, ?_, ?_⟩
      · rw [QUY1Tree.lpos]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
      · rw [QUY1Tree.leafIv_cons (t := .ccons y r) (c := r) (i := 1) rfl]; exact hxl
  | .split b y, x, hx => by
    obtain ⟨l, hl, hxl⟩ := lsites_lpos y x hx
    refine ⟨0 :: l, ?_, ?_⟩
    · rw [QUY1Tree.lpos]
      exact Finset.mem_image_of_mem _ hl
    · rw [QUY1Tree.leafIv_cons (t := .split b y) (c := y) (i := 0) rfl]; exact hxl

theorem lsites_gChain {g : Gen} {l : List Gen} (hg : g ∈ l) :
    lsites g.pr ∪ lsites g.cs ⊆ lsites (gChain l) := by
  induction l with
  | nil => simp at hg
  | cons x xs ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Finset.subset_union_left
    · exact (ih hg).trans Finset.subset_union_right

theorem lsites_cChain {y : AT} {l : List AT} (hy : y ∈ l) : lsites y ⊆ lsites (cChain l) := by
  induction l with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Finset.subset_union_left
    · exact (ih hy).trans Finset.subset_union_right

/-- A member of a union of a list of finsets lies in one of them. -/
theorem mem_foldr_union {α : Type*} [DecidableEq α] {a : α} :
    ∀ l : List (Finset α), a ∈ l.foldr (· ∪ ·) ∅ → ∃ s ∈ l, a ∈ s
  | [], h => by simp at h
  | x :: xs, h => by
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨s, hs, has⟩ := mem_foldr_union xs h
      exact ⟨s, List.mem_cons_of_mem _ hs, has⟩

/-! ## Hitting cells -/

variable {L : ℕ}

/-- **`S` has a site in the cell `c`.** -/
def Hit (Q : Partition L) (S : Finset ℕ) (c : Fin Q.n) : Prop := ∃ y ∈ Q.cell c, (y : ℕ) ∈ S

theorem Hit.mono {Q : Partition L} {S S' : Finset ℕ} (h : S ⊆ S') {c : Fin Q.n}
    (hc : Hit Q S c) : Hit Q S' c := by
  obtain ⟨y, hy, hyS⟩ := hc
  exact ⟨y, hy, h hyS⟩

/-- The sites of a booking hit each of its cells. -/
theorem hit_sitesN (X : State L) (B : Finset (Fin X.part.n)) {c : Fin X.part.n} (hc : c ∈ B) :
    Hit X.part (sitesN X B) c := by
  obtain ⟨y, hy⟩ := X.part.cell_nonempty c
  exact ⟨y, hy, Finset.mem_image_of_mem _ (X.part.cell_subset_phys hc hy)⟩

/-- A cell of `B` meets `I(B)`. -/
theorem meets_phys (Q : Partition L) {B : Finset (Fin Q.n)} {c : Fin Q.n} (hc : c ∈ B) :
    (Q.cell c ∩ Q.phys B).Nonempty := by
  obtain ⟨y, hy⟩ := Q.cell_nonempty c
  exact ⟨y, Finset.mem_inter.2 ⟨hy, Q.cell_subset_phys hc hy⟩⟩

/-- **Coarsening**: the cells of a rebooked booking are hit if the old cells were. -/
theorem hit_rebook {P Q : Partition L} (hR : P.Refines Q) {B : Finset (Fin P.n)} {S : Finset ℕ}
    (hB : ∀ c ∈ B, Hit P S c) : ∀ c'' ∈ P.rebook Q B, Hit Q S c'' := by
  intro c'' hc''
  obtain ⟨c, hc, hsub⟩ := (P.mem_rebook_iff hR).1 hc''
  obtain ⟨y, hy, hyS⟩ := hB c hc
  exact ⟨y, hsub hy, hyS⟩

/-- **Coarsening**, with the origin alternative. -/
theorem hit_rebook_alt {P Q : Partition L} (hR : P.Refines Q) {B : Finset (Fin P.n)}
    {S : Finset ℕ} {I : Finset (Fin L)} (hB : ∀ c ∈ B, Hit P S c ∨ (P.cell c ∩ I).Nonempty) :
    ∀ c'' ∈ P.rebook Q B, Hit Q S c'' ∨ (Q.cell c'' ∩ I).Nonempty := by
  intro c'' hc''
  obtain ⟨c, hc, hsub⟩ := (P.mem_rebook_iff hR).1 hc''
  rcases hB c hc with ⟨y, hy, hyS⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨y, hsub hy, hyS⟩
  · rw [Finset.mem_inter] at hw
    exact Or.inr ⟨w, Finset.mem_inter.2 ⟨hsub hw.1, hw.2⟩⟩

/-- **Release**: once `I` lies in one cell `c'` and contains a site of `S`, every cell meeting `I` is
hit (it is `c'`). -/
theorem hit_of_meet {Q : Partition L} {I : Finset (Fin L)} {c' : Fin Q.n} (hI : I ⊆ Q.cell c')
    {S : Finset ℕ} (hS : ∃ y ∈ I, (y : ℕ) ∈ S) {c'' : Fin Q.n} (h : (Q.cell c'' ∩ I).Nonempty) :
    Hit Q S c'' := by
  obtain ⟨w, hw⟩ := h
  rw [Finset.mem_inter] at hw
  have e : c'' = c' := by rw [← Q.cellOf_eq hw.1, Q.cellOf_eq (hI hw.2)]
  subst e
  obtain ⟨y, hy, hyS⟩ := hS
  exact ⟨y, hI hy, hyS⟩

/-! ## The invariant -/

/-- **The cover invariant of the trees of a state.** -/
structure CGood {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, ∀ c ∈ (Y.st.ord.entry i).book, Hit Y.st.part (lsites (T.ord i)) c
  pend : ∀ q, (∀ c ∈ (Y.st.pend.entry q).base,
      Hit Y.st.part (lsites (T.pend q)) c ∨ (Y.st.part.cell c ∩ (Y.ori q).I).Nonempty) ∧
    ∃ y ∈ (Y.ori q).I, (y : ℕ) ∈ lsites (T.pend q)
  atom : ∀ j, ∀ c ∈ (Y.st.atom j).book, Hit Y.st.part (lsites (T.atom j)) c

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

theorem gen_hit (h : CGood T) (a : Weak.AccIx P Y.st) :
    ∀ c ∈ Weak.tBook Y.st a.1.1 a.1.2,
      Hit Y.st.part (lsites (genOf P T a).pr ∪ lsites (genOf P T a).cs) c := by
  intro c hc
  rcases Finset.mem_union.1 hc with hc | hc
  · refine Hit.mono Finset.subset_union_left ?_
    simp only [genOf, prinT]
    split_ifs
    · exact hit_sitesN Y.st _ hc
    · exact h.ord a.1.1 c hc
  · refine Hit.mono Finset.subset_union_right ?_
    obtain ⟨s, hs, hcs⟩ := mem_foldr_union _ hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    simp only [genOf]
    exact Hit.mono (lsites_cChain (List.mem_map_of_mem hj)) (h.atom j c hcs)

theorem gens_hit (h : CGood T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) (k : Fin m) :
    ∀ c ∈ Weak.tBook Y.st (w k).1.1 (w k).1.2, Hit Y.st.part (lsites (gensOf P T w)) c := by
  intro c hc
  refine Hit.mono ?_ (gen_hit P T h (w k) c hc)
  exact lsites_gChain (List.mem_map_of_mem (List.mem_ofFn.2 ⟨k, rfl⟩))

theorem gensU_hit (h : CGood T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    ∀ c ∈ Finset.univ.biUnion (fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2),
      Hit Y.st.part (lsites (gensOf P T w)) c := by
  intro c hc
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hc
  exact gens_hit P T h w k c hk

theorem seed_hit (h : CGood T) (s : Weak.Seed P Y.st) (hk : OrdKind s.1.2 = true) :
    ∀ c ∈ Weak.sBook P Y.st s, Hit Y.st.part (lsites (seedT P T s)) c := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact absurd hk (by simp [OrdKind])
  · exact absurd hk (by simp [OrdKind])

/-- The base of a selected record is nonempty (its booking is, by (J2)). -/
theorem base_nonempty (hJ : J2 Y.st) (i : Y.st.ord.idx) : (Weak.base Y.st i).Nonempty :=
  ((hJ.ord i).2.2.1).mono (QUTreeWord.book_sub_base _ _)

/-- `I(B_g)` contains a site of the leaf of `R_g` (a nonempty base). -/
theorem base_site (hJ : J2 Y.st) (i : Y.st.ord.idx) :
    ∃ y ∈ Y.st.part.phys (Weak.base Y.st i), (y : ℕ) ∈ sitesN Y.st (Weak.base Y.st i) := by
  obtain ⟨y, hy⟩ := Y.st.part.phys_nonempty (base_nonempty hJ i)
  exact ⟨y, hy, Finset.mem_image_of_mem _ hy⟩

theorem seed_site (hJ : J2 Y.st) (h : CGood T) (s : Weak.Seed P Y.st)
    (hk : ¬ OrdKind s.1.2 = true) :
    ∃ y ∈ Y.st.part.phys (Weak.base Y.st s.1.1), (y : ℕ) ∈ lsites (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact absurd rfl hk
  · exact absurd rfl hk
  · exact absurd rfl hk
  · exact base_site hJ i
  · obtain ⟨c0, hc0⟩ := (hJ.ord i).2.2.1
    obtain ⟨y, hy, hyS⟩ := h.ord i c0 hc0
    exact ⟨y, Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _)
      (Y.st.part.cell_subset_phys hc0 hy), hyS⟩

theorem word_hit (h : CGood T) (w : OWord P Y.st) :
    ∀ c ∈ Weak.wBook P Y.st w.1, Hit Y.st.part (lsites (wordT P T w.1)) c := by
  intro c hc
  rcases Finset.mem_union.1 hc with hc | hc
  · exact Hit.mono Finset.subset_union_left (seed_hit P T h _ w.2 c hc)
  · exact Hit.mono Finset.subset_union_right (gensU_hit P T h _ c hc)

theorem rword_hit (hJ : J2 Y.st) (h : CGood T) (w : RWord P Y.st) :
    (∀ c ∈ Weak.wBook P Y.st w.1, Hit Y.st.part (lsites (wordT P T w.1)) c ∨
      (Y.st.part.cell c ∩ Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)).Nonempty) ∧
    ∃ y ∈ Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1), (y : ℕ) ∈ lsites (wordT P T w.1) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    · right
      have hs : Weak.sBook P Y.st w.1.2.1.1 = Weak.base Y.st w.1.2.1.1.1.1 := by
        obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
        cases κ
        · exact absurd rfl hk
        · exact absurd rfl hk
        · exact absurd rfl hk
        · rfl
        · rfl
      rw [hs] at hc
      exact meets_phys _ hc
    · exact Or.inl (Hit.mono Finset.subset_union_right (gensU_hit P T h _ c hc))
  · obtain ⟨y, hy, hyS⟩ := seed_site P T hJ h _ w.2
    exact ⟨y, hy, Finset.mem_union_left _ hyS⟩

theorem cGood_pass (hJ : J2 Y.st) (h : CGood T) : CGood (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact word_hit P T h w
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact ⟨fun c hc => Or.inr (meets_phys _ hc), base_site hJ i.1⟩
    · exact rword_hit P T hJ h w
    · refine ⟨fun c hc => ?_, ?_⟩
      · rcases Finset.mem_union.1 hc with hc | hc
        · rcases (h.pend w.seed).1 c hc with h1 | h1
          · exact Or.inl (Hit.mono Finset.subset_union_left h1)
          · exact Or.inr h1
        · exact Or.inl (Hit.mono Finset.subset_union_right (gensU_hit P T h _ c hc))
      · obtain ⟨y, hy, hyS⟩ := (h.pend w.seed).2
        exact ⟨y, hy, Finset.mem_union_left _ hyS⟩
    · refine ⟨fun c hc => ?_, ?_⟩
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact Or.inr (meets_phys _ hc)
        · exact Or.inl (Hit.mono Finset.subset_union_right (gensU_hit P T h _ c hc))
      · obtain ⟨y, hy, hyS⟩ := base_site hJ z.seed
        exact ⟨y, hy, Finset.mem_union_left _ hyS⟩
  atom := by
    rintro (j | i)
    · exact h.atom j
    · exact h.ord i.1

end Pass

/-! ## The gated step, the start, the run -/

theorem cGood_step {P : Params} {Z : GState L} (g : GData Z) (hg : IsGated P g) {T : Trees Z}
    (h : CGood T) : CGood (stepTrees g T) where
  ord := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (i | q)
    · exact hit_rebook hR (h.ord i)
    · obtain ⟨c', hc'⟩ := hg.retCell _ (hg.rel q.1 q.2.2).1
      intro c'' hc''
      rcases hit_rebook_alt hR (h.pend q.1).1 c'' hc'' with h1 | h1
      · exact h1
      · exact hit_of_meet hc' (h.pend q.1).2 h1
  pend q := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    show (∀ c ∈ Z.st.part.rebook g.part (Z.st.pend.entry q.1).base,
        Hit g.part (lsites (T.pend q.1)) c ∨
          (g.part.cell c ∩ (g.geo'.origin (g.omap (Z.orig q.1))).I).Nonempty) ∧
      ∃ y ∈ (g.geo'.origin (g.omap (Z.orig q.1))).I, (y : ℕ) ∈ lsites (T.pend q.1)
    rw [hg.origin']
    exact ⟨hit_rebook_alt hR (h.pend q.1).1, (h.pend q.1).2⟩
  atom := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (j | τ)
    · exact hit_rebook hR (h.atom j.1)
    · intro c hc
      have hc' : c = g.tCell τ := Finset.mem_singleton.1 hc
      subst hc'
      obtain ⟨y, hy⟩ := g.part.cell_nonempty (g.tCell τ)
      exact ⟨y, hy, Finset.mem_image_of_mem _ hy⟩

theorem cGood_start (Y0 : GState L) (h2 : PX.PW.P2 Y0) : CGood (startTrees Y0) where
  ord i c hc := hit_sitesN Y0.st _ hc
  pend q := by
    refine ⟨fun c hc => Or.inl (hit_sitesN Y0.st _ hc), ?_⟩
    obtain ⟨y, hy⟩ := (h2.ival q).2
    exact ⟨y, hy, Finset.mem_image_of_mem _ (h2.sub q hy)⟩
  atom j c hc := hit_sitesN Y0.st _ hc

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The cover invariant along the rule's (ZN) run**, given (J2) before every pass and (P2) at the
start. -/
theorem cGood_run (hmono : StrictMono P.a) (h2 : PX.PW.P2 Y0)
    (hJ : ∀ j, J2 (runStW P par D gate Y0 R0 j).1.st) :
    ∀ j, CGood (runTreesW P par D gate Y0 R0 j)
  | 0 => cGood_start Y0 h2
  | j + 1 => cGood_step _ (safeZ_isGated P par D gate hmono _ _)
      (cGood_pass P _ (hJ j) (cGood_run hmono h2 hJ j))

end Run

/-- **The root cover from the invariant.** -/
theorem rootCover_of_hit {X : State L} {t : AT} {i : X.ord.idx}
    (h : ∀ c ∈ (X.ord.entry i).book, Hit X.part (lsites t) c) : QUY1Defect.RootCover X t i := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, hyS⟩ := h c hc
  obtain ⟨l, hl, hyl⟩ := lsites_lpos t _ hyS
  unfold QUY1Tree.rootCells
  rw [Finset.mem_biUnion]
  refine ⟨l, hl, ?_⟩
  unfold QUY1Tree.leafCells
  rw [Finset.mem_image]
  refine ⟨y, hyl, ?_⟩
  rw [QUTreeLeaf.rootCell_val, X.part.cellOf_eq hy]

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The cover invariant along upstream's canonical run** (`FC.LegalRunHyp`, unit box). -/
theorem cGood_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : CGood (runTrees F γ ω L j) :=
  cGood_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (SH.withRq_valid F.bp h.valid).a_mono
    (QPFacts.run_inv h hω L 0).1.pend.p2 (fun j' => (QPFacts.run_inv h hω L j').1.wf.j2) j

/-- **The second half of `TreeHyp`, closed**: at every state of the canonical run, the leaves of the
tree of every ordinary record cover its booking (`QUY1Defect.RootCover`). -/
theorem cover_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx) :
    QUY1Defect.RootCover (QPT2Cover.St F γ ω L j) ((runTrees F γ ω L j).ord i) i :=
  rootCover_of_hit ((cGood_runTrees h hω L j).ord i)

end Canon

end QUTreeCover
