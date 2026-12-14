import imbrie.QPBXTCLinkRun
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QPBXTCStopRule

/-! # QPBXTCLinkF3 · TREE-LINK at the corrected cut, reduced to the crowd-clause collisions (C5, Y8)

Round QA (2026-12-08), package **C5 TREE-LINK**; log `QP_TCLINK_log.md`, handoff `handoff_TCLINK.md`.

**What is proved.** For every family with a legal run (`FC.LegalRunHyp`) and NodeCover on the unit box,
in particular at `F3 P q` for **every** `q` and every `γ` in range, and for every `θ`:

* the root expression of every capped shell matches the root's actual tree (`QPBXTCLinkRun`);
* every note cut by the **weak-stop clause** of `cutYG` sits at a `StopClass23` position
  (`stop_of_key`: comparable positions of equal key have the same leaves, incomparable ones are fully
  covered via NodeCover) — so Y-D's key-collision obligation for this clause is **closed**;
* every note cut by the **crowd clause** of `cutYG` sits at a stop, *except* in the two situations
  `CrowdResStmt` lists: the stamp's leaf sites leave the crowd leaf's sites (a pending stamp, whose
  extent is its base `B_g ⊋ Σ_g`; e.g. the residual `R_g` of the crowded `g` itself, whose
  creation stamp has the clock and the sites of `g`'s crowd leaf), or the stamp is the creation
  stamp of a word `z` with the crowd leaf inside `z` (a crowded colleague of `z` booked on all of
  `wBook z`).
* the crowd constructor of `TL` needs the colleague's note off the root spine (`SpineStmt`, STOP-G's
  obligation 1).

Headline: `treeLink_F3G_of : SpineStmt → CrowdResStmt → TreeLinkStmtCG (F3 P q) γ (2/3)`.

**Verdict on `cutYG`.** The two situations of `CrowdResStmt` are not degenerate (they need no
coincidence of real numbers), and the conclusion (a stop at the stamp's position) does not follow from
the tree: see the log. TREE-LINK at `cutYG` is therefore expected to be **false** on runs where they
occur (not witnessed). **Fix** (`cutYO`, below): match the crowd clause on the *full note of an actual
crowd occurrence* of the root expression instead of on (clock, sites). Then the crowd-occurrence note
has `ext = sites` (`ext_of_occ`), the first situation disappears, and the second needs a word whose
creation stamp equals, as a full `Note` (clock, grade, weight, sites, extent), the stamp of a crowded
colleague inside it (`CoincStmt`): a coincidence of weights, of the same kind as STOP-G's spine
obligation. Headline: `treeLink_F3O_of : SpineStmt → CoincStmt → TreeLinkStmtCO (F3 P q) γ (2/3)`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPBXM QPT2Cover QPBXTC QUBxTree QUY1Tree QPBXTCStop

namespace QPBXTCLink

variable {L : ℕ}

/-! ## 1. Occurrences: prefix and the crowd notes -/

theorem occ_prefix : ∀ {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m : Note L},
    Occ e p b q m → p <+: q :=
  fun h => @Occ.rec L (fun _ p _ q _ _ => p <+: q) (fun _ p _ q _ _ => p <+: q)
    (fun _ p _ q _ _ => p <+: q)
    (List.prefix_refl _) (List.prefix_refl _)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ _ h

theorem occg_prefix : ∀ {l : List (CEx L)} {p : List ℕ} {b : Bool} {q : List ℕ} {m : Note L},
    OccG l p b q m → p <+: q :=
  fun h => @OccG.rec L (fun _ p _ q _ _ => p <+: q) (fun _ p _ q _ _ => p <+: q)
    (fun _ p _ q _ _ => p <+: q)
    (List.prefix_refl _) (List.prefix_refl _)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ _ h

theorem occc_prefix : ∀ {l : List (CEx L)} {p : List ℕ} {b : Bool} {q : List ℕ} {m : Note L},
    OccC l p b q m → p <+: q :=
  fun h => @OccC.rec L (fun _ p _ q _ _ => p <+: q) (fun _ p _ q _ _ => p <+: q)
    (fun _ p _ q _ _ => p <+: q)
    (List.prefix_refl _) (List.prefix_refl _)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ _ h

/-- Below a leaf there is nothing. -/
theorem sub_none_of_leaf {t : AT} {p q : List ℕ} {k : LK} {ms c : ℕ} {iv : Finset ℕ} {i : ℕ}
    (hp : QUY1Tree.sub t p = some (.leaf k ms c iv)) (hq : p ++ [i] <+: q) :
    QUY1Tree.sub t q = none := by
  obtain ⟨r, rfl⟩ := hq
  rw [List.append_assoc, QUY1Tree.sub_append, hp]
  rfl

section Ext
variable {t : AT}

/-- **A crowd occurrence at a crowd leaf has `ext = sites`** (it is the `TM.crowd` constructor). -/
theorem ext_of_occ : ∀ {y : AT} {e : CEx L} {p : List ℕ}, TM y e → QUY1Tree.sub t p = some y →
    ∀ {q : List ℕ} {m : Note L} {ms : ℕ}, Occ e p true q m →
      QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites :=
  fun {y e p} hT hs {q m ms} ho hq => @TM.rec L
    (fun y e _ => ∀ (p : List ℕ), QUY1Tree.sub t p = some y →
      ∀ (q : List ℕ) (m : Note L) (ms : ℕ), Occ e p true q m →
        QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites)
    (fun y l _ => ∀ (p : List ℕ), QUY1Tree.sub t p = some y →
      ∀ (q : List ℕ) (m : Note L) (ms : ℕ), OccG l p true q m →
        QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites)
    (fun y l _ => ∀ (p : List ℕ), QUY1Tree.sub t p = some y →
      ∀ (q : List ℕ) (m : Note L) (ms : ℕ), OccC l p true q m →
        QUY1Tree.sub t q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → m.ext = m.sites)
    (fun _ _ _ _ ih p hs q m ms ho hq => by cases ho with | note ho => exact ih p hs q m ms ho hq)
    (fun _ ih p hs q m ms ho hq => by cases ho with | conj ho => exact ih p hs q m ms ho hq)
    (fun _ _ _ _ _ ho _ => by cases ho)
    (fun _ _ _ _ _ ho _ => by cases ho)
    (fun _ _ _ _ _ ho _ => by cases ho)
    (fun _ ih p hs q m ms ho hq => by
      cases ho with | pinch ho => exact ih _ (sub_snoc hs rfl) q m ms ho hq)
    (fun _ ih p hs q m ms ho hq => by
      cases ho with
      | crowd => rw [hs] at hq; cases hq
      | offd ho => exact ih _ (sub_snoc hs rfl) q m ms ho hq)
    (fun hx p hs q m ms ho hq => by
      cases ho with
      | crowd => exact hx
      | offd ho => rw [sub_none_of_leaf hs (occ_prefix ho)] at hq; cases hq)
    (fun _ _ ihS ihG p hs q m ms ho hq => by
      cases ho with
      | seed ho => exact ihS _ (sub_snoc hs rfl) q m ms ho hq
      | gens ho => exact ihG _ (sub_snoc hs rfl) q m ms ho hq)
    (fun _ _ _ _ _ ho _ => by cases ho)
    (fun _ _ _ ihP ihC ihR p hs q m ms ho hq => by
      cases ho with
      | prin ho => exact ihP _ (sub_snoc hs rfl) q m ms ho hq
      | conns ho => exact ihC _ (sub_snoc hs rfl) q m ms ho hq
      | rest ho => exact ihR _ (sub_snoc hs rfl) q m ms ho hq)
    (fun _ _ _ _ _ ho _ => by cases ho)
    (fun _ _ ihE ihR p hs q m ms ho hq => by
      cases ho with
      | head ho => exact ihE _ (sub_snoc hs rfl) q m ms ho hq
      | rest ho => exact ihR _ (sub_snoc hs rfl) q m ms ho hq)
    y e hT p hs q m ms ho hq

end Ext

/-! ## 2. The crowd clock: a crowd leaf below a non-creation stamp is impossible -/

theorem not_below_of_cb {t z : AT} {q p' : List ℕ} {m : Note L} {ms : ℕ} {S : Finset ℕ}
    (hz : QUY1Tree.sub t q = some z) (hcb : CB m.k z) (hpr : q <+: p')
    (hp : QUY1Tree.sub t p' = some (.leaf .crowd ms m.k S)) : False := by
  obtain ⟨r, rfl⟩ := hpr
  rw [QUY1Tree.sub_append, hz] at hp
  have := cb_sub r z _ hcb hp
  exact lt_irrefl _ (this rfl)

/-! ## 3. The frozen residuals -/

section Frozen
variable (F : RuleFam) (γ θ : ℝ)

/-- The root expression of the principal `i` after `j` steps. -/
abbrev rootE (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : CEx L :=
  (texCAt F γ ω L j).ord i

/-- **STOP-G's obligation 1**: the note of a crowded colleague at a crowd leaf of the root's tree is
not a stamp of the root record (a coincidence of full notes: the root's creation stamp would need the
clock, grade, weight and booking of its own crowded colleague). -/
def SpineStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (q : List ℕ) (m : Note L) (ms : ℕ), Occ (rootE F γ L ω j i) [] true q m →
        QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q =
          some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) →
        m ∉ spineAt F γ L ω j i

/-- **The crowd-clause collisions of `cutYG` not settled by the tree** (expected false in general:
see the module doc). A stamp `m` at `q` (over `z`) sharing clock and sites with a crowd leaf at `p'`,
where either the stamp's leaves leave those sites, or `m` is the creation stamp of the word `z` and
the crowd leaf lies inside `z`. -/
def CrowdResStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (q : List ℕ) (m : Note L) (z : AT), Occ (rootE F γ L ω j i) [] false q m →
        QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q = some z → NI z m →
        m ∉ spineAt F γ L ω j i →
        ∀ (p' : List ℕ) (ms : ℕ),
          QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p' =
            some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) →
          (¬ QUTreeCover.lsites z ⊆ QPBXY.natSites m.sites ∨
            (QPBXY.atKey z = some (QPBXY.noteKey m) ∧ q <+: p')) →
          QPBXY.StopAt F γ θ L ω j i q

end Frozen

/-! ## 4. TREE-LINK at `cutYG` -/

section Main
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The tree facts at the root of a capped shell: leaf masses `≥ 1`, NodeCover, the match. -/
theorem root_facts (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hNC : QPBXTCCover.NodeCoverUStmt F γ) {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) :
    (∀ l ∈ lpos (QPBXY.rootT F γ L ω j i), 1 ≤ leafMass (QPBXY.rootT F γ L ω j i) l) ∧
    (∀ p y c ms iv, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y →
      QPBXY.atKey y = some (c, ms, iv) →
      (below (QPBXY.rootT F γ L ω j i) p).biUnion
          (leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))) =
        iv.image (QUY1Tree.rootCell (St F γ ω L j))) ∧
    TM (QPBXY.rootT F γ L ω j i) (rootE F γ L ω j i) :=
  ⟨pos_of_sh _ _ ((QUBxTreeRun.good_runTrees h hω L j).sord i),
    fun p y c ms iv hy hk => hNC L ω hω j i p y c ms iv hy hk,
    (linv_canon h hω L j).1.ord i⟩

/-- **The weak-stop clause is safe**: a note over `z` at `q` cut by the weak-stop clause of
`StopNoteG` makes `q` a stop. -/
theorem stop_of_weakClause {t : AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ}
    (hpos : ∀ l ∈ lpos t, 1 ≤ leafMass t l)
    (hNC : ∀ p y c ms iv, QUY1Tree.sub t p = some y → QPBXY.atKey y = some (c, ms, iv) →
      (below t p).biUnion (leafCells t ρ) = iv.image ρ)
    {q : List ℕ} {z : AT} {m : Note L} (hz : QUY1Tree.sub t q = some z) (hm : NI z m)
    (h : ∃ p y, QUY1Tree.sub t p = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m) ∧
      QUY1Sharp.StopClass23 t ρ s θ p) : QUY1Sharp.StopClass23 t ρ s θ q := by
  obtain ⟨p', y, hy, hk, hst⟩ := h
  exact stop_of_key hpos hNC hz hm hy hk hst

/-- **TREE-LINK at `cutYG` from the two frozen residuals** (every family with a legal run and
NodeCover on the unit box, every `θ`). -/
theorem treeLink_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hNC : QPBXTCCover.NodeCoverUStmt F γ) {θ : ℝ} (hS : SpineStmt F γ) (hR : CrowdResStmt F γ θ) :
    TreeLinkStmtCG F γ θ := by
  intro L ω j i t hf
  obtain ⟨hpos, hnc, hT⟩ := root_facts h hNC hf.1 j i
  refine tl_of_tm hT rfl ?_ ?_
  · intro q m z ho hz hm hk hc
    rcases of_decide_eq_true hc with ⟨-, hw⟩ | ⟨hsp, p', ms, hp'⟩
    · exact stop_of_weakClause hpos hnc hz hm hw
    · by_cases hS' : QUTreeCover.lsites z ⊆ QPBXY.natSites m.sites
      · by_cases hpr : q <+: p'
        · rcases hk with hcb | hkey
          · exact (not_below_of_cb hz hcb hpr hp').elim
          · exact hR L ω j i t hf q m z ho hz hm hsp p' ms hp' (Or.inr ⟨hkey, hpr⟩)
        · exact covered_of_crowd hz hS' hp' hpr
      · exact hR L ω j i t hf q m z ho hz hm hsp p' ms hp' (Or.inl hS')
  · intro q m ms ho hq _
    exact cutYG_crowd (hS L ω j i t hf q m ms ho hq) hq

end Main

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **TREE-LINK at `F3`, the corrected cut `cutYG`, `θ = 2/3`, every `q`, every `γ` in range**, from
STOP-G's spine obligation and the crowd-clause residual. -/
theorem treeLink_F3G_of (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3 P q) γ) (hR : CrowdResStmt (QXFinal3.F3 P q) γ (2 / 3)) :
    TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3) :=
  treeLink_of_legal (QXFinal.legal_X P.densityBound hγ) (QPBXTCCover.nodeCoverU_F3 hγ) hS hR

end F3

/-! ## 5. The occurrence-matched cut `cutYO` -/

section CutO
variable (F : RuleFam) (γ θ : ℝ)

/-- `m` is the note of an actual crowd occurrence of the root expression: `offd (note m _)` at a
crowd leaf of the root's tree with `m`'s clock and sites. -/
def CrowdOccAt (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (m : Note L) : Prop :=
  ∃ (q : List ℕ) (ms : ℕ), Occ (rootE F γ L ω j i) [] true q m ∧
    QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites))

/-- **The occurrence-matched stop note**: `StopNoteG` with the crowd clause matched on the full note
of an actual crowd occurrence (instead of on clock and sites). -/
def StopNoteO (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (m : Note L) : Prop :=
  (m.grade < grade F γ ω L j i ∧ ∃ p y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y ∧
      QPBXY.atKey y = some (QPBXY.noteKey m) ∧ QPBXY.StopAt F γ θ L ω j i p) ∨
    (m ∉ spineAt F γ L ω j i ∧ CrowdOccAt F γ L ω j i m)

/-- **The occurrence-matched cut.** -/
def cutYO (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx) (m : Note L) : Bool :=
  decide (StopNoteO F γ θ L ω j i m)

/-- **`cutYO` cuts less than `cutYG`.** -/
theorem cutYO_le (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (m : Note L) (h : cutYO F γ θ L ω j i t m = true) :
    cutYG F γ θ L ω j i t m = true := by
  rcases of_decide_eq_true h with hw | ⟨hsp, q, ms, -, hq⟩
  · exact decide_eq_true (Or.inl hw)
  · exact cutYG_crowd hsp hq

/-- TREE-LINK at the occurrence-matched cut. -/
def TreeLinkStmtCO : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      TL (QPBXY.rootT F γ L ω j i) (cutYO F γ θ L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
        ((texCAt F γ ω L j).ord i)

/-- **The only residual at `cutYO`**: a word `z` at `q` whose creation stamp `m` is, as a full note,
the note of a crowd occurrence inside `z` (a crowded colleague of `z` with the same clock, grade,
weight, sites and extent as `z` itself; a coincidence of weights). -/
def CoincStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (q : List ℕ) (m : Note L) (z : AT), Occ (rootE F γ L ω j i) [] false q m →
        QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q = some z →
        QPBXY.atKey z = some (QPBXY.noteKey m) → m ∉ spineAt F γ L ω j i →
        ∀ (q' : List ℕ) (ms : ℕ), Occ (rootE F γ L ω j i) [] true q' m →
          QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q' =
            some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → q <+: q' →
          QPBXY.StopAt F γ θ L ω j i q

end CutO

section MainO
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **TREE-LINK at `cutYO` from the two coincidence statements** (every family with a legal run and
NodeCover on the unit box, every `θ`). -/
theorem treeLinkO_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hNC : QPBXTCCover.NodeCoverUStmt F γ) {θ : ℝ} (hS : SpineStmt F γ) (hC : CoincStmt F γ θ) :
    TreeLinkStmtCO F γ θ := by
  intro L ω j i t hf
  obtain ⟨hpos, hnc, hT⟩ := root_facts h hNC hf.1 j i
  refine tl_of_tm hT rfl ?_ ?_
  · intro q m z ho hz hm hk hc
    rcases of_decide_eq_true hc with ⟨-, hw⟩ | ⟨hsp, q', ms, ho', hq'⟩
    · exact stop_of_weakClause hpos hnc hz hm hw
    · have hext : m.ext = m.sites := ext_of_occ hT rfl ho' hq'
      have hS' : QUTreeCover.lsites z ⊆ QPBXY.natSites m.sites := hext ▸ hm.sites
      by_cases hpr : q <+: q'
      · rcases hk with hcb | hkey
        · exact (not_below_of_cb hz hcb hpr hq').elim
        · exact hC L ω j i t hf q m z ho hz hkey hsp q' ms ho' hq' hpr
      · exact covered_of_crowd hz hS' hq' hpr
  · intro q m ms ho hq _
    exact decide_eq_true (Or.inr ⟨hS L ω j i t hf q m ms ho hq, q, ms, ho, hq⟩)

end MainO

section F3O
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **TREE-LINK at `F3`, the occurrence-matched cut, `θ = 2/3`, every `q`, every `γ` in range**, from
the two full-note coincidence statements. -/
theorem treeLink_F3O_of (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3 P q) γ) (hC : CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) :
    TreeLinkStmtCO (QXFinal3.F3 P q) γ (2 / 3) :=
  treeLinkO_of_legal (QXFinal.legal_X P.densityBound hγ) (QPBXTCCover.nodeCoverU_F3 hγ) hS hC

/-- Y's rule at `F3` with the occurrence-matched cut (same keep/pivot construction as `YRuleF3CG`). -/
def YRuleF3CO (γ : ℝ) : YRuleC (QXFinal3.F3 P q) γ :=
  YRuleYCx (QXFinal3.F3 P q) γ (cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
    (QXFinal3.cBX q)

end F3O

end QPBXTCLink

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem QPBXTCLink.treeLink_F3O_ofg (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3)) :
    TreeLinkStmtCO (QXFinal3.F3g Crec P q) γ (2 / 3) :=
  treeLinkO_of_legal (QXFinal.legal_X P.densityBound hγ) (QPBXTCCover.nodeCoverU_F3g hγ) hS hC

end
section
variable (Crec : QRPC.ConstRec)
variable {P : DisorderLaw} {q : QXFinal3.Par}

def QPBXTCLink.YRuleF3COg (γ : ℝ) : YRuleC (QXFinal3.F3g Crec P q) γ :=
  YRuleYCx (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
    (QXFinal3.cBXg Crec q)

end
