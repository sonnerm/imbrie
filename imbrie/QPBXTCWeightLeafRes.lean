import imbrie.QPBXTCWeightDefs
import imbrie.QPRun
import imbrie.QUBxTree

/-! # QPBXTCWeightLeafRes · W3 of the re-frozen WEIGHT: residual leaves are one-cell

Round QA (2026-12-08), package W3 of `BX_workorder6_weight.md`. Log: `QP_WEIGHTLEAF_log.md`.

**Target.** `QPBXTCWeight.ResOneCellStmt F γ`: every residual leaf `.leaf .res …` of the tree of a
capped root lies, as a position, in one root cell (`QUY1Sharp.OneCell` in the partition of the state
at which the principal is selected).

**Proved** (`resOneCell_F3`, every `q`, every `γ` in range; the general form `resOneCell_of_mono`
needs only `StrictMono (F.P γ).a`, used for the gating of every step): along the run, a kind-aware
leaf invariant (`RGood`), in `QUTreeLeaf`'s pattern:
* ordinary records and positive atoms: every residual leaf meets at most one cell (`ResOne`);
* pending records with origin interval `I_o`: every residual leaf meets at most one cell or lies
  inside `I_o` (`ResIn`).
Residual leaves are born on the base `B_g` of a selected record (`resT`, the `.res` seed of an
`R`-word, the seed of a (ZN) word), whose sites are exactly `I(B_g) = I_{o_g}`, in a pending record of
the origin `o_g`; `q`-words inherit their seed's origin. At a gated step the partition coarsens
(one cell stays one cell) and a released record's origin is retired into one new cell (S5′, S6′:
`IsGated.retCell`), so "inside `I_o`" becomes "one cell". The start has no residual leaves (its leaves
are `.start`). CapFail is not used: the statement holds for every root.

**Not vacuous**: an ordinary record released from the residual `R_g` (`resT`) has the tree
`.leaf .res …`; ordinary words seeded by such a record, and colleagues whose principal is such a
record, carry residual leaves deeper in their trees. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUBxTree

namespace QPBXTCWeightLeaf

open AT

/-! ## Leaves with their kind -/

/-- **All leaves of a tree satisfy `p`** (kind, mass, creation interval). -/
def AllK (p : LK → ℕ → Finset ℕ → Prop) : AT → Prop
  | .leaf k m _ iv => p k m iv
  | .word _ _ _ _ s g => AllK p s ∧ AllK p g
  | .gnil => True
  | .gcons _ _ _ pr cs r => AllK p pr ∧ AllK p cs ∧ AllK p r
  | .cnil => True
  | .ccons y r => AllK p y ∧ AllK p r
  | .split _ y => AllK p y

theorem AllK.mono {p p' : LK → ℕ → Finset ℕ → Prop} (h : ∀ k m iv, p k m iv → p' k m iv) :
    ∀ t : AT, AllK p t → AllK p' t
  | .leaf k m _ iv, h1 => h k m iv h1
  | .word _ _ _ _ s g, ⟨h1, h2⟩ => ⟨AllK.mono h s h1, AllK.mono h g h2⟩
  | .gnil, _ => trivial
  | .gcons _ _ _ pr cs r, ⟨h1, h2, h3⟩ =>
      ⟨AllK.mono h pr h1, AllK.mono h cs h2, AllK.mono h r h3⟩
  | .cnil, _ => trivial
  | .ccons y r, ⟨h1, h2⟩ => ⟨AllK.mono h y h1, AllK.mono h r h2⟩
  | .split _ y, h1 => AllK.mono h y h1

theorem allK_gChain {p : LK → ℕ → Finset ℕ → Prop} : ∀ l : List Gen,
    (∀ g ∈ l, AllK p g.pr ∧ AllK p g.cs) → AllK p (gChain l)
  | [], _ => trivial
  | g :: gs, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      allK_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem allK_cChain {p : LK → ℕ → Finset ℕ → Prop} : ∀ l : List AT, (∀ y ∈ l, AllK p y) →
    AllK p (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), allK_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- **`AllK` read at a leaf position.** -/
theorem allK_sub {p : LK → ℕ → Finset ℕ → Prop} :
    ∀ (t : AT), AllK p t → ∀ (l : List ℕ) (k : LK) (m c : ℕ) (iv : Finset ℕ),
      QUY1Tree.sub t l = some (.leaf k m c iv) → p k m iv
  | t, h, [], k, m, c, iv, hs => by
      rw [QUY1Tree.sub_nil] at hs
      cases hs
      exact h
  | .leaf .., _, _ :: _, _, _, _, _, hs => by simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .word _ _ _ _ s g, ⟨h1, h2⟩, i :: l, k, m, c, iv, hs => by
      rcases i with _ | _ | i
      · exact allK_sub s h1 l k m c iv hs
      · exact allK_sub g h2 l k m c iv hs
      · simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .gnil, _, _ :: _, _, _, _, _, hs => by simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .gcons _ _ _ pr cs r, ⟨h1, h2, h3⟩, i :: l, k, m, c, iv, hs => by
      rcases i with _ | _ | _ | i
      · exact allK_sub pr h1 l k m c iv hs
      · exact allK_sub cs h2 l k m c iv hs
      · exact allK_sub r h3 l k m c iv hs
      · simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .cnil, _, _ :: _, _, _, _, _, hs => by simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .ccons y r, ⟨h1, h2⟩, i :: l, k, m, c, iv, hs => by
      rcases i with _ | _ | i
      · exact allK_sub y h1 l k m c iv hs
      · exact allK_sub r h2 l k m c iv hs
      · simp [QUY1Tree.sub, QUY1Tree.child] at hs
  | .split _ y, h1, i :: l, k, m, c, iv, hs => by
      rcases i with _ | i
      · exact allK_sub y h1 l k m c iv hs
      · simp [QUY1Tree.sub, QUY1Tree.child] at hs

/-! ## The residual predicates -/

variable {L : ℕ}

/-- **A residual leaf meets at most one cell** of `X` (other leaves: no condition). -/
def ResOne (X : State L) : LK → ℕ → Finset ℕ → Prop :=
  fun k _ iv => k = .res → (iv.image (QUY1Tree.rootCell X)).card ≤ 1

/-- **A residual leaf of a pending record meets at most one cell or lies in the origin interval
`I`.** -/
def ResIn (X : State L) (I : Finset (Fin L)) : LK → ℕ → Finset ℕ → Prop :=
  fun k _ iv => k = .res → (iv.image (QUY1Tree.rootCell X)).card ≤ 1 ∨ iv ⊆ I.image Fin.val

theorem resOne_coarsen {X X' : State L} (hR : X.part.Refines X'.part) {k : LK} {m : ℕ}
    {iv : Finset ℕ} (h : ResOne X k m iv) : ResOne X' k m iv :=
  fun hk => (QUTreeLeaf.card_image_rootCell_le hR iv).trans (h hk)

theorem resIn_coarsen {X X' : State L} (hR : X.part.Refines X'.part) {I : Finset (Fin L)}
    {k : LK} {m : ℕ} {iv : Finset ℕ} (h : ResIn X I k m iv) : ResIn X' I k m iv := by
  intro hk
  rcases h hk with h1 | h1
  · exact Or.inl ((QUTreeLeaf.card_image_rootCell_le hR iv).trans h1)
  · exact Or.inr h1

theorem resIn_of_one {X : State L} {I : Finset (Fin L)} {k : LK} {m : ℕ} {iv : Finset ℕ}
    (h : ResOne X k m iv) : ResIn X I k m iv :=
  fun hk => Or.inl (h hk)

/-- **Release**: once the origin interval lies in one cell, a residual leaf inside it is one-cell. -/
theorem resOne_release {X X' : State L} (hR : X.part.Refines X'.part) {I : Finset (Fin L)}
    {c' : Fin X'.part.n} (hI : I ⊆ X'.part.cell c') {k : LK} {m : ℕ} {iv : Finset ℕ}
    (h : ResIn X I k m iv) : ResOne X' k m iv := by
  intro hk
  rcases h hk with h1 | h1
  · exact (QUTreeLeaf.card_image_rootCell_le hR iv).trans h1
  · have e : iv \ I.image Fin.val = ∅ := Finset.sdiff_eq_empty_iff_subset.2 h1
    have hsub := QUTreeLeaf.image_rootCell_sub_insert hI iv
    rw [e, Finset.image_empty] at hsub
    calc (iv.image (QUY1Tree.rootCell X')).card ≤ (insert (c' : ℕ) (∅ : Finset ℕ)).card :=
          card_le_card hsub
      _ = 1 := by simp

/-- A leaf on the base `B` with origin interval `I(B)`. -/
theorem resIn_base (X X' : State L) (B : Finset (Fin X.part.n)) (k : LK) (m : ℕ) :
    ResIn X' (X.part.phys B) k m (sitesN X B) :=
  fun _ => Or.inr subset_rfl

/-- A leaf that is not residual. -/
theorem resOne_ne {X : State L} {k : LK} (hk : k ≠ .res) (m : ℕ) (iv : Finset ℕ) :
    ResOne X k m iv :=
  fun h => absurd h hk

theorem resIn_ne {X : State L} {I : Finset (Fin L)} {k : LK} (hk : k ≠ .res) (m : ℕ)
    (iv : Finset ℕ) : ResIn X I k m iv :=
  fun h => absurd h hk

/-! ## The invariant -/

/-- **The residual invariant of the trees of a state.** -/
structure RGood {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, AllK (ResOne Y.st) (T.ord i)
  pend : ∀ q, AllK (ResIn Y.st (Y.ori q).I) (T.pend q)
  atom : ∀ j, (Y.st.atom j).IsPos → AllK (ResOne Y.st) (T.atom j)

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

theorem gen_res (h : RGood T) (a : Weak.AccIx P Y.st) :
    AllK (ResOne Y.st) (genOf P T a).pr ∧ AllK (ResOne Y.st) (genOf P T a).cs := by
  refine ⟨?_, ?_⟩
  · simp only [genOf, prinT]
    split_ifs with hc
    · exact resOne_ne (by decide) _ _
    · exact h.ord a.1.1
  · simp only [genOf]
    refine allK_cChain _ fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact h.atom j (QUBxTreeRun.accIx_conn_pos P a hj)

theorem gens_res (h : RGood T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    AllK (ResOne Y.st) (gensOf P T w) := by
  apply allK_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact gen_res P T h a

theorem gens_resIn (h : RGood T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st)
    (I : Finset (Fin L)) : AllK (ResIn Y.st I) (gensOf P T w) :=
  AllK.mono (fun _ _ _ hh => resIn_of_one hh) _ (gens_res P T h w)

theorem seed_res (h : RGood T) (s : Weak.Seed P Y.st) (hk : OrdKind s.1.2 = true) :
    AllK (ResOne Y.st) (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact absurd hk (by simp [OrdKind])
  · exact absurd hk (by simp [OrdKind])

theorem seed_resIn (h : RGood T) (s : Weak.Seed P Y.st) :
    AllK (ResIn Y.st (Y.st.part.phys (Weak.base Y.st s.1.1))) (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact AllK.mono (fun _ _ _ hh => resIn_of_one hh) _ (h.ord i)
  · exact AllK.mono (fun _ _ _ hh => resIn_of_one hh) _ (h.ord i)
  · exact AllK.mono (fun _ _ _ hh => resIn_of_one hh) _ (h.ord i)
  · exact resIn_base Y.st Y.st _ _ _
  · exact AllK.mono (fun _ _ _ hh => resIn_of_one hh) _ (h.ord i)

theorem rGood_pass (h : RGood T) : RGood (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact ⟨seed_res P T h _ w.2, gens_res P T h _⟩
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact resIn_base Y.st _ _ _ _
    · exact ⟨seed_resIn P T h _, gens_resIn P T h _ _⟩
    · exact ⟨h.pend w.seed, gens_resIn P T h _ _⟩
    · exact ⟨resIn_base Y.st _ _ _ _, gens_resIn P T h _ _⟩
  atom := by
    rintro (j | i) hj
    · exact h.atom j hj
    · exact h.ord i.1

end Pass

/-! ## The gated step, the start, the run -/

theorem rGood_step {P : Params} {Z : GState L} (g : GData Z) (hg : IsGated P g)
    {T : Trees Z} (h : RGood T) : RGood (stepTrees g T) where
  ord := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (i | q)
    · exact AllK.mono (fun _ _ _ hh => resOne_coarsen hR hh) _ (h.ord i)
    · obtain ⟨c', hc'⟩ := hg.retCell _ (hg.rel q.1 q.2.2).1
      exact AllK.mono (fun _ _ _ hh => resOne_release hR hc' hh) _ (h.pend q.1)
  pend q := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    show AllK (ResIn g.out.st (g.geo'.origin (g.omap (Z.orig q.1))).I) (T.pend q.1)
    rw [hg.origin']
    exact AllK.mono (fun _ _ _ hh => resIn_coarsen hR hh) _ (h.pend q.1)
  atom := by
    have hR : Z.st.part.Refines g.out.st.part := hg.strong.coarsen
    rintro (j | τ) hj
    · exact AllK.mono (fun _ _ _ hh => resOne_coarsen hR hh) _ (h.atom j.1 hj)
    · obtain ⟨p, x, α, I0, hk⟩ := hj
      exact absurd hk (by simp [GData.out, GData.outSt, StrongData.out])

/-- **The start has no residual leaves.** -/
theorem rGood_start (Y0 : GState L) : RGood (startTrees Y0) where
  ord _ := resOne_ne (by decide) _ _
  pend _ := resIn_ne (by decide) _ _
  atom _ _ := resOne_ne (by decide) _ _

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The residual invariant along the rule's (ZN) run** (any start). -/
theorem rGood_run (hmono : StrictMono P.a) : ∀ j, RGood (runTreesW P par D gate Y0 R0 j)
  | 0 => rGood_start Y0
  | j + 1 => rGood_step _ (safeZ_isGated P par D gate hmono _ _)
      (rGood_pass P _ (rGood_run hmono j))

end Run

/-! ## On the canonical run: `ResOneCellStmt` -/

/-- **A leaf position is one-cell iff its leaf's interval meets at most one cell.** -/
theorem oneCell_of_leaf {t : AT} (ρ : ℕ → ℕ) {p : List ℕ} {k : LK} {m c : ℕ} {iv : Finset ℕ}
    (hs : QUY1Tree.sub t p = some (.leaf k m c iv)) (h : (iv.image ρ).card ≤ 1) :
    QUY1Sharp.OneCell t ρ p := by
  unfold QUY1Sharp.OneCell
  have hb : QUY1Tree.below t p = {p} := by
    rw [QUY1Tree.below_eq hs]
    simp [QUY1Tree.lpos]
  have hl : QUY1Tree.leafCells t ρ p = iv.image ρ := by
    unfold QUY1Tree.leafCells QUY1Tree.leafIv
    rw [hs]
  rw [hb, Finset.singleton_biUnion, hl]
  exact h

section Canon
variable {F : RuleFam} {γ : ℝ}

theorem rGood_runTrees (hmono : StrictMono (F.P γ).a) (ω : Disorder) (L j : ℕ) :
    RGood (runTrees F γ ω L j) :=
  rGood_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) hmono j

/-- **Residual leaves of every ordinary record's tree are one-cell**, at every state of the
canonical run, in the partition of that state (every root, capped or not). -/
theorem resOneCell_run (hmono : StrictMono (F.P γ).a) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (p : List ℕ) (ms c : ℕ) (iv : Finset ℕ)
    (hs : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some (.leaf .res ms c iv)) :
    QUY1Sharp.OneCell (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) p :=
  oneCell_of_leaf _ hs
    (allK_sub _ ((rGood_runTrees hmono ω L j).ord i) p .res ms c iv hs rfl)

/-- **W3, general form**: `ResOneCellStmt` from the strict monotonicity of the scale `a` (which makes
every step gated). -/
theorem resOneCell_of_mono (hmono : StrictMono (F.P γ).a) : QPBXTCWeight.ResOneCellStmt F γ :=
  fun L ω j i _ _ p ms c iv hs => resOneCell_run hmono L ω j i p ms c iv hs

end Canon

/-- **W3 at `F3`**: `ResOneCellStmt (F3 P q) γ` for every `q` and every `γ` in range. -/
theorem resOneCell_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) : QPBXTCWeight.ResOneCellStmt (QXFinal3.F3 P q) γ :=
  resOneCell_of_mono (QXFinal.legal_X _ hγ).valid.a_mono

/-- **The residual hypothesis of `CoreStmt` at the root's tree** (`t = rootT`, `ρ = rootCell` of the
selection state, any `s`, `θ`): residual leaves are `StopClass23` through `OneCell`. -/
theorem res_stopClass23_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St (QXFinal3.F3 P q) γ ω L j).ord.idx) (s : ℕ) (θ : ℝ) :
    ∀ p ms c iv, QUY1Tree.sub (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) p =
        some (.leaf .res ms c iv) →
      QUY1Sharp.StopClass23 (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)
        (QUY1Tree.rootCell (QPT2Cover.St (QXFinal3.F3 P q) γ ω L j)) s θ p :=
  fun p ms c iv hs =>
    Or.inl (resOneCell_run (QXFinal.legal_X _ hγ).valid.a_mono L ω j i p ms c iv hs)

end QPBXTCWeightLeaf

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPBXTCWeightLeaf
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open AT
variable {L : ℕ}

theorem resOneCell_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) : QPBXTCWeight.ResOneCellStmt (QXFinal3.F3g Crec P q) γ :=
  resOneCell_of_mono (QXFinal.legal_X _ hγ).valid.a_mono

end QPBXTCWeightLeaf
