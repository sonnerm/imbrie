import imbrie.QPBXEncFNest
import imbrie.QPBXMEx
import imbrie.QPBXTCCresFin
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPLiveMRed
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # M2. Root cells of an exposed shell window

At creation, each cell of an accepted shell's booking meets a leaf of its
principal or connectors. Coarsening preserves the equality of the two cell
indices. The run proof below tracks the shell and both children at the same
occurrence in the root tree. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPRun QPT2Cover
open QPBXM QPBXT QPBXTC QUBxTree QUY1Tree

namespace QPCodex

variable {L : ℕ}

/-- The root cells met by a physical window. -/
def windowCells (X : State L) (S : Finset (Fin L)) : Finset ℕ :=
  S.image fun x => rootCell X x.val

/-- The window projects into the two children of this occurrence and fills
every integer cell index between any two indices in its image. -/
def WindowGeometry (X : State L) (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  windowCells X σ.S ⊆ (below t (q ++ [0]) ∪ below t (q ++ [1])).biUnion
      (leafCells t (rootCell X)) ∧
    ∀ a ∈ windowCells X σ.S, ∀ b ∈ windowCells X σ.S, ∀ c, a ≤ c → c ≤ b →
      c ∈ windowCells X σ.S

/-- Projecting a physical site interval to any partition preserves its interval property. -/
theorem windowCells_interval (X : State L) {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) :
    ∀ a ∈ windowCells X S, ∀ b ∈ windowCells X S, ∀ c, a ≤ c → c ≤ b → c ∈ windowCells X S := by
  intro _ ha _ hb c hac hcb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rw [QUTreeLeaf.rootCell_val] at hac hcb
  rcases hac.eq_or_lt with he | hxc
  · rw [← he, ← QUTreeLeaf.rootCell_val]; exact mem_image_of_mem _ hx
  rcases hcb.eq_or_lt with he | hcy
  · rw [he, ← QUTreeLeaf.rootCell_val]; exact mem_image_of_mem _ hy
  let i : Fin X.part.n := ⟨c, hcy.trans (X.part.cellOf y).isLt⟩
  obtain ⟨z, hz⟩ := X.part.cell_nonempty i
  have hxz := X.part.cell_lt (show X.part.cellOf x < i from hxc) (X.part.mem_cellOf x) hz
  have hzy := X.part.cell_lt (show i < X.part.cellOf y from hcy) hz (X.part.mem_cellOf y)
  exact mem_image.mpr ⟨z, hS x y z hx hy hxz.le hzy.le,
    (QUTreeLeaf.rootCell_val X z).trans (congrArg Fin.val (X.part.cellOf_eq hz))⟩

private theorem accepted_geometry (P : Params) (k : ℕ) {Y : GState L} (T : Trees Y)
    (hb : I1RPShell.Book Y) (hg : QUTreeCover.CGood T) (a : Weak.AccIx P Y.st)
    {X : State L} (hR : Y.st.part.Refines X.part) {t : AT} {q : List ℕ}
    (hp : sub t (q ++ [0]) = some (genOf P T a).pr)
    (hc : sub t (q ++ [1]) = some (genOf P T a).cs) :
    WindowGeometry X t q (sinfo P k Y a.1.1 a.1.2) := by
  constructor
  · rw [union_biUnion, QPBXTCCover.below_cells _ _ _ hp, QPBXTCCover.below_cells _ _ _ hc,
      ← image_union]
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have hxB := Y.st.part.mem_phys.mp (QPBXEncFNest.sinfo_S_sub_tBook P k hb a hx)
    obtain ⟨y, hy, hyS⟩ := QUTreeCover.gen_hit P T hg a _ hxB
    obtain ⟨f, hf⟩ := QUTreeLeaf.rootCell_factor (X := Y.st) (X' := X) hR
    exact mem_image.mpr ⟨y.val, hyS, by
      rw [hf y.val, hf x.val, QUTreeLeaf.rootCell_val, QUTreeLeaf.rootCell_val, Y.st.part.cellOf_eq hy]⟩
  · exact windowCells_interval X fun _ _ _ => QPBXR1.winS_contig _ _ _ _

private theorem part_next_refines {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω : Disorder) (L k : ℕ) :
    (St F γ ω L k).part.Refines (St F γ ω L (k + 1)).part :=
  (safeZ_isGated (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L k).1 (F.runAt γ ω L k).2).strong.coarsen

/-- An accepted shell at clock `k` has the same two-child cover and interval
property in every later physical partition, even without choosing a capped root. -/
theorem acceptedShell_windowGeometry {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder} (hω : AJGood.UnitBox ω)
    {k j : ℕ} (hkj : k ≤ j) (a : Weak.AccIx (F.Pr γ ω) (St F γ ω L k)) :
    WindowGeometry (St F γ ω L j) (gChain [genOf (F.Pr γ ω) (runTrees F γ ω L k) a]) []
      (sinfo (F.Pr γ ω) k (F.runAt γ ω L k).1 a.1.1 a.1.2) := by
  have hR : (St F γ ω L k).part.Refines (St F γ ω L j).part := by
    induction j, hkj using Nat.le_induction with
    | base => exact Partition.Refines.refl _
    | succ j _ ih => exact ih.trans (part_next_refines h ω L j)
  exact accepted_geometry (F.Pr γ ω) k _ (QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf)
    (QUTreeCover.cGood_runTrees h hω L k) a hR rfl rfl

/-! A position witness follows the existing tree-link coordinates. A cut
note and a residual have no exposed descendants. The tail of a colleague
list is reached only by moving to child 2. -/

mutual
/-- The shell with tag `σ` occurs at position `q` in the exposed expression at `p`. -/
inductive ShellAt (cut : Note L → Bool) (σ : SInfo L) (q : List ℕ) :
    List ℕ → CEx L → Prop
  | note {p m e} : cut m = false → ShellAt cut σ q p e → ShellAt cut σ q p (.note m e)
  | conj {p T e} : ShellAt cut σ q p e → ShellAt cut σ q p (.conj T e)
  | pinch {p e} : ShellAt cut σ q (p ++ [0]) e → ShellAt cut σ q p (.pinch e)
  | offd {p e} : ShellAt cut σ q (p ++ [0]) e → ShellAt cut σ q p (.offd e)
  | seed {p c s n sh} : ShellAt cut σ q (p ++ [0]) s → ShellAt cut σ q p (.word c s n sh)
  | gens {p c s n sh} : ShellAtG cut σ q (p ++ [1]) (List.ofFn sh) →
      ShellAt cut σ q p (.word c s n sh)
/-- The same position witness in a colleague list. -/
inductive ShellAtG (cut : Note L → Bool) (σ : SInfo L) (q : List ℕ) :
    List ℕ → List (CEx L) → Prop
  | here {p τ c κ e n nums cs rest} : p = q → τ = σ →
      ShellAtG cut σ q p (.shell τ c κ e n nums cs :: rest)
  | prin {p τ c κ e n nums cs rest} : ShellAt cut σ q (p ++ [0]) e →
      ShellAtG cut σ q p (.shell τ c κ e n nums cs :: rest)
  | conns {p τ c κ e n nums cs rest} : ShellAtC cut σ q (p ++ [1]) (List.ofFn cs) →
      ShellAtG cut σ q p (.shell τ c κ e n nums cs :: rest)
  | rest {p e es} : ShellAtG cut σ q (p ++ [2]) es → ShellAtG cut σ q p (e :: es)
/-- The same position witness in a connector list. -/
inductive ShellAtC (cut : Note L → Bool) (σ : SInfo L) (q : List ℕ) :
    List ℕ → List (CEx L) → Prop
  | head {p e es} : ShellAt cut σ q (p ++ [0]) e → ShellAtC cut σ q p (e :: es)
  | rest {p e es} : ShellAtC cut σ q (p ++ [1]) es → ShellAtC cut σ q p (e :: es)
end

/-! We keep the final tree, partition, and queried occurrence fixed while
following the physical records back through creation, release, and rebooking. -/

private structure Query (L : ℕ) where
  X : State L
  root : AT
  cut : Note L → Bool
  cls : List ℕ → Prop
  tag : SInfo L
  pos : List ℕ

namespace Query

private abbrev result (v : Query L) := WindowGeometry v.X v.root v.pos v.tag

private def record (v : Query L) (y : AT) (e : CEx L) : Prop :=
  ∀ p, sub v.root p = some y → TL v.root v.cut v.cls p e →
    ShellAt v.cut v.tag v.pos p e → v.result

private structure Ledger (v : Query L) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, v.record (T.ord i) (e.ord i)
  pend : ∀ i, v.record (T.pend i) (e.pend i)
  atom : ∀ i, v.record (T.atom i) (e.atom i)

variable {v : Query L}

private theorem note {y : AT} {e : CEx L} {m : Note L} (h : v.record y e) :
    v.record y (.note m e) := by
  intro p hp ht hw
  cases hw with
  | note hfalse hw =>
    cases ht with
    | noteCut htrue _ => simp [hfalse] at htrue
    | note _ he _ => exact h p hp he hw

private theorem conj {y : AT} {e : CEx L} {U : Op L} (h : v.record y e) :
    v.record y (.conj U e) := by
  intro p hp ht hw
  cases hw with | conj hw =>
    cases ht with | conj he => exact h p hp he hw

private theorem pinch {y : AT} {e : CEx L} (h : v.record y e) :
    v.record (.split true y) (.pinch e) := by
  intro p hp ht hw
  cases hw with | pinch hw =>
    cases ht with | pinch _ he => exact h _ (QPBXTCSel.sub_child hp 0) he hw

private theorem offd {y : AT} {e : CEx L} (h : v.record y e) :
    v.record (.split false y) (.offd e) := by
  intro p hp ht hw
  cases hw with | offd hw =>
    cases ht with
    | offd _ he => exact h _ (QPBXTCSel.sub_child hp 0) he hw
    | crowd hc _ => rw [hp] at hc; cases hc

private theorem opaqueLeaf {y : AT} {k} {U : Op L} : v.record y (.leaf k U) := by
  intro _ _ _ hw
  cases hw

private theorem residual {y : AT} {lg e n sh D} : v.record y (.res lg e n sh D) := by
  intro _ _ _ hw
  cases hw

private def colleagues (v : Query L) (gs : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub v.root p = some gs → TLG v.root v.cut v.cls p es →
    ShellAtG v.cut v.tag v.pos p es → v.result

private def connectors (v : Query L) (cs : AT) (es : List (CEx L)) : Prop :=
  ∀ p, sub v.root p = some cs → TLC v.root v.cut v.cls p es →
    ShellAtC v.cut v.tag v.pos p es → v.result

private theorem word {ys gs : AT} {c sk iv anchor coef s n sh}
    (hs : v.record ys s) (hg : v.colleagues gs (List.ofFn sh)) :
    v.record (.word c sk iv anchor ys gs) (.word coef s n sh) := by
  intro p hp ht hw
  cases ht with | word _ hseed hgens =>
    cases hw with
    | seed hw => exact hs _ (QPBXTCSel.sub_child hp 0) hseed hw
    | gens hw => exact hg _ (QPBXTCSel.sub_child hp 1) hgens hw

/-- At a paid crowd leaf the tree link cuts the principal note. -/
private theorem crowd {p ms clock iv e} (hp : sub v.root p = some (.leaf .crowd ms clock iv))
    (ht : TL v.root v.cut v.cls p (.offd e)) (hw : ShellAt v.cut v.tag v.pos p (.offd e)) : False := by
  cases ht with
  | offd hs _ => rw [hp] at hs; cases hs
  | crowd _ hc =>
    cases hw with | offd hw =>
      cases hw with | note hn _ => simp [hc] at hn

section Pass

variable {Y : GState L} {T : Trees Y} {e : CExP Y} (P : Params) (k : ℕ)
  (h : v.Ledger T e)

include h

private theorem principal (i : Y.st.ord.idx) :
    v.record (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · intro p hp ht hw
    exact (crowd hp ht hw).elim
  · exact offd (h.ord i)

private theorem connList : ∀ l : List Y.st.aIdx,
    v.connectors (cChain (l.map T.atom)) (l.map e.atom)
  | [], _, _, _, hw => by cases hw
  | _ :: l, p, hp, ht, hw => by
    cases ht with | cons _ he hrest =>
      cases hw with
      | head hw => exact h.atom _ _ (QPBXTCSel.sub_child hp 0) he hw
      | rest hw => exact connList l _ (QPBXTCSel.sub_child hp 1) hrest hw

variable (hb : I1RPShell.Book Y) (hg : QUTreeCover.CGood T) (hR : Y.st.part.Refines v.X.part)

include hb hg hR

private theorem genList : ∀ l : List (Weak.AccIx P Y.st),
    v.colleagues (gChain (l.map (genOf P T))) (l.map (cshellEx P k e))
  | [], _, _, _, hw => by cases hw
  | a :: l, p, hp, ht, hw => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    change ShellAtG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at hw
    cases ht with | cons _ hpr hcs hrest =>
      cases hw with
      | here hpos htag =>
        change WindowGeometry v.X v.root v.pos v.tag
        rw [← hpos, ← htag]
        exact accepted_geometry P k T hb hg a hR (QPBXTCSel.sub_child hp 0) (QPBXTCSel.sub_child hp 1)
      | prin hw => exact principal P h _ _ (QPBXTCSel.sub_child hp 0) hpr hw
      | conns hw =>
        rw [QPBXTCLink.ofFn_get_map] at hcs hw
        exact connList h _ _ (QPBXTCSel.sub_child hp 1) hcs hw
      | rest hw => exact genList l _ (QPBXTCSel.sub_child hp 2) hrest hw

private theorem gens {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    v.colleagues (gensOf P T w) (List.ofFn fun i => cshellEx P k e (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  exact genList P k h hb hg hR _

omit hb hg hR in
private theorem seed (s : Weak.Seed P Y.st) : v.record (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i, kind⟩, _⟩ := s
  cases kind
  · exact h.ord i
  · exact pinch (h.ord i)
  · exact offd (h.ord i)
  · exact residual
  · exact h.ord i

private theorem passWord (w : Weak.Word P Y.st) : v.record (wordT P T w) (cwordEx P k e w) :=
  word (seed P k h _) (gens P k h hb hg hR _)

private theorem pass : v.Ledger (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact note (h.ord i.1)
    · exact note (passWord P k h hb hg hR w.1)
  pend := by
    rintro ((q | i | w | w) | z)
    · exact note (h.pend q)
    · exact note residual
    · exact note (passWord P k h hb hg hR w.1)
    · exact note (word (h.pend w.seed) (gens P k h hb hg hR w.shells))
    · exact note (word residual (gens P k h hb hg hR z.shells))
  atom := by
    rintro (a | i)
    · exact note (h.atom a)
    · exact note (pinch (h.ord i.1))

end Pass

private theorem step {Y : GState L} {T : Trees Y} {e : CExP Y} (g : GData Y) (h : v.Ledger T e) :
    v.Ledger (stepTrees g T) (e.step g) where
  ord := by
    rintro (i | q)
    · exact note (conj (h.ord i))
    · exact note (conj (h.pend q.1))
  pend q := note (conj (h.pend q.1))
  atom := by
    rintro (a | τ)
    · exact note (h.atom a.1)
    · exact note opaqueLeaf

private theorem start (Y : GState L) : v.Ledger (startTrees Y) (CExP.start Y) :=
  ⟨fun _ => note opaqueLeaf, fun _ => note opaqueLeaf, fun _ => note opaqueLeaf⟩

private theorem run {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder} (hω : AJGood.UnitBox ω) :
    ∀ k, (St F γ ω L k).part.Refines v.X.part →
      v.Ledger (runTrees F γ ω L k) (texCAt F γ ω L k)
  | 0, _ => start _
  | k + 1, hnext => by
    have hR := (part_next_refines h ω L k).trans hnext
    exact step _ (pass (F.Pr γ ω) k (run h hω k hR)
      (QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf) (QUTreeCover.cGood_runTrees h hω L k) hR)

end Query

/-- At every exposed shell of a legal root record, its projected window is an
interval covered by leaves below the shell's principal and connectors. The
tree link can use any cut and any class of stop positions. -/
theorem exposedShell_windowGeometry {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder} (hω : AJGood.UnitBox ω)
    {j : ℕ} (i : (St F γ ω L j).ord.idx) {cut : Note L → Bool} {cls : List ℕ → Prop}
    (ht : TL (QPBXY.rootT F γ L ω j i) cut cls [] ((texCAt F γ ω L j).ord i))
    {σ : SInfo L} {q : List ℕ} (hw : ShellAt cut σ q [] ((texCAt F γ ω L j).ord i)) :
    WindowGeometry (St F γ ω L j) (QPBXY.rootT F γ L ω j i) q σ := by
  let v : Query L := ⟨St F γ ω L j, QPBXY.rootT F γ L ω j i, cut, cls, σ, q⟩
  exact (Query.run (v := v) h hω j (Partition.Refines.refl _)).ord i [] rfl ht hw

/-- L5(a,b) inside a capped F3 principal, for each exposed occurrence under
the physical tree-link cut. No terminal-shell test is needed. -/
theorem exposedShell_windowGeometry_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {σ : SInfo L} {p : List ℕ}
    (hw : ShellAt (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3) L ω j i t) σ p []
      ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i)) :
    WindowGeometry (St (QXFinal3.F3 P q) γ ω L j) (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) p σ :=
  exposedShell_windowGeometry (QXFinal.legal_X P.densityBound hγ) hf.1 i
    (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf) hw

section Entries

open QPLiveM
variable {root : AT} {cut : Note L → Bool} {cls : List ℕ → Prop}

/-- Only the window and its creation clock are read from the ledger entry. -/
private abbrev Traced (x : Ent L) (A : SInfo L → List ℕ → Prop) : Prop :=
  ∃ σ q, σ.S = x.1 ∧ σ.clock = x.2.1 ∧ A σ q

private theorem Traced.map {x : Ent L} {A B : SInfo L → List ℕ → Prop}
    (h : Traced x A) (f : ∀ {σ q}, A σ q → B σ q) : Traced x B := by
  obtain ⟨σ, q, hs, hc, hw⟩ := h
  exact ⟨σ, q, hs, hc, f hw⟩

private theorem traceRecord {p e} (ht : TL root cut cls p e) :
    ∀ {fr b x}, x ∈ liveList cut fr b e → Traced x fun σ q => ShellAt cut σ q p e := by
  refine TL.rec
    (motive_1 := fun p e _ => ∀ {fr b x}, x ∈ liveList cut fr b e →
      Traced x fun σ q => ShellAt cut σ q p e)
    (motive_2 := fun p es _ => ∀ {e fr b x}, e ∈ es → x ∈ liveList cut fr b e →
      Traced x fun σ q => ShellAtG cut σ q p es)
    (motive_3 := fun p es _ => ∀ {e fr b x}, e ∈ es → x ∈ liveList cut fr b e →
      Traced x fun σ q => ShellAtC cut σ q p es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro _ _ _ hc _ _ _ _ hx
    simp [liveList, hc] at hx
  · intro _ _ _ hc _ _ ih _ _ _ hx
    simp only [liveList, hc, Bool.false_eq_true, ite_false] at hx
    exact (ih hx).map (fun h => .note hc h)
  · intro _ _ _ _ ih _ _ _ hx
    exact (ih hx).map (fun h => .conj h)
  · intro _ _ _ _ _ _ _ _ _ hx
    simp [liveList] at hx
  · intro _ _ _ _ _ _ _ _ _ hx
    simp [liveList] at hx
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hx
    simp [liveList] at hx
  · intro _ _ _ _ _ ih _ _ _ hx
    exact (ih hx).map (fun h => .pinch h)
  · intro _ _ _ _ _ ih _ _ _ hx
    exact (ih hx).map (fun h => .offd h)
  · intro _ _ _ _ _ hc _ _ _ hx
    simp [liveList, hc] at hx
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs ihg _ _ _ hx
    simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
    rcases hx with hx | ⟨_, ⟨i, rfl⟩, hx⟩
    · exact (ihs hx).map (fun h => .seed h)
    · exact (ihg (List.mem_ofFn.mpr ⟨i, rfl⟩) hx).map (fun h => .gens h)
  · intro _ _ _ _ _ _ he
    cases he
  · intro p σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp ihc ihr e _ _ _ he hx
    rcases List.mem_cons.mp he with rfl | he
    · simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with (hx | hx) | ⟨_, ⟨i, rfl⟩, hx⟩
      · split_ifs at hx
        · cases hx
        · obtain rfl := List.mem_singleton.mp hx
          exact ⟨σ, p, rfl, rfl, .here rfl rfl⟩
      · exact (ihp hx).map (fun h => .prin h)
      · exact (ihc (List.mem_ofFn.mpr ⟨i, rfl⟩) hx).map (fun h => .conns h)
    · exact (ihr he hx).map (fun h => .rest h)
  · intro _ _ _ _ _ _ he
    cases he
  · intro _ _ _ _ _ _ _ _ ihh ihr _ _ _ _ he hx
    rcases List.mem_cons.mp he with rfl | he
    · exact (ihh hx).map (fun h => .head h)
    · exact (ihr he hx).map (fun h => .rest h)

/-- Each member of the existing live list for a capped F3 shell has an
exposed position with its window and creation clock. Both geometric
conclusions hold at that position. -/
theorem liveEntry_windowGeometry_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {x : Ent L}
    (hx : x ∈ lstAt (QPBXTCLink.YRuleF3CO γ) L ω j i t) :
    ∃ (σ : SInfo L) (p : List ℕ), σ.S = x.1 ∧ σ.clock = x.2.1 ∧
      ShellAt (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3) L ω j i t) σ p []
        ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i) ∧
      WindowGeometry (St (QXFinal3.F3 P q) γ ω L j) (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) p σ := by
  unfold lstAt texShellAtC rootC at hx
  simp only [liveList, Bool.true_or, ite_true, List.nil_append, List.mem_append, List.mem_flatten,
    List.mem_ofFn] at hx
  rcases hx with hx | ⟨_, ⟨_, rfl⟩, hx⟩
  · obtain ⟨σ, p, hs, hc, hw⟩ := traceRecord (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf) hx
    exact ⟨σ, p, hs, hc, hw, exposedShell_windowGeometry_F3 hγ i t hf hw⟩
  · simp at hx

end Entries

end QPCodex
