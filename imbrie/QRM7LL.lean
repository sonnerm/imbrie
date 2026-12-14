import imbrie.QRL6V2C2
import imbrie.QRM7W8
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QPBXTCCls
import imbrie.QUBxTree
import imbrie.QUTreeCover
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkRun
import imbrie.QRL6

/-! # QRM7LL: LEAF LINK (S1), the leaves below the principal of a shell occurrence are footprint sites

**Result (`ll_below_cells`, unconditional, legal run, unit box).** For a shell occurrence
`ShO (rootE F γ L ω j i) [] q σ` of the root expression there is a finite set `A` of sites, every one a
window site of `σ` (`WinFoot σ`, which is `FootN σ` since FootN was re-frozen window-only), such that for every
site map `ρ` (in particular `QUY1Tree.rootCell (St …)`) the root cells of the leaves below `q ++ [0]` are
contained in `ρ '' A`:
`(below rootT (q ++ [0])).biUnion (leafCells rootT ρ) ⊆ A.image ρ`.
(`A = lsites` of the principal part at `q ++ [0]`, or `∅` when `q` lies strictly below a leaf.)
Pointwise: `ll_leafIv_foot`, every site of `leafIv rootT l`, `l ∈ below rootT (q ++ [0])`, is `FootN σ`.

**Why a new invariant.** The existing run clause `GC` (`QRL6V2C2`) says the leaf sites of the principal lie in
`iv`, the booking `Σ_t` *as a set of sites*, and that the windows lie in the hull of `iv`; it does not tie `iv` to
the windows `σ.wins` (the wrong direction: hull of `iv` ⊇ windows, not windows ⊇ `iv`), and the tree match
`TM` only links the stamp and the shell through the grade. Here a footprint-valued clause is carried through the
run in place of `GC`: `TF/TFG/TFC` (the structural match of `QRL6V2C2.TW` without the partition, with the clause
"`lsites pr ⊆ WinFoot σ`" at a colleague). At creation it is `NGood.ord` (the principal's leaf sites lie in the
booking `sitesN book`) and `QRM7.book_sub_wins` (every window contains the booking). The clause does not mention
the partition, so it persists through the coarsening steps unchanged. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPBXM QPT2Cover QPBXT QPBXTC

namespace QRM7

open QPBXTCCls QUBxTree QUTreeCover QPBXTCLink QRL6 QRL6V2C

variable {L : ℕ}

/-- **Window sites** of a node: the sites of its row windows (the footprint `FootN`, windows only; stated here
independently of `FootN`'s exact form, `ll_footN` converts). -/
def WinFoot (σ : SInfo L) (x : ℤ) : Prop := ∃ I ∈ σ.wins, InIv I x

/-! ## 1. The footprint-valued joint match -/

mutual
/-- **The joint match with the footprint clause** (structural; any expression over a leaf). -/
inductive TF : AT → CEx L → Prop
  | leaf {k : LK} {ms c : ℕ} {iv : Finset ℕ} {e : CEx L} : TF (.leaf k ms c iv) e
  | note {y : AT} {m : Note L} {e : CEx L} : TF y e → TF y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TF y e → TF y (.conj T e)
  | pinch {y : AT} {e : CEx L} : TF y e → TF (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TF y e → TF (.split false y) (.offd e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} : TF ys s → TFG gs (List.ofFn sh) → TF (.word c' sk iv x ys gs) (.word c s n sh)
/-- Colleague lists. -/
inductive TFG : AT → List (CEx L) → Prop
  | nil : TFG .gnil []
  | cons {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TF pr prin → TFC csT (List.ofFn cs) → TFG r rest → (∀ y ∈ lsites pr, WinFoot σ (y : ℤ)) →
        TFG (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- Connector lists. -/
inductive TFC : AT → List (CEx L) → Prop
  | nil : TFC .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} : TF y e → TFC r rest → TFC (.ccons y r) (e :: rest)
end

/-! ## 2. Navigation -/

/-- The navigation conclusion. -/
def ConclF (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧
      ∀ y ∈ lsites pr, WinFoot σ (y : ℤ)) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv, QUY1Tree.sub t p' = some (.leaf k ms c iv)

theorem conclF_leaf {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h1 : p <+: q)
    (h2 : p.length < q.length) : ConclF t q σ :=
  Or.inr ⟨p, h1, h2, _, _, _, _, hs⟩

theorem conclF_leaf1 {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} {b : ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h : p ++ [b] <+: q) :
    ConclF t q σ := by
  refine conclF_leaf hs ((List.prefix_append _ _).trans h) ?_
  have := h.length_le
  simp at this
  omega

theorem navF {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    ∀ (y t : AT), TF y e → QUY1Tree.sub t p = some y → ConclF t q σ :=
  @ShO.rec L
    (fun e p q σ h => ∀ (y t : AT), TF y e → QUY1Tree.sub t p = some y → ConclF t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TFG y l → QUY1Tree.sub t p = some y → ConclF t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TFC y l → QUY1Tree.sub t p = some y → ConclF t q σ)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf hs (QRL6V2CLink.shO_prefix h') (shO_len h')
      | note hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf hs (QRL6V2CLink.shO_prefix h') (shO_len h')
      | conj hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | pinch hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | offd hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf1 hs (QRL6V2CLink.shO_prefix h')
      | word hs' _ => exact ih _ t hs' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf1 hs (shOG_prefix h')
      | word _ hg => exact ih _ t hg (QRL6V2CLink.sub_snoc hs rfl))
    (fun y t hT hs => by
      cases hT with
      | cons _ _ _ hg => exact Or.inl ⟨_, _, _, _, _, _, hs, hg⟩)
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hpr _ _ _ => exact ih _ t hpr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hcs _ _ => exact ih _ t hcs (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ _ hr _ => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hy _ => exact ih _ t hy (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hr => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    _ _ _ _ h

/-! ## 3. The invariant along the run -/

structure TFInv {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TF (T.ord i) (e.ord i)
  pend : ∀ q, TF (T.pend q) (e.pend q)
  atom : ∀ a, TF (T.atom a) (e.atom a)

theorem tfc_map {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TF (f a) (g a)) :
    ∀ l : List α, TFC (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (tfc_map f g h l)

section Pass
variable (P : Params) (j : ℕ) {ω : Disorder} {Y : GState L} (T : Trees Y) (e : CExP Y)

/-- **The footprint clause at a new colleague**: the leaf sites of the principal part are contact sites of the
shell's tag. -/
theorem ff_gen (hN : QPBXTCCover.NGood T) (a : Weak.AccIx P Y.st) :
    ∀ y ∈ lsites (genOf P T a).pr, WinFoot (sinfo P j Y a.1.1 a.1.2) (y : ℤ) := by
  intro y hy
  have hs : y ∈ sitesN Y.st (Y.st.ord.entry a.1.1).book := by
    simp only [genOf, prinT] at hy
    split_ifs at hy
    · exact hy
    · exact (hN.ord a.1.1).1 hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
  have hz' : z ∈ Y.st.part.phys (Y.st.ord.entry a.1.1).book := hz
  have hne : ((sinfo P j Y a.1.1 a.1.2).wins).length ≠ 0 := by
    have := a.1.2
    show ((QPBXT.depths a.1.2).map _).length ≠ 0
    rw [List.length_map]
    cases a.1.2 <;> simp [QPBXT.depths]
  obtain ⟨I, hI⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
  have := QRM7.book_sub_wins P j Y a.1.1 a.1.2 I hI z hz'
  exact ⟨I, hI, this⟩

theorem tf_prin (hT : TFInv T e) (i : Y.st.ord.idx) :
    TF (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact .leaf
  · exact .offd (hT.ord i)

theorem tfg_gens (hN : QPBXTCCover.NGood T) (hT : TFInv T e) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    TFG (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  generalize List.ofFn w = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    show TFG (.gcons _ _ _ _ _ _) (cshExC P j e _ a.1.1 a.1.2 :: _)
    refine .cons (tf_prin P T e hT a.1.1) ?_ ih (ff_gen P j T hN a)
    show TFC (cChain (a.1.2.conns.map T.atom))
      (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
    rw [ofFn_get_map a.1.2.conns e.atom]
    exact tfc_map _ _ hT.atom _

theorem tf_seed (hT : TFInv T e) (s : Weak.Seed P Y.st) :
    TF (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hT.ord i
  · exact .pinch (hT.ord i)
  · exact .offd (hT.ord i)
  · exact .leaf
  · exact hT.ord i

theorem tf_word (hN : QPBXTCCover.NGood T) (hT : TFInv T e) (w : Weak.Word P Y.st) :
    TF (wordT P T w) (cwordEx P j e w) :=
  .word (tf_seed P j T e hT w.2.1.1) (tfg_gens P j T e hN hT w.2.1.2)

theorem tf_pass (hN : QPBXTCCover.NGood T) (hT : TFInv T e) :
    TFInv (passTrees P T) (e.pass P j) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | w
    · exact hT.ord i.1
    · exact tf_word P j T e hN hT w.1
  pend := fun x => by
    refine .note ?_
    rcases x with ((q | i | w | w) | z)
    · exact hT.pend q
    · exact .leaf
    · exact tf_word P j T e hN hT w.1
    · exact .word (hT.pend w.seed) (tfg_gens P j T e hN hT w.shells)
    · exact .word .leaf (tfg_gens P j T e hN hT z.shells)
  atom := fun x => by
    refine .note ?_
    rcases x with a | i
    · exact hT.atom a
    · exact .pinch (hT.ord i.1)

end Pass

theorem tf_step {Z : GState L} (g : GData Z) {T : Trees Z} {e : CExP Z} (hT : TFInv T e) :
    TFInv (stepTrees g T) (e.step g) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | q
    · exact .conj (hT.ord i)
    · exact .conj (hT.pend q.1)
  pend := fun q => .note (.conj (hT.pend q.1))
  atom := fun x => by
    refine .note ?_
    rcases x with a | τ
    · exact hT.atom a.1
    · exact .leaf

theorem tf_start (Y0 : GState L) : TFInv (startTrees Y0) (CExP.start Y0) :=
  ⟨fun _ => .note .leaf, fun _ => .note .leaf, fun _ => .note .leaf⟩

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The footprint match along the canonical run** (legal run, unit box). -/
theorem tf_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) :
    ∀ j, TFInv (runTrees F γ ω L j) (texCAt F γ ω L j)
  | 0 => tf_start _
  | j + 1 => by
    have ih := tf_canon h hω L j
    have hp := tf_pass (F.Pr γ ω) j _ _ (QPBXTCCover.nGood_runTrees h hω L j) ih
    exact tf_step _ hp

/-- **S1, leaf link (unconditional).** For a shell occurrence of the root expression at `q`, the root cells of
the leaves below `q ++ [0]` are those of a set `A` of footprint sites of `σ`. -/
theorem ll_below_cells (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    ∃ A : Finset ℕ, (∀ y ∈ A, WinFoot σ (y : ℤ)) ∧ ∀ ρ : ℕ → ℕ,
      (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).biUnion
        (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) ρ) ⊆ A.image ρ := by
  rcases navF hs _ _ ((tf_canon h hω L j).ord i) rfl with ⟨d, iv, x, pr, csT, r, hq, hg⟩ |
      ⟨p', hp', hlt, k, ms, c, iv, hleaf⟩
  · refine ⟨lsites pr, hg, fun ρ => ?_⟩
    exact Finset.subset_of_eq
      (QPBXTCCover.below_cells _ (q ++ [0]) pr (QRL6V2CLink.sub_snoc hq rfl) ρ)
  · have : p'.length < (q ++ [0]).length := by simp; omega
    have he : QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0]) = ∅ :=
      QRL6V2CLink.below_empty_of_leaf hleaf (hp'.trans (List.prefix_append _ _)) this
    exact ⟨∅, by simp, fun ρ => by rw [he]; simp⟩

/-- **S1, pointwise**: every site of a leaf below `q ++ [0]` is a footprint site of `σ`. -/
theorem ll_leafIv_foot (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    ∀ l ∈ QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0]),
      ∀ y ∈ QUY1Tree.leafIv (QPBXY.rootT F γ L ω j i) l, WinFoot σ (y : ℤ) := by
  obtain ⟨A, hA, hc⟩ := ll_below_cells h hω hs
  intro l hl y hy
  have : (id y) ∈ (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).biUnion
      (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) id) :=
    Finset.mem_biUnion.2 ⟨l, hl, by simp [QUY1Tree.leafCells, hy]⟩
  obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (hc id this)
  simp only [id] at he
  exact he ▸ hA a ha

end Canon

end QRM7
