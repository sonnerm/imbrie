import imbrie.QRM7LL
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree
import imbrie.QRL6

/-! # QRM7W7TB · W7OwnStop piece 2: shells under a leaf of the actual tree have their windows in the leaf's sites

Round of 2026-12-09 (W7OwnStop by the twin-lemma route). Log: `QR_M7_W7OWN_log.md` §1. New file.

**Result (`w7t_occ`, unconditional, legal run, unit box).** A shell occurrence `ShO (rootE …) [] q σ` is either a
`gcons` node of `rootT` at `q` whose principal part has a leaf (so `below rootT (q ++ [0])` is nonempty,
`w7t_occ_below`), or it lies strictly below a leaf `p'` of `rootT` whose creation sites `iv` contain every window
site of `σ` (`WinSub σ iv`).

**Route.** A joint match `TW` of trees and connector-exposing expressions (the structure of `QRM7LL.TF`) whose leaf
clause says: every shell occurrence of the expression matched with the leaf has its window sites in the leaf's
`iv`. Only crowd leaves (`prinT` of a crowded `g`, matched with `.offd (e.ord g)`) carry exposed shells; there the
clause is `QPBXTCRows.CGood` (every exposed shell of `e.ord g` has its windows in the hull of `sitesN (book g)`,
`cgood_texCAt`) plus `Book` (the booking of `g` is an interval of cells, so the hull of its sites is its sites).
Residual, start and table leaves are matched with `res`/`leaf` expressions, which expose no shell. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXT QPBXTC

namespace QRM7

open PX.FH QUBxTree QRL6

variable {L : ℕ}

/-! ## 1. Window sites and exposed shells -/

/-- **The window sites of `σ` lie in `S`.** -/
def WinSub (σ : SInfo L) (S : Finset ℕ) : Prop := ∀ y : ℕ, WinFoot σ (y : ℤ) → y ∈ S

/-- An exposed shell (`CWin`) predicate holds at every shell occurrence. -/
theorem w7t_cwin_shO {SO : SInfo L → Prop} {e : CEx L} {p q : List ℕ} {σ : SInfo L}
    (h : ShO e p q σ) : QPBXTCRows.CWin SO e → SO σ :=
  @ShO.rec L
    (fun e _ _ σ _ => QPBXTCRows.CWin SO e → SO σ)
    (fun l _ _ σ _ => (∀ s ∈ l, QPBXTCRows.CWin SO s) → SO σ)
    (fun l _ _ σ _ => (∀ s ∈ l, QPBXTCRows.CWin SO s) → SO σ)
    (fun _ ih hc => ih hc)
    (fun _ ih hc => ih hc)
    (fun _ ih hc => ih hc)
    (fun _ ih hc => ih hc)
    (fun _ ih hc => ih hc.1)
    (fun _ ih hc => ih fun s hs => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs
      exact hc.2 k)
    (fun hc => (hc _ List.mem_cons_self).1)
    (fun _ ih hc => ih (hc _ List.mem_cons_self).2.1)
    (fun _ ih hc => ih fun s hs => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs
      exact (hc _ List.mem_cons_self).2.2 k)
    (fun _ ih hc => ih fun s hs => hc s (List.mem_cons_of_mem _ hs))
    (fun _ ih hc => ih (hc _ List.mem_cons_self))
    (fun _ ih hc => ih fun s hs => hc s (List.mem_cons_of_mem _ hs))
    _ _ _ _ h

/-- Windows in the hull of the sites of a booking have their sites in the booking. -/
theorem w7t_winSub_of_hull {X : State L} {B : Finset (Fin X.part.n)} (hB : X.part.IsBooking B)
    {σ : SInfo L} (h : ∀ I ∈ σ.wins, QUBxRowsSrc.WinIn I (sitesN X B)) : WinSub σ (sitesN X B) := by
  rintro y ⟨I, hI, hy1, hy2⟩
  obtain ⟨a, ha, b, hb, h1, h2⟩ := h I hI
  have hint := X.part.phys_interval hB
  obtain ⟨s', hs', hbs⟩ := Finset.mem_image.1 hb
  obtain ⟨s, hs, has⟩ := Finset.mem_image.1 ha
  have hyL : y < L := by have := s'.2; omega
  refine Finset.mem_image.2 ⟨⟨y, hyL⟩, hint s s' ⟨y, hyL⟩ hs hs' ?_ ?_, rfl⟩
  · rw [Fin.le_def]; simp only; omega
  · rw [Fin.le_def]; simp only; omega

/-- No shell occurrence in a residual. -/
theorem w7t_no_res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} {p q : List ℕ}
    {σ : SInfo L} : ¬ ShO (.res lg e n sh D) p q σ := by
  intro h; cases h

/-- No shell occurrence in an opaque leaf. -/
theorem w7t_no_leaf {k : LeafKind} {X : Op L} {p q : List ℕ} {σ : SInfo L} : ¬ ShO (.leaf k X) p q σ := by
  intro h; cases h

/-! ## 2. The joint match with the leaf clause -/

/-- The leaf clause: every shell occurrence of `e` has its window sites in `iv`. -/
def LeafW (iv : Finset ℕ) (e : CEx L) : Prop := ∀ p q σ, ShO e p q σ → WinSub σ iv

mutual
/-- **The joint match with the window-in-leaf clause** (the structure of `QRM7LL.TF`). -/
inductive TW : AT → CEx L → Prop
  | leaf {k : LK} {ms c : ℕ} {iv : Finset ℕ} {e : CEx L} : LeafW iv e → TW (.leaf k ms c iv) e
  | note {y : AT} {m : Note L} {e : CEx L} : TW y e → TW y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TW y e → TW y (.conj T e)
  | pinch {y : AT} {e : CEx L} : TW y e → TW (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TW y e → TW (.split false y) (.offd e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} : TW ys s → TWG gs (List.ofFn sh) → TW (.word c' sk iv x ys gs) (.word c s n sh)
/-- Colleague lists. -/
inductive TWG : AT → List (CEx L) → Prop
  | nil : TWG .gnil []
  | cons {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TW pr prin → TWC csT (List.ofFn cs) → TWG r rest →
        TWG (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- Connector lists. -/
inductive TWC : AT → List (CEx L) → Prop
  | nil : TWC .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} : TW y e → TWC r rest → TWC (.ccons y r) (e :: rest)
end

/-- Every tree matched with a coefficient expression has a leaf. -/
theorem w7t_lpos : ∀ {y : AT} {e : CEx L}, TW y e → (QUY1Tree.lpos y).Nonempty
  | _, _, .leaf _ => ⟨[], by simp [QUY1Tree.lpos]⟩
  | _, _, .note h => w7t_lpos h
  | _, _, .conj h => w7t_lpos h
  | _, _, .pinch h => by
      obtain ⟨l, hl⟩ := w7t_lpos h
      exact ⟨0 :: l, by simp [QUY1Tree.lpos, hl]⟩
  | _, _, .offd h => by
      obtain ⟨l, hl⟩ := w7t_lpos h
      exact ⟨0 :: l, by simp [QUY1Tree.lpos, hl]⟩
  | _, _, .word h _ => by
      obtain ⟨l, hl⟩ := w7t_lpos h
      exact ⟨0 :: l, by simp [QUY1Tree.lpos, hl]⟩

/-! ## 3. Navigation -/

/-- The navigation conclusion. -/
def ConclW (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧ (QUY1Tree.lpos pr).Nonempty) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv,
      QUY1Tree.sub t p' = some (.leaf k ms c iv) ∧ WinSub σ iv

theorem w7t_conclW_leaf {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h1 : p <+: q)
    (h2 : p.length < q.length) (hw : WinSub σ iv) : ConclW t q σ :=
  Or.inr ⟨p, h1, h2, _, _, _, _, hs, hw⟩

theorem w7t_conclW_leaf1 {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} {b : ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h : p ++ [b] <+: q)
    (hw : WinSub σ iv) : ConclW t q σ := by
  refine w7t_conclW_leaf hs ((List.prefix_append _ _).trans h) ?_ hw
  have := h.length_le
  simp at this
  omega

theorem w7t_nav {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    ∀ (y t : AT), TW y e → QUY1Tree.sub t p = some y → ConclW t q σ :=
  @ShO.rec L
    (fun e p q σ _ => ∀ (y t : AT), TW y e → QUY1Tree.sub t p = some y → ConclW t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TWG y l → QUY1Tree.sub t p = some y → ConclW t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TWC y l → QUY1Tree.sub t p = some y → ConclW t q σ)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf hs (QRL6V2CLink.shO_prefix h') (QRL6V2C.shO_len h') (hw _ _ _ (.note h'))
      | note hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf hs (QRL6V2CLink.shO_prefix h') (QRL6V2C.shO_len h') (hw _ _ _ (.conj h'))
      | conj hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf1 hs (QRL6V2CLink.shO_prefix h') (hw _ _ _ (.pinch h'))
      | pinch hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf1 hs (QRL6V2CLink.shO_prefix h') (hw _ _ _ (.offd h'))
      | offd hT' => exact ih _ t hT' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf1 hs (QRL6V2CLink.shO_prefix h') (hw _ _ _ (.seed h'))
      | word hs' _ => exact ih _ t hs' (QRL6V2CLink.sub_snoc hs rfl))
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf hw => exact w7t_conclW_leaf1 hs (QRL6V2C.shOG_prefix h') (hw _ _ _ (.gens h'))
      | word _ hg => exact ih _ t hg (QRL6V2CLink.sub_snoc hs rfl))
    (fun y t hT hs => by
      cases hT with
      | cons hpr _ _ => exact Or.inl ⟨_, _, _, _, _, _, hs, w7t_lpos hpr⟩)
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hpr _ _ => exact ih _ t hpr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hcs _ => exact ih _ t hcs (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ _ hr => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons hy _ => exact ih _ t hy (QRL6V2CLink.sub_snoc hs rfl))
    (fun _ ih y t hT hs => by
      cases hT with
      | cons _ hr => exact ih _ t hr (QRL6V2CLink.sub_snoc hs rfl))
    _ _ _ _ h

/-! ## 4. The invariant along the run -/

structure TWInv {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TW (T.ord i) (e.ord i)
  pend : ∀ q, TW (T.pend q) (e.pend q)
  atom : ∀ a, TW (T.atom a) (e.atom a)

theorem w7t_twc_map {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TW (f a) (g a)) :
    ∀ l : List α, TWC (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (w7t_twc_map f g h l)

theorem w7t_leafW_res {iv : Finset ℕ} {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} :
    LeafW iv (.res lg e n sh D) :=
  fun _ _ _ h => absurd h w7t_no_res

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)

/-- **The crowd clause at a state**: every shell occurrence of a record's expression has its window sites in
the record's booking sites. -/
def CrowdW : Prop := ∀ i, LeafW (sitesN Y.st (Y.st.ord.entry i).book) (e.ord i)

theorem w7t_prin (hC : CrowdW e) (hT : TWInv T e) (i : Y.st.ord.idx) :
    TW (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact .leaf fun p q σ h => by
      cases h with
      | offd h' => exact hC i _ _ _ h'
  · exact .offd (hT.ord i)

theorem w7t_gens (hC : CrowdW e) (hT : TWInv T e) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    TWG (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  generalize List.ofFn w = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    show TWG (.gcons _ _ _ _ _ _) (cshExC P j e _ a.1.1 a.1.2 :: _)
    refine .cons (w7t_prin P T e hC hT a.1.1) ?_ ih
    show TWC (cChain (a.1.2.conns.map T.atom))
      (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
    rw [QPBXTCLink.ofFn_get_map a.1.2.conns e.atom]
    exact w7t_twc_map _ _ hT.atom _

theorem w7t_seed (hT : TWInv T e) (s : Weak.Seed P Y.st) :
    TW (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hT.ord i
  · exact .pinch (hT.ord i)
  · exact .offd (hT.ord i)
  · exact .leaf w7t_leafW_res
  · exact hT.ord i

theorem w7t_word (hC : CrowdW e) (hT : TWInv T e) (w : Weak.Word P Y.st) :
    TW (wordT P T w) (cwordEx P j e w) :=
  .word (w7t_seed P j T e hT w.2.1.1) (w7t_gens P j T e hC hT w.2.1.2)

theorem w7t_pass (hC : CrowdW e) (hT : TWInv T e) :
    TWInv (passTrees P T) (e.pass P j) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | w
    · exact hT.ord i.1
    · exact w7t_word P j T e hC hT w.1
  pend := fun x => by
    refine .note ?_
    rcases x with ((q | i | w | w) | z)
    · exact hT.pend q
    · exact .leaf w7t_leafW_res
    · exact w7t_word P j T e hC hT w.1
    · exact .word (hT.pend w.seed) (w7t_gens P j T e hC hT w.shells)
    · exact .word (.leaf w7t_leafW_res) (w7t_gens P j T e hC hT z.shells)
  atom := fun x => by
    refine .note ?_
    rcases x with a | i
    · exact hT.atom a
    · exact .pinch (hT.ord i.1)

end Pass

theorem w7t_step {Z : GState L} (g : GData Z) {T : Trees Z} {e : CExP Z} (hT : TWInv T e) :
    TWInv (stepTrees g T) (e.step g) where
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
    · exact .leaf fun _ _ _ h => absurd h w7t_no_leaf

theorem w7t_start (Y0 : GState L) : TWInv (startTrees Y0) (CExP.start Y0) :=
  ⟨fun _ => .note (.leaf fun _ _ _ h => absurd h w7t_no_leaf),
    fun _ => .note (.leaf fun _ _ _ h => absurd h w7t_no_leaf),
    fun _ => .note (.leaf fun _ _ _ h => absurd h w7t_no_leaf)⟩

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The crowd clause along the canonical run** (`CGood` and `Book`). -/
theorem w7t_crowdW (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : CrowdW (texCAt F γ ω L j) := by
  intro i p q σ hs
  have hG := (QPBXTCRows.cgood_texCAt h hω L j).ord i
  have hb : I1RPShell.Book (F.runAt γ ω L j).1 := QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L j).1.wf
  exact w7t_winSub_of_hull (hb.ord i) (w7t_cwin_shO hs hG).2

/-- **The window-in-leaf match along the canonical run.** -/
theorem w7t_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) :
    ∀ j, TWInv (runTrees F γ ω L j) (texCAt F γ ω L j)
  | 0 => w7t_start _
  | j + 1 => by
    have ih := w7t_canon h hω L j
    have hp := w7t_pass (F.Pr γ ω) j _ _ (w7t_crowdW h hω L j) ih
    exact w7t_step _ hp

/-- **Piece 2 (unconditional).** A shell occurrence of the root expression is a `gcons` node of `rootT` whose
principal has a leaf, or lies strictly below a leaf of `rootT` whose sites contain its window sites. -/
theorem w7t_occ (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    ConclW (QPBXY.rootT F γ L ω j i) q σ :=
  w7t_nav hs _ _ ((w7t_canon h hω L j).ord i) rfl

/-- **Piece 2, in the form used by the twin argument**: the principal of an occurrence has a leaf, or the
occurrence lies strictly below a leaf `p'` of `rootT` whose sites contain its window sites. -/
theorem w7t_occ_below (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty ∨
      ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv,
        QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p' = some (.leaf k ms c iv) ∧ WinSub σ iv := by
  rcases w7t_occ h hω hs with ⟨d, iv, x, pr, csT, r, hq, l, hl⟩ | hr
  · left
    have hpr := QRL6V2CLink.sub_snoc (c := pr) (i := 0) hq rfl
    rw [QUY1Tree.below_eq hpr]
    exact ⟨_, Finset.mem_image_of_mem _ hl⟩
  · exact Or.inr hr

end Canon

end QRM7
