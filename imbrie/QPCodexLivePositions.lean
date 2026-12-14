import imbrie.QPBXEncFRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPCodexLiveWindowF3
import imbrie.QPCodexRunCellF3
import imbrie.QPLiveMPly
import imbrie.QPLiveMRed
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # Active shell occurrences in the capped F3 principal

Colleagues share an enclosing clock, and each occurs at its own node of the
colleague chain. The leaves of a colleague's principal and connectors exclude
the tail of this chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW QPRun QPT2Cover
open QPBXM QPBXT QPBXTC QUBxTree QUY1Tree QPLiveM QPBXEncF

namespace QPCodex

variable {L : ℕ}

/-- A shell occurrence and the clock at which its lifetime ends. -/
structure LiveOccurrence (L : ℕ) where
  pos : List ℕ
  tag : SInfo L
  stop : ℕ

def LiveOccurrence.entry (o : LiveOccurrence L) : Ent L := (o.tag.S, o.tag.clock, o.stop)

/-- The current ledger admits a nonfresh shell with an exposed shell in its principal. -/
def liveAdmission (cut : Note L → Bool) (fr : Bool) (prin : CEx L) : Bool :=
  !(fr || decide (QPBXTCSel.nSh cut prin = 0))

private abbrev Path := List ℕ
private abbrev Visit (L : ℕ) := Path → List (LiveOccurrence L)

/-- Read a chain in list order. Its head and tail use the coordinates of the tree link. -/
private def readChain (head : Path → Path) (tail : ℕ) (p : Path) :
    List (Visit L) → List (LiveOccurrence L)
  | [] => []
  | f :: fs => f (head p) ++ readChain head tail (p ++ [tail]) fs

/-- All admitted occurrences, in the order of the live ledger. -/
def locatedLiveList (cut : Note L → Bool) (admit : Bool → CEx L → Bool) :
    Bool → ℕ → List ℕ → CEx L → List (LiveOccurrence L)
  | _, _, _, .tex _ | _, _, _, .leaf _ _ | _, _, _, .res .. => []
  | fr, b, p, .note m e => if cut m then [] else locatedLiveList cut admit fr b p e
  | fr, b, p, .conj _ e => locatedLiveList cut admit fr b p e
  | fr, b, p, .pinch e | fr, b, p, .offd e => locatedLiveList cut admit fr b (p ++ [0]) e
  | fr, b, p, .word _ seed _ sh =>
      locatedLiveList cut admit fr b (p ++ [0]) seed ++
        readChain id 2 (p ++ [1]) (List.ofFn fun i q => locatedLiveList cut admit fr b q (sh i))
  | fr, b, p, .shell σ _ _ prin _ _ cs =>
      ((if admit fr prin then [⟨p, σ, b⟩] else []) ++
        locatedLiveList cut admit false σ.clock (p ++ [0]) prin) ++
        readChain (· ++ [0]) 1 (p ++ [1])
          (List.ofFn fun i q => locatedLiveList cut admit true σ.clock q (cs i))

private theorem readChain_map (head : Path → Path) (tail : ℕ)
    (fs : List (Visit L × List (Ent L))) (h : ∀ a ∈ fs, ∀ p, (a.1 p).map LiveOccurrence.entry = a.2)
    (p : Path) : (readChain head tail p (fs.map Prod.fst)).map LiveOccurrence.entry =
      (fs.map Prod.snd).flatten := by
  induction fs generalizing p with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, readChain, List.map_append, List.flatten_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem readChain_ofFn_map {n : ℕ} (head : Path → Path) (tail : ℕ) (p : Path)
    (f : Fin n → Visit L) (g : Fin n → List (Ent L)) (h : ∀ i p, (f i p).map LiveOccurrence.entry = g i) :
    (readChain head tail p (List.ofFn f)).map LiveOccurrence.entry = (List.ofFn g).flatten := by
  have he := readChain_map head tail (List.ofFn fun i => (f i, g i)) (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i) p
  simpa only [List.map_ofFn, Function.comp_def] using he

/-- Erasing positions preserves the entire live list, including multiplicity and order. -/
theorem locatedLiveList_map (cut : Note L → Bool) :
    ∀ fr b p (e : CEx L), (locatedLiveList cut (liveAdmission cut) fr b p e).map
      LiveOccurrence.entry = liveList cut fr b e
  | _, _, _, .tex _ | _, _, _, .leaf _ _ | _, _, _, .res .. => rfl
  | fr, b, p, .note m e => by
    cases hc : cut m <;> simp [locatedLiveList, liveList, hc, locatedLiveList_map cut fr b p e]
  | fr, b, p, .conj _ e => locatedLiveList_map cut fr b p e
  | fr, b, p, .pinch e | fr, b, p, .offd e => locatedLiveList_map cut fr b (p ++ [0]) e
  | fr, b, p, .word _ seed _ sh => by
    simp only [locatedLiveList, liveList, List.map_append]
    rw [locatedLiveList_map cut fr b _ seed, readChain_ofFn_map _ _ _ _ _
      (fun i q => locatedLiveList_map cut fr b q (sh i))]
  | fr, b, p, .shell σ _ _ prin _ _ cs => by
    simp only [locatedLiveList, liveList, List.map_append]
    rw [locatedLiveList_map cut false σ.clock _ prin, readChain_ofFn_map _ _ _ _ _
      (fun i q => locatedLiveList_map cut true σ.clock q (cs i))]
    unfold liveAdmission
    cases fr || decide (QPBXTCSel.nSh cut prin = 0) <;> rfl


/-- Each exposed shell was made before the enclosing clock. Its children
inherit its creation clock as their upper bound. -/
def ShellClocks (b : ℕ) : CEx L → Prop
  | .note _ e | .conj _ e | .pinch e | .offd e => ShellClocks b e
  | .word _ seed _ sh => ShellClocks b seed ∧ ∀ i, ShellClocks b (sh i)
  | .shell σ _ _ prin _ _ cs => σ.clock < b ∧ ShellClocks σ.clock prin ∧ ∀ i, ShellClocks σ.clock (cs i)
  | _ => True

private theorem clocks_mono {b c : ℕ} (hbc : b ≤ c) : ∀ {e : CEx L}, ShellClocks b e → ShellClocks c e
  | .note _ e, h | .conj _ e, h | .offd e, h | .pinch e, h => clocks_mono hbc (e := e) h
  | .word _ e _ sh, h => ⟨clocks_mono hbc (e := e) h.1, fun i => clocks_mono hbc (e := sh i) (h.2 i)⟩
  | .shell .., h => ⟨h.1.trans_le hbc, h.2⟩
  | .tex _, _ | .res .., _ | .leaf .., _ => trivial

private structure LedgerClocks {Y : GState L} (e : CExP Y) (b : ℕ) : Prop where
  ord : ∀ i, ShellClocks b (e.ord i)
  pend : ∀ q, ShellClocks b (e.pend q)
  atom : ∀ a, ShellClocks b (e.atom a)

private theorem clocks_pass {Y : GState L} {e : CExP Y} (P : Params) (j : ℕ)
    (h : LedgerClocks e j) : LedgerClocks (e.pass P j) (j+1) := by
  have shell (a : Weak.AccIx P Y.st) : ShellClocks (j+1) (cshellEx P j e a) :=
    ⟨Nat.lt_succ_self j, h.ord _, fun _ => h.atom _⟩
  have word (w : Weak.Word P Y.st) : ShellClocks (j+1) (cwordEx P j e w) := by
    refine ⟨?_, fun _ => shell _⟩
    obtain ⟨m, ⟨⟨⟨i, kind⟩, hs⟩, sh⟩, hw⟩ := w
    cases kind
    · exact clocks_mono (Nat.le_succ j) (h.ord i)
    · exact clocks_mono (Nat.le_succ j) (h.ord i)
    · exact clocks_mono (Nat.le_succ j) (h.ord i)
    · trivial
    · exact clocks_mono (Nat.le_succ j) (h.ord i)
  constructor
  · rintro (i | w)
    · exact clocks_mono (Nat.le_succ j) (h.ord _)
    · exact word _
  · rintro ((q | i | w | w) | z)
    · exact clocks_mono (Nat.le_succ j) (h.pend _)
    · trivial
    · exact word _
    · exact ⟨clocks_mono (Nat.le_succ j) (h.pend _), fun _ => shell _⟩
    · exact ⟨trivial, fun _ => shell _⟩
  · rintro (a | i) <;> first | exact clocks_mono (Nat.le_succ j) (h.atom _)
                             | exact clocks_mono (Nat.le_succ j) (h.ord _)

private theorem clocks_step {Y : GState L} {e : CExP Y} {b : ℕ} (g : GData Y) (h : LedgerClocks e b) :
    LedgerClocks (e.step g) b := by
  constructor
  · rintro (i | q)
    · exact h.ord _
    · exact h.pend _
  · exact fun q => h.pend _
  · rintro (a | τ)
    · exact h.atom _
    · trivial

private theorem clocks_run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, LedgerClocks (texCAt F γ ω L j) j
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | j+1 => clocks_step _ (clocks_pass _ _ (clocks_run F γ ω L j))

theorem shellClocks_ord (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) : ShellClocks j ((texCAt F γ ω L j).ord i) :=
  (clocks_run F γ ω L j).ord i


/-- The two child subtrees belonging to a colleague. Child 2 holds later colleagues. -/
def ownLeaves (root : AT) (q : List ℕ) : Finset (List ℕ) :=
  below root (q ++ [0]) ∪ below root (q ++ [1])

private theorem own_prefix {root : AT} {p q l : Path} (hp : p <+: q) (hl : l ∈ ownLeaves root q) :
    p <+: l := by
  rcases mem_union.mp hl with h | h <;> exact hp.trans ((List.prefix_append _ _).trans (mem_filter.mp h).2)

private theorem child_conflict {p q : Path} {i j : ℕ} (hne : i ≠ j)
    (hi : p ++ [i] <+: q) (hj : p ++ [j] <+: q) : False := by
  have he := (List.prefix_of_prefix_length_le hi hj (by simp)).eq_of_length (by simp)
  exact hne (by simpa using he)

/-- Distinct positions throughout the list, and disjoint groups when the lifetimes overlap. -/
private def Separated (root : AT) (a b : LiveOccurrence L) : Prop :=
  a.pos ≠ b.pos ∧ ∀ s, Act s a.entry → Act s b.entry → Disjoint (ownLeaves root a.pos) (ownLeaves root b.pos)

private theorem separate_children {root : AT} {p : Path} {i j : ℕ} {a b : LiveOccurrence L} (hne : i ≠ j)
    (ha : p ++ [i] <+: a.pos) (hb : p ++ [j] <+: b.pos) : Separated root a b := by
  constructor
  · intro he
    exact child_conflict hne (he ▸ ha) hb
  · intro _ _ _
    exact disjoint_left.mpr fun _ h1 h2 => child_conflict hne (own_prefix ha h1) (own_prefix hb h2)

private theorem separate_tail {root : AT} {p : Path} {σ : SInfo L} {b : ℕ} {a : LiveOccurrence L}
    (ha : p ++ [2] <+: a.pos) : Separated root ⟨p, σ, b⟩ a := by
  constructor
  · intro he
    change p = a.pos at he
    rw [← he] at ha
    simpa using ha.length_le
  · intro _ _ _
    apply disjoint_left.mpr
    intro l hl hr
    rcases mem_union.mp hl with h | h
    · exact child_conflict (by decide : 0 ≠ 2) (mem_filter.mp h).2 (own_prefix ha hr)
    · exact child_conflict (by decide : 1 ≠ 2) (mem_filter.mp h).2 (own_prefix ha hr)

private theorem separate_earlier {root : AT} {p : Path} {i : ℕ} {σ : SInfo L} {b : ℕ} {a : LiveOccurrence L}
    (ha : p ++ [i] <+: a.pos) (he : a.stop ≤ σ.clock) : Separated root ⟨p, σ, b⟩ a := by
  constructor
  · intro hp
    change p = a.pos at hp
    rw [← hp] at ha
    simpa using ha.length_le
  · intro s hs ht
    have h1 : σ.clock ≤ s := hs.1
    have h2 : s < a.stop := ht.2
    omega

private structure Pack (root : AT) (p : Path) (b : ℕ) (T : LiveOccurrence L → Prop)
    (l : List (LiveOccurrence L)) : Prop where
  info : ∀ a ∈ l, p <+: a.pos ∧ a.stop ≤ b ∧ T a
  pairs : l.Pairwise (Separated root)

namespace Pack
variable {root : AT} {p q : Path} {b c : ℕ} {T U : LiveOccurrence L → Prop} {l r : List (LiveOccurrence L)}

private theorem empty : Pack root p b T [] := ⟨by simp, .nil⟩

private theorem lift (h : Pack root p b T l) (hq : q <+: p) (hc : b ≤ c)
    (f : ∀ a, T a → U a) : Pack root q c U l := by
  refine ⟨?_, h.pairs⟩
  intro a ha
  obtain ⟨hp, hb, ht⟩ := h.info a ha
  exact ⟨hq.trans hp, hb.trans hc, f a ht⟩

private theorem join (h : Pack root p b T l) (k : Pack root p b T r)
    (cross : ∀ a ∈ l, ∀ z ∈ r, Separated root a z) : Pack root p b T (l ++ r) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨h.pairs, k.pairs, cross⟩⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (h.info a) (k.info a)

private theorem fork {i j : ℕ} (hne : i ≠ j) (h : Pack root (p ++ [i]) b T l)
    (k : Pack root (p ++ [j]) b T r) : Pack root p b T (l ++ r) :=
  (h.lift (List.prefix_append ..) le_rfl (fun _ ht => ht)).join
    (k.lift (List.prefix_append ..) le_rfl (fun _ ht => ht))
    (fun a ha z hz => separate_children hne (h.info a ha).1 (k.info z hz).1)

/-- The head can coexist with the tail at child 2. Every entry under children
0 and 1 ends by the head's creation clock. -/
private theorem colleague {σ : SInfo L} (hb : σ.clock ≤ b) (keep : Bool)
    (ht : T ⟨p, σ, b⟩) {pr cs rest : List (LiveOccurrence L)}
    (hp : Pack root (p ++ [0]) σ.clock T pr) (hc : Pack root (p ++ [1]) σ.clock T cs)
    (hr : Pack root (p ++ [2]) b T rest) :
    Pack root p b T ((((if keep then [⟨p, σ, b⟩] else []) ++ pr) ++ cs) ++ rest) := by
  let a : LiveOccurrence L := ⟨p, σ, b⟩
  have children := fork (by decide : 0 ≠ 1) hp hc
  have body := (children.lift (List.prefix_refl _) hb (fun _ h => h)).join
    (hr.lift (List.prefix_append ..) le_rfl (fun _ h => h)) (by
      intro x hx z hz
      rcases List.mem_append.mp hx with hx | hx
      · exact separate_children (by decide : 0 ≠ 2) (hp.info x hx).1 (hr.info z hz).1
      · exact separate_children (by decide : 1 ≠ 2) (hc.info x hx).1 (hr.info z hz).1)
  cases keep
  · simpa only [Bool.false_eq_true, ite_false, List.nil_append] using body
  · change Pack root p b T (a :: ((pr ++ cs) ++ rest))
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, body.pairs⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨List.prefix_refl _, le_rfl, ht⟩
      · exact body.info x hx
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact separate_earlier (hp.info x hx).1 (hp.info x hx).2.1
        · exact separate_earlier (hc.info x hx).1 (hc.info x hx).2.1
      · exact separate_tail (hr.info x hx).1
end Pack


section Link
variable (cut : Note L → Bool) (admit : Bool → CEx L → Bool)

private def chainAt (head : Path → Path) (tail : ℕ) (fr : Bool) (b : ℕ) (p : Path)
    (es : List (CEx L)) : List (LiveOccurrence L) :=
  readChain head tail p (es.map fun e q => locatedLiveList cut admit fr b q e)

private theorem chainAt_ofFn (head : Path → Path) (tail : ℕ) (fr : Bool) (b : ℕ) (p : Path)
    {n : ℕ} (f : Fin n → CEx L) :
    chainAt cut admit head tail fr b p (List.ofFn f) =
      readChain head tail p (List.ofFn fun i q => locatedLiveList cut admit fr b q (f i)) := by
  simp only [chainAt, List.map_ofFn, Function.comp_def]

private abbrev RecOK (root : AT) (p : Path) (e : CEx L) :=
  ∀ fr b, ShellClocks b e →
    Pack root p b (fun a => ShellAt cut a.tag a.pos p e) (locatedLiveList cut admit fr b p e)

private abbrev GenOK (root : AT) (p : Path) (es : List (CEx L)) :=
  ∀ fr b, (∀ e ∈ es, ShellClocks b e) →
    Pack root p b (fun a => ShellAtG cut a.tag a.pos p es) (chainAt cut admit id 2 fr b p es)

private abbrev ConnOK (root : AT) (p : Path) (es : List (CEx L)) :=
  ∀ fr b, (∀ e ∈ es, ShellClocks b e) →
    Pack root p b (fun a => ShellAtC cut a.tag a.pos p es) (chainAt cut admit (· ++ [0]) 1 fr b p es)

private theorem pack_treeLink {root : AT} {cls : Path → Prop} {p : Path} {e : CEx L}
    (ht : TL root cut cls p e) : RecOK cut admit root p e := by
  refine TL.rec
    (motive_1 := fun q z _ => RecOK cut admit root q z)
    (motive_2 := fun q zs _ => GenOK cut admit root q zs)
    (motive_3 := fun q zs _ => ConnOK cut admit root q zs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro _ _ _ hc _ _ _ _
    simp only [locatedLiveList, hc, ite_true]
    exact Pack.empty
  · intro p m e hc _ _ ih fr b h
    simp only [locatedLiveList, hc, Bool.false_eq_true, ite_false]
    exact (ih fr b h).lift (List.prefix_refl _) le_rfl fun _ hw => .note hc hw
  · intro _ _ _ _ ih fr b h
    exact (ih fr b h).lift (List.prefix_refl _) le_rfl fun _ hw => .conj hw
  · intros; exact fun _ _ _ => Pack.empty
  · intros; exact fun _ _ _ => Pack.empty
  · intros; exact fun _ _ _ => Pack.empty
  · intro _ _ _ _ _ ih fr b h
    exact (ih fr b h).lift (List.prefix_append ..) le_rfl fun _ hw => .pinch hw
  · intro _ _ _ _ _ ih fr b h
    exact (ih fr b h).lift (List.prefix_append ..) le_rfl fun _ hw => .offd hw
  · intro _ _ _ _ _ hc _ _ _
    simp only [locatedLiveList, hc, ite_true]
    exact Pack.empty
  · intro p c seed m sh _ _ _ _ _ _ _ _ _ ihs ihg fr b h
    simp only [locatedLiveList, ← chainAt_ofFn]
    apply Pack.fork (by decide : 0 ≠ 1)
    · exact (ihs fr b h.1).lift (List.prefix_refl _) le_rfl fun _ hw => .seed hw
    · exact (ihg fr b (fun z hz => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact h.2 i)).lift
        (List.prefix_refl _) le_rfl fun _ hw => .gens hw
  · intros; exact fun _ _ _ => Pack.empty
  · intro p σ c κ prin n nums cs rest _ _ _ _ _ _ _ _ _ _ ihp ihc ihr fr b h
    have hs := h _ List.mem_cons_self
    change σ.clock < b ∧ ShellClocks σ.clock prin ∧ ∀ i, ShellClocks σ.clock (cs i) at hs
    change Pack _ _ _ _ ((locatedLiveList cut admit fr b p (.shell σ c κ prin n nums cs)) ++
      chainAt cut admit id 2 fr b (p ++ [2]) rest)
    rw [locatedLiveList, ← chainAt_ofFn]
    apply Pack.colleague hs.1.le _ (.here rfl rfl)
    · exact (ihp false σ.clock hs.2.1).lift (List.prefix_refl _) le_rfl fun _ hw => .prin hw
    · exact (ihc true σ.clock (fun z hz => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hs.2.2 i)).lift
        (List.prefix_refl _) le_rfl fun _ hw => .conns hw
    · exact (ihr fr b (fun z hz => h z (List.mem_cons_of_mem _ hz))).lift (List.prefix_refl _) le_rfl fun _ hw => .rest hw
  · intros; exact fun _ _ _ => Pack.empty
  · intro p e rest _ _ _ _ _ ih ihrest fr b h
    apply Pack.fork (by decide : 0 ≠ 1)
    · exact (ih fr b (h _ List.mem_cons_self)).lift (List.prefix_refl _) le_rfl fun _ hw => .head hw
    · exact (ihrest fr b (fun z hz => h z (List.mem_cons_of_mem _ hz))).lift (List.prefix_refl _) le_rfl
        fun _ hw => .rest hw
end Link


/-- Position and lifetime information under an arbitrary admission rule. -/
theorem locatedLiveList_treeLink {root : AT} {cut : Note L → Bool} {cls : List ℕ → Prop}
    {p : List ℕ} {e : CEx L} (ht : TL root cut cls p e) (admit : Bool → CEx L → Bool)
    (fr : Bool) (b : ℕ) (hc : ShellClocks b e) :
    let l := locatedLiveList cut admit fr b p e
    (∀ a ∈ l, ShellAt cut a.tag a.pos p e) ∧ (l.map LiveOccurrence.pos).Nodup ∧
      ∀ s, (l.filter (fun a => decide (Act s a.entry))).Pairwise
        (fun a z => Disjoint (ownLeaves root a.pos) (ownLeaves root z.pos)) := by
  let h := pack_treeLink cut admit ht fr b hc
  refine ⟨fun a ha => (h.info a ha).2.2, List.pairwise_map.mpr (h.pairs.imp fun he => he.1), ?_⟩
  intro s
  apply (h.pairs.filter (fun a => decide (Act s a.entry))).imp_of_mem
  intro a z ha hz hs
  exact hs.2 s (of_decide_eq_true (List.mem_filter.mp ha).2) (of_decide_eq_true (List.mem_filter.mp hz).2)

section Capped
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
  (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)

/-- The fresh outer shell supplies clock `j`. Its opaque connectors have no live entries.
Positions start at the actual principal tree, as in the physical tree link. -/
def locatedAt : List (LiveOccurrence L) :=
  locatedLiveList (Y.cut L ω j i t) (liveAdmission (Y.cut L ω j i t)) false j []
    ((texCAt F γ ω L j).ord i)

theorem locatedAt_map : (locatedAt Y L ω j i t).map LiveOccurrence.entry = lstAt Y L ω j i t := by
  rw [locatedAt, locatedLiveList_map]
  unfold lstAt texShellAtC rootC
  simp [liveList, sinfo]

/-- Every occurrence whose half-open lifetime contains `s`, in ledger order. -/
def activeAt (s : ℕ) : List (LiveOccurrence L) :=
  (locatedAt Y L ω j i t).filter fun a => decide (Act s a.entry)

theorem activeAt_map (s : ℕ) : (activeAt Y L ω j i t s).map LiveOccurrence.entry =
    (lstAt Y L ω j i t).filter (fun a => decide (Act s a)) := by
  rw [← locatedAt_map, List.filter_map]
  rfl
end Capped

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
local notation "F" => QXFinal3.F3 P q
local notation "Y" => QPBXTCLink.YRuleF3CO (P := P) (q := q) γ

variable (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
local notation "root" => QPBXY.rootT F γ L ω j i
local notation "X" => St F γ ω L j

include hγ hf in
/-- At the capped F3 shell, positions are unique and the groups of simultaneously
active occurrences are pairwise disjoint. Each group covers its own window. -/
theorem activeAt_geometry_F3 (s : ℕ) :
    let l := activeAt Y L ω j i t s
    (l.map LiveOccurrence.pos).Nodup ∧
      l.Pairwise (fun a z => Disjoint (ownLeaves root a.pos) (ownLeaves root z.pos)) ∧
      ∀ a ∈ l, WindowGeometry X root a.pos a.tag := by
  let cut := (Y).cut L ω j i t
  obtain ⟨hw, hu, hd⟩ := locatedLiveList_treeLink (QPBXTCCresFin.treeLink_F3O hγ L ω j i t hf)
    (liveAdmission cut) false j (shellClocks_ord F γ ω L j i)
  refine ⟨List.pairwise_map.mpr ((List.pairwise_map.mp hu).filter _), hd s, ?_⟩
  intro a ha
  exact exposedShell_windowGeometry_F3 hγ i t hf (hw a (List.mem_filter.mp ha).1)

include hγ hf in
/-- For the occurrences selected at one clock, a private root cell in each
window suffices for the bound on whole runs. -/
theorem countP_runsMeet_le_two_of_private_F3 (s : ℕ) (hs : s < j)
    (hpriv : ∀ a ∈ activeAt Y L ω j i t s, ∃ u ∈ windowCells X a.tag.S,
      u ∉ QUY1Frontier.rep (lpos root) (leafCells root (rootCell X))) (x : Fin L) :
    (lstAt Y L ω j i t).countP (fun e => decide (Act s e ∧ x ∈ QPBXEncFChk.runsMeet (newCells F γ ω L s) e.1)) ≤ 2 := by
  classical
  let l := activeAt Y L ω j i t s
  let W (a : LiveOccurrence L) := windowCells X a.tag.S
  let y := rootCell X x.val
  obtain ⟨hu, hd, hg⟩ := activeAt_geometry_F3 hγ i t hf s
  have hn : l.Nodup := (List.pairwise_map.mp hu).imp fun hab he => hab (congrArg LiveOccurrence.pos he)
  have hg' (a : LiveOccurrence L) (ha : a ∈ l.toFinset) := hg a (List.mem_toFinset.mp ha)
  have : Std.Symm (fun a z : LiveOccurrence L => Disjoint (ownLeaves root a.pos) (ownLeaves root z.pos)) :=
    ⟨fun _ _ h => h.symm⟩
  have hp := ply_le_two (lpos root) (leafCells root (rootCell X)) l.toFinset (fun a => ownLeaves root a.pos) W
    (fun a _ z hz => by
      rcases mem_union.mp hz with hz | hz <;> exact (mem_filter.mp hz).1)
    (fun _ ha _ hz hne => hd.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hz) hne)
    (fun a ha => (hg' a ha).1) (fun a ha => (hg' a ha).2)
    (fun a ha => hpriv a (List.mem_toFinset.mp ha)) y
  refine (countP_runsMeet_le_rootCell_F3 hγ hf.1 hs _ x).trans ?_
  rw [hn.card_eq_countP] at hp
  have he := congrArg (List.countP (fun e : Ent L => decide (y ∈ windowCells X e.1))) (activeAt_map Y L ω j i t s)
  rw [List.countP_map, List.countP_filter] at he
  change l.countP (fun a => decide (y ∈ W a)) = _ at he
  rw [he] at hp
  apply le_trans (le_of_eq (List.countP_congr _)) hp
  intro e _
  simp [windowCells, y, and_comm]

include hγ in
/-- A private root cell for every live entry implies whole-run ply two
for the physical F3 ledger. The local count above only uses active entries. -/
theorem livePlyR_of_privateCell_F3
    (hpriv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ e ∈ lstAt Y L ω j i t, ∃ u ∈ windowCells (St F γ ω L j) e.1,
        u ∉ QUY1Frontier.rep (lpos (QPBXY.rootT F γ L ω j i))
          (leafCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)))) : LivePlyR Y 2 := by
  intro L ω j i t hf s hs x
  apply countP_runsMeet_le_two_of_private_F3 hγ i t hf s hs _ x
  intro a ha
  apply hpriv L ω j i t hf a.entry
  rw [← locatedAt_map]
  exact List.mem_map_of_mem (List.mem_filter.mp ha).1

end F3
end QPCodex
