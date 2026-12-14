import imbrie.QRL6G
import imbrie.QPBXTCLinkF3
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QRL6
import imbrie.QUBxTree

/-! # QRL6V2CLink · bridge B1: shell occurrences of `rootE` are `gcons` nodes of `rootT`

Round of 2026-12-09, item M9 L6c v2 (`QR_L6V2_log.md` §1b, bridge B1). Log: `QR_L6V2C_log.md`. New file.

**Headlines.**
* `shO_rootT` (every family with a legal run, unit box): a shell occurrence `ShO (rootE …) [] q σ` is either
  a `gcons` node of `rootT` at `q` whose principal part `pr` (at `q ++ [0]`) is linked to `σ` (`PrinLink`), or
  lies strictly below a LEAF of `rootT` (inside a crowded principal, an opaque crowd leaf; then
  `below rootT (q ++ [0]) = ∅`, `below_empty_of_leaf`).
* `PrinLink pr σ`: the shell's principal expression is `offd (note m b)` with `m.grade = σ.grade`, and either
  `pr = split false y` with `TM y (note m b)` (uncut principal), or `pr` is the crowd leaf of `m`.
* `prin_split_facts`: in the split case, `sub rootT (q ++ [0, 0]) = some y`, `y.mass = σ.grade`
  (so `msub rootT (q ++ [0]) = σ.grade`), leaf sites of `y` inside `natSites m.ext`, and the key
  `atKey y = noteKey m` whenever `b` is a word. `tm_spine`: every note `m'` on the note/conj spine of
  `note m b` (`Spine`) also satisfies `TM y (note m' b')`, so the key holds at the spine note directly above
  the word (the creation stamp); the OUTER stamp `m` of a record carried through a step sits over a `conj`,
  so its key is not matched.

The colleague-shape invariant `CSG` (shells only as colleagues, principal `offd (note m b)` with
`m.grade = σ.grade`) is proved along `texCW` (`invG_texCW`, the pattern of `QRL6G`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPBXM QPT2Cover QPBXT QPBXTC

namespace QRL6V2CLink

open QPBXTCLink QRL6 QUBxTree

variable {L : ℕ}

/-! ## 1. The colleague shape with principal stamps -/

mutual
/-- Shells only as colleagues; every shell's principal is `offd (note m b)` with `m.grade = σ.grade`. -/
inductive CSG : CEx L → Prop
  | tex {e : TEx L} : CSG (.tex e)
  | leaf {k : LeafKind} {X : Op L} : CSG (.leaf k X)
  | res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} : CSG (.res lg e n sh D)
  | pinch {e : CEx L} : CSG e → CSG (.pinch e)
  | offd {e : CEx L} : CSG e → CSG (.offd e)
  | conj {T : Op L} {e : CEx L} : CSG e → CSG (.conj T e)
  | note {m : Note L} {e : CEx L} : CSG e → CSG (.note m e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      CSG s → (∀ k, CShG (sh k)) → CSG (.word c s n sh)
/-- A colleague shell with a stamped principal of its own grade. -/
inductive CShG : CEx L → Prop
  | shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {m : Note L} {b : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} :
      m.grade = σ.grade → CSG b → (∀ k, CSG (cs k)) →
        CShG (.shell σ c κ0 (.offd (.note m b)) n nums cs)
end

structure InvG {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, CSG (e.ord i)
  pend : ∀ q, CSG (e.pend q)
  atom : ∀ a, CSG (e.atom a)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem cshG_cshExC (h : InvG e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (c : ℝ)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : CShG (cshExC P j e c i t) := by
  obtain ⟨b, hb⟩ := hon i
  have hi := h.ord i
  unfold cshExC
  rw [hb] at hi ⊢
  cases hi with
  | note hb' => exact CShG.shell rfl hb' fun _ => h.atom _

theorem csG_cseedEx (h : InvG e) (s : Weak.Seed P Y.st) : CSG (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact CSG.pinch (h.ord i)
  · exact CSG.offd (h.ord i)
  · unfold cseedEx cresEx; exact CSG.res
  · exact h.ord i

theorem csG_cwordEx (h : InvG e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (w : Weak.Word P Y.st) : CSG (cwordEx P j e w) :=
  CSG.word (csG_cseedEx P j h _) fun _ => cshG_cshExC P j h hon _ _ _

theorem invG_pass (h : InvG e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) :
    InvG (e.pass P j) where
  ord := fun x => by
    show CSG (CEx.note _ (cexPassOrd P j e x))
    refine CSG.note ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact csG_cwordEx P j h hon _
  pend := fun x => by
    show CSG (CEx.note _ (cexPassPend P j e x))
    refine CSG.note ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · unfold cexPassPend cresEx; exact CSG.res
    · exact csG_cwordEx P j h hon _
    · exact CSG.word (h.pend _) fun _ => cshG_cshExC P j h hon _ _ _
    · exact CSG.word (by unfold cresEx; exact CSG.res) fun _ => cshG_cshExC P j h hon _ _ _
  atom := fun x => by
    show CSG (CEx.note _ (cexPassAtom P e x))
    refine CSG.note ?_
    rcases x with a | i
    · exact h.atom a
    · exact CSG.pinch (h.ord i.1)

end Pass

theorem invG_step {Z : GState L} {e : CExP Z} (g : GData Z) (h : InvG e) : InvG (e.step g) where
  ord := fun x => by
    show CSG (CEx.note _ (cexStepOrd e g x))
    refine CSG.note ?_
    rcases x with i | q
    · exact CSG.conj (h.ord i)
    · exact CSG.conj (h.pend q.1)
  pend := fun q => CSG.note (CSG.conj (h.pend q.1))
  atom := fun x => by
    show CSG (CEx.note _ (cexStepAtom e g x))
    refine CSG.note ?_
    rcases x with a | τ
    · exact h.atom a.1
    · exact CSG.leaf

theorem invG_start (Y : GState L) : InvG (CExP.start Y) :=
  ⟨fun _ => CSG.note CSG.leaf, fun _ => CSG.note CSG.leaf, fun _ => CSG.note CSG.leaf⟩

theorem invG_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) : ∀ j : ℕ, InvG (texCW P par D gate Y0 R0 j)
  | 0 => invG_start Y0
  | j + 1 => invG_step _ (invG_pass P j (invG_texCW P par D gate Y0 R0 j)
      (onote_run P par D gate Y0 R0 j))

/-- **The stamped colleague shape of the root expressions** (every family). -/
theorem csG_rootE (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    CSG (QPBXTCLink.rootE F γ L ω j i) :=
  (invG_texCW _ _ _ _ _ _ j).ord i

/-! ## 2. Navigation: occurrences against the tree match -/

/-- The principal link of a `gcons` principal part `pr` with the shell's tag `σ`. -/
def PrinLink (pr : AT) (σ : SInfo L) : Prop :=
  ∃ m : Note L, m.grade = σ.grade ∧
    ((∃ y b, pr = .split false y ∧ TM y (.note m b)) ∨
      ∃ ms, pr = .leaf .crowd ms m.k (QPBXY.natSites m.sites) ∧ m.ext = m.sites)

/-- The conclusion of the navigation. -/
def Concl (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧ PrinLink pr σ) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv, QUY1Tree.sub t p' = some (.leaf k ms c iv)

theorem sub_snoc {t y c : AT} {p : List ℕ} {i : ℕ} (h : QUY1Tree.sub t p = some y)
    (hc : QUY1Tree.child y i = some c) : QUY1Tree.sub t (p ++ [i]) = some c := by
  rw [QUY1Tree.sub_append, h]
  simp [QUY1Tree.sub, hc]

/-- Occurrence positions extend the placement. -/
theorem shO_prefix {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) : p <+: q :=
  @ShO.rec L (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem concl_leaf {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ} {iv : Finset ℕ}
    (hp : QUY1Tree.sub t p = some (.leaf k ms c iv)) (hq : p ++ [0] <+: q) : Concl t q σ := by
  refine Or.inr ⟨p, (List.prefix_append _ _).trans hq, ?_, k, ms, c, iv, hp⟩
  have := hq.length_le
  simp at this
  omega

/-- **Navigation** (mutual recursion on the occurrence). -/
theorem nav {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    ∀ (y t : AT), TM y e → CSG e → QUY1Tree.sub t p = some y → Concl t q σ :=
  @ShO.rec L
    (fun e p q σ _ => ∀ (y t : AT), TM y e → CSG e → QUY1Tree.sub t p = some y → Concl t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TMG y l → (∀ s ∈ l, CShG s) → QUY1Tree.sub t p = some y →
      Concl t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TMC y l → (∀ s ∈ l, CSG s) → QUY1Tree.sub t p = some y →
      Concl t q σ)
    -- note
    (fun _ ih y t hT hC hs => by
      cases hT with
      | note _ hT' _ _ => cases hC with | note hC' => exact ih y t hT' hC' hs)
    -- conj
    (fun _ ih y t hT hC hs => by
      cases hT with
      | conj hT' => cases hC with | conj hC' => exact ih y t hT' hC' hs)
    -- pinch
    (fun _ ih y t hT hC hs => by
      cases hT with
      | pinch hT' => cases hC with | pinch hC' => exact ih _ t hT' hC' (sub_snoc hs rfl))
    -- offd
    (fun h' ih y t hT hC hs => by
      cases hT with
      | offd hT' => cases hC with | offd hC' => exact ih _ t hT' hC' (sub_snoc hs rfl)
      | crowd _ => exact concl_leaf hs (shO_prefix h'))
    -- seed
    (fun _ ih y t hT hC hs => by
      cases hT with
      | word hs' _ => cases hC with | word hc _ => exact ih _ t hs' hc (sub_snoc hs rfl))
    -- gens
    (fun _ ih y t hT hC hs => by
      cases hT with
      | word _ hg =>
        cases hC with
        | word _ hc =>
          refine ih _ t hg (fun s hs' => ?_) (sub_snoc hs rfl)
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs'
          exact hc k)
    -- here
    (fun y t hT hC hs => by
      cases hT with
      | cons hpr _ _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell hg _ _ =>
          cases hpr with
          | offd hT' => exact Or.inl ⟨_, _, _, _, _, _, hs, _, hg, Or.inl ⟨_, _, rfl, hT'⟩⟩
          | crowd he => exact Or.inl ⟨_, _, _, _, _, _, hs, _, hg, Or.inr ⟨_, rfl, he⟩⟩)
    -- prin
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons hpr _ _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell _ hb _ => exact ih _ t hpr (CSG.offd (CSG.note hb)) (sub_snoc hs rfl))
    -- conns
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ hcs _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell _ _ hk =>
          refine ih _ t hcs (fun s hs' => ?_) (sub_snoc hs rfl)
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs'
          exact hk k)
    -- rest
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ _ hr =>
        exact ih _ t hr (fun s hs' => hC s (List.mem_cons_of_mem _ hs')) (sub_snoc hs rfl))
    -- head
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons hy _ => exact ih _ t hy (hC _ (List.mem_cons_self ..)) (sub_snoc hs rfl))
    -- rest
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ hr =>
        exact ih _ t hr (fun s hs' => hC s (List.mem_cons_of_mem _ hs')) (sub_snoc hs rfl))
    _ _ _ _ h

/-! ## 3. At the run -/

section Run
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **Bridge B1**: a shell occurrence of `rootE` at `q` is a `gcons` node of `rootT` at `q` with the principal
link, or lies strictly below a leaf of `rootT` (inside a crowded principal). -/
theorem shO_rootT (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    Concl (QPBXY.rootT F γ L ω j i) q σ :=
  nav hs _ _ ((linv_canon h hω L j).1.ord i) (csG_rootE F γ L ω j i) rfl

end Run

/-- Below a leaf there are no leaf positions strictly extending it. -/
theorem below_empty_of_leaf {t : AT} {p q : List ℕ} {k : LK} {ms c : ℕ} {iv : Finset ℕ}
    (hp : QUY1Tree.sub t p = some (.leaf k ms c iv)) (hpq : p <+: q) (hlt : p.length < q.length) :
    QUY1Tree.below t q = ∅ := by
  ext l
  simp only [QUY1Tree.below, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hl hql
  obtain ⟨y, hy, hleaf⟩ := (QUY1Tree.mem_lpos t l).1 hl
  obtain ⟨r, rfl⟩ := hpq.trans hql
  rcases r with _ | ⟨a, r⟩
  · have := hql.length_le; simp at this; omega
  · rw [QUY1Tree.sub_append, hp] at hy
    simp [QUY1Tree.sub, QUY1Tree.child] at hy

/-- **The principal of an uncut node** (split case): its tree sits at `q ++ [0, 0]`, has mass `σ.grade`,
its leaf sites lie in the stamp's extent, and the stamp's key is matched if its body is a word. -/
theorem prin_split_facts {t : AT} {q : List ℕ} {σ : SInfo L} {d : ℕ} {iv : Finset ℕ} {x : ℕ}
    {y csT r : AT} {m : Note L} {b : CEx L}
    (hq : QUY1Tree.sub t q = some (.gcons d iv x (.split false y) csT r)) (hm : m.grade = σ.grade)
    (hT : TM y (.note m b)) :
    QUY1Tree.sub t (q ++ [0]) = some (.split false y) ∧ QUY1Tree.sub t (q ++ [0, 0]) = some y ∧
      y.mass = σ.grade ∧ QUY1Tree.msub t (q ++ [0]) = σ.grade ∧
      QUTreeCover.lsites y ⊆ QPBXY.natSites m.ext ∧
      (QPBXTC.IsWordC b → QPBXY.atKey y = some (QPBXY.noteKey m)) := by
  have h0 : QUY1Tree.sub t (q ++ [0]) = some (.split false y) := sub_snoc hq rfl
  have h00 : QUY1Tree.sub t (q ++ [0, 0]) = some y := by
    have := sub_snoc (i := 0) h0 rfl
    simpa using this
  cases hT with
  | note hni _ hk _ =>
    refine ⟨h0, h00, hni.mass.trans hm, ?_, hni.sites, hk⟩
    unfold QUY1Tree.msub
    rw [h0]
    exact hni.mass.trans hm

/-- Notes on the note/conj spine of an expression. -/
inductive Spine : CEx L → Note L → CEx L → Prop
  | here {m : Note L} {b : CEx L} : Spine (.note m b) m b
  | note {m m' : Note L} {e b : CEx L} : Spine e m b → Spine (.note m' e) m b
  | conj {T : Op L} {m : Note L} {e b : CEx L} : Spine e m b → Spine (.conj T e) m b

/-- **Every spine note matches the same tree** (notes and conjugations do not move the tree position). -/
theorem tm_spine {y : AT} {e : CEx L} {m : Note L} {b : CEx L} (hs : Spine e m b) (hT : TM y e) :
    TM y (.note m b) := by
  induction hs with
  | here => exact hT
  | note _ ih => cases hT with | note _ hT' _ _ => exact ih hT'
  | conj _ ih => cases hT with | conj hT' => exact ih hT'

/-- The key at a spine note directly above a word. -/
theorem key_spine {y : AT} {e : CEx L} {m : Note L} {b : CEx L} (hs : Spine e m b) (hT : TM y e)
    (hw : QPBXTC.IsWordC b) : QPBXY.atKey y = some (QPBXY.noteKey m) := by
  cases tm_spine hs hT with
  | note _ _ hk _ => exact hk hw

end QRL6V2CLink
