import imbrie.QRL6V2C2
import imbrie.QUBxTree
import imbrie.QPBXTermsCRun

/-!
# Identification of shell occurrences with their creation data

Use the navigation of QRM7LL with a relation on the tag, principal and
connector trees. At a new shell all three are formed from one accepted
index. Coarsening leaves this recorded origin unchanged. In particular,
the occurrence identifies the actual booking at its own clock.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QUBxTree QPBXTC

namespace QAOrigin

variable {L : ℕ}

abbrev Rel (L : ℕ) := QPBXT.SInfo L → AT → AT → Prop

variable {R : Rel L}

mutual
/-- **Joint match with the origin clause** (structural; any expression over a leaf). -/
inductive TF (R : Rel L) : AT → CEx L → Prop
  | leaf {k : LK} {ms c : ℕ} {iv : Finset ℕ} {e : CEx L} : TF R (.leaf k ms c iv) e
  | note {y : AT} {m : QPBXM.Note L} {e : CEx L} : TF R y e → TF R y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TF R y e → TF R y (.conj T e)
  | pinch {y : AT} {e : CEx L} : TF R y e → TF R (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TF R y e → TF R (.split false y) (.offd e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} : TF R ys s → TFG R gs (List.ofFn sh) → TF R (.word c' sk iv x ys gs) (.word c s n sh)
/-- Colleague lists. -/
inductive TFG (R : Rel L) : AT → List (CEx L) → Prop
  | nil : TFG R .gnil []
  | cons {σ : QPBXT.SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TF R pr prin → TFC R csT (List.ofFn cs) → TFG R r rest → (R σ pr csT) →
        TFG R (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- Connector lists. -/
inductive TFC (R : Rel L) : AT → List (CEx L) → Prop
  | nil : TFC R .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} : TF R y e → TFC R r rest → TFC R (.ccons y r) (e :: rest)
end

/-! ## 2. Navigation -/

/-- The navigation conclusion. -/
def ConclF (R : Rel L) (t : AT) (q : List ℕ) (σ : QPBXT.SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧
      R σ pr csT) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv, QUY1Tree.sub t p' = some (.leaf k ms c iv)

theorem conclF_leaf {t : AT} {p q : List ℕ} {σ : QPBXT.SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h1 : p <+: q)
    (h2 : p.length < q.length) : ConclF R t q σ :=
  Or.inr ⟨p, h1, h2, _, _, _, _, hs⟩

theorem conclF_leaf1 {t : AT} {p q : List ℕ} {σ : QPBXT.SInfo L} {k : LK} {ms c : ℕ}
    {iv : Finset ℕ} {b : ℕ} (hs : QUY1Tree.sub t p = some (.leaf k ms c iv)) (h : p ++ [b] <+: q) :
    ConclF R t q σ := by
  refine conclF_leaf hs ((List.prefix_append _ _).trans h) ?_
  have := h.length_le
  simp at this
  omega

theorem navF {e : CEx L} {p q : List ℕ} {σ : QPBXT.SInfo L} (h : QRL6.ShO e p q σ) :
    ∀ (y t : AT), TF R y e → QUY1Tree.sub t p = some y → ConclF R t q σ :=
  @QRL6.ShO.rec L
    (fun e p q σ h => ∀ (y t : AT), TF R y e → QUY1Tree.sub t p = some y → ConclF R t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TFG R y l → QUY1Tree.sub t p = some y → ConclF R t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TFC R y l → QUY1Tree.sub t p = some y → ConclF R t q σ)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf hs (QRL6V2CLink.shO_prefix h') (QRL6V2C.shO_len h')
      | note hT' => exact ih y t hT' hs)
    (fun h' ih y t hT hs => by
      cases hT with
      | leaf => exact conclF_leaf hs (QRL6V2CLink.shO_prefix h') (QRL6V2C.shO_len h')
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
      | leaf => exact conclF_leaf1 hs (QRL6V2C.shOG_prefix h')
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

structure TFInv (R : Rel L) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TF R (T.ord i) (e.ord i)
  pend : ∀ q, TF R (T.pend q) (e.pend q)
  atom : ∀ a, TF R (T.atom a) (e.atom a)

theorem tfc_map {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TF R (f a) (g a)) :
    ∀ l : List α, TFC R (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (tfc_map f g h l)

theorem tf_prin (P : Params) {Y : GState L} (T : Trees Y) (e : CExP Y)
    (hT : TFInv R T e) (i : Y.st.ord.idx) :
    TF R (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact .leaf
  · exact .offd (hT.ord i)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)

theorem tfg_gens (hN : ∀ a : Weak.AccIx P Y.st,
    R (QPBXT.sinfo P j Y a.1.1 a.1.2) (genOf P T a).pr (genOf P T a).cs) (hT : TFInv R T e) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    TFG R (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  generalize List.ofFn w = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    show TFG R (.gcons _ _ _ _ _ _) (cshExC P j e _ a.1.1 a.1.2 :: _)
    refine .cons (tf_prin P T e hT a.1.1) ?_ ih (hN a)
    show TFC R (cChain (a.1.2.conns.map T.atom))
      (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
    rw [QPBXTCLink.ofFn_get_map a.1.2.conns e.atom]
    exact tfc_map _ _ hT.atom _

theorem tf_seed (hT : TFInv R T e) (s : Weak.Seed P Y.st) :
    TF R (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hT.ord i
  · exact .pinch (hT.ord i)
  · exact .offd (hT.ord i)
  · exact .leaf
  · exact hT.ord i

theorem tf_word (hN : ∀ a : Weak.AccIx P Y.st,
    R (QPBXT.sinfo P j Y a.1.1 a.1.2) (genOf P T a).pr (genOf P T a).cs) (hT : TFInv R T e) (w : Weak.Word P Y.st) :
    TF R (wordT P T w) (cwordEx P j e w) :=
  .word (tf_seed P j T e hT w.2.1.1) (tfg_gens P j T e hN hT w.2.1.2)

theorem tf_pass (hN : ∀ a : Weak.AccIx P Y.st,
    R (QPBXT.sinfo P j Y a.1.1 a.1.2) (genOf P T a).pr (genOf P T a).cs) (hT : TFInv R T e) :
    TFInv R (passTrees P T) (e.pass P j) where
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

theorem tf_step {Z : GState L} (g : GData Z) {T : Trees Z} {e : CExP Z} (hT : TFInv R T e) :
    TFInv R (stepTrees g T) (e.step g) where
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

theorem tf_start (Y0 : GState L) : TFInv R (startTrees Y0) (CExP.start Y0) :=
  ⟨fun _ => .note .leaf, fun _ => .note .leaf, fun _ => .note .leaf⟩


section Actual
variable (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)

/-- The actual record of creation, including the order of the connectors. -/
def Created : Rel L := fun σ pr cs =>
  ∃ k, ∃ a : Weak.AccIx (F.Pr γ ω) (QPT2Cover.St F γ ω L k),
    σ = QPBXT.sinfo (F.Pr γ ω) k (F.runAt γ ω L k).1 a.1.1 a.1.2 ∧
    pr = (genOf (F.Pr γ ω) (runTrees F γ ω L k) a).pr ∧
    cs = (genOf (F.Pr γ ω) (runTrees F γ ω L k) a).cs

theorem history : ∀ j,
    TFInv (Created F γ ω L) (runTrees F γ ω L j) (texCAt F γ ω L j)
  | 0 => tf_start _
  | j + 1 => by
    have h := history j
    exact tf_step _ (tf_pass (F.Pr γ ω) j _ _ (fun a => ⟨j, a, rfl, rfl, rfl⟩) h)

theorem origin {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
    (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
    (hne : (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty) :
    ∃ d iv x pr cs r, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) q =
      some (.gcons d iv x pr cs r) ∧ Created F γ ω L σ pr cs := by
  rcases navF hs _ _ ((history F γ ω L j).ord i) rfl with h | ⟨p, hp, hlt, k, m, c, I, he⟩
  · exact h
  · have hempty : QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0]) = ∅ :=
      QRL6V2CLink.below_empty_of_leaf he (hp.trans (List.prefix_append _ _)) (by simp; omega)
    exact (Finset.not_nonempty_empty (hempty ▸ hne)).elim

end Actual
end QAOrigin
