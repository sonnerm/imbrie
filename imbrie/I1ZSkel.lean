import imbrie.SBDefs
import imbrie.I1ZRoster

/-! # I1ZSkel · syntactic shape relations, family isomorphisms, and origin-list isomorphisms

Round `i1c`, worker Z1.

* `skOf`: the syntactic data of a sector; `LSk xs ys`: two lists with the same data entry by entry.
* `TailRel`, `RunRel`: a prefix tail/state with the syntactic shape of a roster tail/state.
* `FIso F G`: an equivalence of the index types of a family `F` of `SB` and a roster family `G`
  that preserves the syntactic data; built for `ofList`, `add`, `series`, `rotate`, `integral`,
  hence for `SB.tailFam` (`tailIso`).
* `OL ps rs`: two lists of origins with the same creation stages and origin data, and an `FIso` for
  every pair of families. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1ZSkel

open ImbrieModel PX.SB I1ZRoster

variable {L : ℕ}

/-! ## Syntactic data of the prefix's sectors -/

/-- The syntactic data (degree, visit, flip) of a sector of `Prefix`. -/
def skOf {b : Bool} (x : Prefix.Term L b) : Sk L := ⟨x.degree, x.visit, x.flip⟩

theorem sk_eq_iff {b : Bool} {x : Prefix.Term L b} {y : RT L} :
    skOf x = y.sk ↔ x.degree = y.deg ∧ x.visit = y.visit ∧ x.flip = y.flip := by
  simp [skOf, RT.sk]

/-- **Two lists with the same syntactic data, entry by entry.** -/
def LSk {b : Bool} (xs : List (Prefix.Term L b)) (ys : List (RT L)) : Prop :=
  xs.map skOf = ys.map RT.sk

section LSk
variable {b c : Bool}

theorem LSk.length {xs : List (Prefix.Term L b)} {ys : List (RT L)} (h : LSk xs ys) :
    xs.length = ys.length := by
  have := congrArg List.length h
  simpa using this

theorem LSk.get {xs : List (Prefix.Term L b)} {ys : List (RT L)} (h : LSk xs ys)
    (i : Fin xs.length) : skOf (xs.get i) = (ys.get (Fin.cast h.length i)).sk := by
  have h2 := List.getElem_of_eq h (i := i.1) (by simp)
  simpa using h2

theorem lsk_nil : LSk ([] : List (Prefix.Term L b)) [] := rfl

theorem lsk_cons {x : Prefix.Term L b} {xs : List (Prefix.Term L b)} {y : RT L} {ys : List (RT L)} :
    LSk (x :: xs) (y :: ys) ↔ skOf x = y.sk ∧ LSk xs ys := by
  simp [LSk]

theorem lsk_single {x : Prefix.Term L b} {y : RT L} (h : skOf x = y.sk) : LSk [x] [y] := by
  simp [LSk, h]

theorem lsk_append {xs xs' : List (Prefix.Term L b)} {ys ys' : List (RT L)} (h : LSk xs ys)
    (h' : LSk xs' ys') : LSk (xs ++ xs') (ys ++ ys') := by
  unfold LSk at *
  rw [List.map_append, List.map_append, h, h']

theorem lsk_flatMap {xs : List (Prefix.Term L b)} {ys : List (RT L)}
    {f : Prefix.Term L b → List (Prefix.Term L c)} {g : RT L → List (RT L)} (h : LSk xs ys)
    (hfg : ∀ x y, skOf x = y.sk → LSk (f x) (g y)) : LSk (xs.flatMap f) (ys.flatMap g) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [LSk] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [LSk] at h
    | cons y ys =>
      rw [lsk_cons] at h
      simp only [List.flatMap_cons]
      exact lsk_append (hfg x y h.1) (ih h.2)

theorem lsk_map {xs : List (Prefix.Term L b)} {ys : List (RT L)}
    {f : Prefix.Term L b → Prefix.Term L c} {g : RT L → RT L} (h : LSk xs ys)
    (hfg : ∀ x y, skOf x = y.sk → skOf (f x) = (g y).sk) : LSk (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [LSk] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [LSk] at h
    | cons y ys =>
      rw [lsk_cons] at h
      exact lsk_cons.mpr ⟨hfg x y h.1, ih h.2⟩

/-- A map that keeps the syntactic data on one side only. -/
theorem lsk_map_left {xs : List (Prefix.Term L b)} {ys : List (RT L)}
    {f : Prefix.Term L b → Prefix.Term L c} (h : LSk xs ys) (hf : ∀ x, skOf (f x) = skOf x) :
    LSk (xs.map f) ys := by
  unfold LSk at *
  rw [List.map_map, ← h]
  exact List.map_congr_left (fun x _ => hf x)

theorem lsk_filter {xs : List (Prefix.Term L b)} {ys : List (RT L)}
    {p : Prefix.Term L b → Bool} {q : RT L → Bool} (h : LSk xs ys)
    (hpq : ∀ x y, skOf x = y.sk → p x = q y) : LSk (xs.filter p) (ys.filter q) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [LSk] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [LSk] at h
    | cons y ys =>
      rw [lsk_cons] at h
      have hp := hpq x y h.1
      by_cases hx : p x = true
      · rw [List.filter_cons_of_pos hx, List.filter_cons_of_pos (hp ▸ hx)]
        exact lsk_cons.mpr ⟨h.1, ih h.2⟩
      · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg (hp ▸ hx)]
        exact ih h.2

end LSk

/-! ## The constructors of the prefix keep the syntactic data -/

theorem lsk_leaves (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    LSk (Prefix.leaves γ ω o L) (rLeaves L) := by
  unfold LSk Prefix.leaves rLeaves
  rw [List.map_ofFn, List.map_ofFn]
  rfl

theorem lsk_children {g : Prefix.Generator L} {g' : RT L} (hg : skOf g = g'.sk)
    {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LSk xs ys) :
    LSk (Prefix.children g xs) (rChildren g' ys) := by
  unfold Prefix.children rChildren
  apply lsk_flatMap h
  intro x y hxy
  obtain ⟨hgd, hgv, hgf⟩ := sk_eq_iff.mp hg
  obtain ⟨hxd, hxv, hxf⟩ := sk_eq_iff.mp hxy
  have hj : Prefix.Joins g.visit x.visit ↔ rJoins g'.visit y.visit = true := by
    rw [hgv, hxv]; simp [rJoins, Prefix.Joins]
  by_cases hJ : Prefix.Joins g.visit x.visit
  · have hJ' : rJoins g'.visit y.visit = true := hj.mp hJ
    simp only [hJ, hJ', ↓reduceIte]
    apply lsk_single
    rw [sk_eq_iff]
    exact ⟨by simp [Prefix.bracket, rBracket, hgd, hxd], by simp [Prefix.bracket, rBracket, hgv, hxv],
      by simp [Prefix.bracket, rBracket, hgf, hxf]⟩
  · have hJ' : ¬ rJoins g'.visit y.visit = true := fun h' => hJ (hj.mpr h')
    simp only [hJ, hJ', ↓reduceIte, Bool.false_eq_true]
    exact lsk_nil

theorem lsk_layer {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LSk xs ys) (p : ℕ) :
    LSk (Prefix.layer gs xs p) (rLayer gs' ys p) := by
  induction p with
  | zero => exact h
  | succ p ih => exact lsk_flatMap hg (fun g g' hgg => lsk_children hgg ih)

/-! ## The prefix run -/

/-- **A tail with the shape of a roster tail.** -/
def TailRel {N : ℕ} : Prefix.Tail L N → RTail L → Prop
  | .zero, .zero => True
  | .series w _ _, .series w' => ∀ k, LSk (w k) (w' k)
  | .rotate gs t, .rotate gs' t' => LSk gs gs' ∧ TailRel t t'
  | .add a b, .add a' b' => TailRel a a' ∧ TailRel b b'
  | _, _ => False

/-- **A prefix state with the shape of a roster state.** -/
structure RunRel {N : ℕ} (s : Prefix.State L N) (r : RState L) : Prop where
  diag : LSk s.diagonal r.diagonal
  reg : LSk s.regular r.regular
  tail : TailRel s.tail r.tail

/-! ## Families -/

/-- **An isomorphism of a family of `SB` with a roster family**: an equivalence of the index types
that preserves the syntactic data. -/
structure FIso (F : SFam L) (G : RFam L) where
  e : F.idx ≃ G.idx
  sk : ∀ i, skOf (F.term i) = (G.term (e i)).sk

/-- The data of the term at `e.symm j` are those of `j`. -/
theorem FIso.sk_symm {F : SFam L} {G : RFam L} (I : FIso F G) (j : G.idx) :
    skOf (F.term (I.e.symm j)) = (G.term j).sk := by
  have := I.sk (I.e.symm j)
  rwa [Equiv.apply_symm_apply] at this

def FIso.empty : FIso (SFam.empty L) (RFam.empty L) :=
  ⟨Equiv.refl Empty, fun e => e.elim⟩

def FIso.ofList {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LSk xs ys) :
    FIso (SFam.ofList xs) (RFam.ofList ys) :=
  ⟨finCongr h.length, fun i => h.get i⟩

def FIso.add {F F' : SFam L} {G G' : RFam L} (I : FIso F G) (J : FIso F' G') :
    FIso (F.add F') (G.add G') :=
  ⟨Equiv.sumCongr I.e J.e, fun i => match i with
    | .inl i => I.sk i
    | .inr i => J.sk i⟩

def FIso.series {w : ℕ → List (Prefix.Regular L)} {w' : ℕ → List (RT L)}
    (h : ∀ k, LSk (w k) (w' k)) : FIso (SFam.series w) (RFam.series w') :=
  ⟨Equiv.sigmaCongrRight fun k => finCongr (h k).length, fun x => (h x.1).get x.2⟩

def FIso.rotate {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    {F : SFam L} {G : RFam L} (I : FIso F G) : FIso (F.rotate gs) (G.rotate gs') :=
  ⟨Equiv.sigmaCongr I.e fun i => Equiv.sigmaCongrRight fun m =>
      finCongr (lsk_layer hg (lsk_single (I.sk i)) m).length,
    fun x => (lsk_layer hg (lsk_single (I.sk x.1)) x.2.1).get x.2.2⟩

def FIso.integral {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    {x : Prefix.Regular L} {x' : RT L} (hx : skOf x = x'.sk) :
    FIso (SFam.integral gs x) (RFam.integral gs' x') :=
  ⟨Equiv.sigmaCongrRight fun m => finCongr (lsk_layer hg (lsk_single hx) m).length,
    fun y => (lsk_layer hg (lsk_single hx) y.1).get y.2⟩

/-- **The words of a tail against the roster's.** -/
def tailIso {N : ℕ} : (t : Prefix.Tail L N) → (t' : RTail L) → TailRel t t' →
    FIso (tailFam t) (rTailFam t')
  | .zero, .zero, _ => FIso.empty
  | .series _ _ _, .series _, h => FIso.series h
  | .rotate _ t, .rotate _ t', h => FIso.rotate h.1 (tailIso t t' h.2)
  | .add a b, .add a' b', h => FIso.add (tailIso a a' h.1) (tailIso b b' h.2)
  | .zero, .series _, h => (h : False).elim
  | .zero, .rotate _ _, h => (h : False).elim
  | .zero, .add _ _, h => (h : False).elim
  | .series _ _ _, .zero, h => (h : False).elim
  | .series _ _ _, .rotate _ _, h => (h : False).elim
  | .series _ _ _, .add _ _, h => (h : False).elim
  | .rotate _ _, .zero, h => (h : False).elim
  | .rotate _ _, .series _, h => (h : False).elim
  | .rotate _ _, .add _ _, h => (h : False).elim
  | .add _ _, .zero, h => (h : False).elim
  | .add _ _, .series _, h => (h : False).elim
  | .add _ _, .rotate _ _, h => (h : False).elim

/-! ## Lists of origins -/

/-- **Two lists of origins of the same shape**: equal creation stages, origin records with the same
syntactic data, and an `FIso` of every pair of families. -/
inductive OL : List (POrig L) → List (ROrig L) → Type 1 where
  | nil : OL [] []
  | cons {p : POrig L} {r : ROrig L} {ps : List (POrig L)} {rs : List (ROrig L)}
      (hb : p.born = r.born) (hs : skOf p.seed = r.seed.sk) (I : FIso p.fam r.fam)
      (tl : OL ps rs) : OL (p :: ps) (r :: rs)

theorem OL.length : {ps : List (POrig L)} → {rs : List (ROrig L)} → OL ps rs →
    ps.length = rs.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ tl => by simp [tl.length]

def OL.append : {ps ps' : List (POrig L)} → {rs rs' : List (ROrig L)} → OL ps rs → OL ps' rs' →
    OL (ps ++ ps') (rs ++ rs')
  | _, _, _, _, .nil, J => J
  | _, _, _, _, .cons hb hs I tl, J => .cons hb hs I (tl.append J)

def OL.mapRot {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs') :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → OL ps rs →
    OL (ps.map fun p => { p with fam := p.fam.rotate gs })
      (rs.map fun r => { r with fam := r.fam.rotate gs' })
  | _, _, .nil => .nil
  | _, _, .cons hb hs I tl => .cons hb hs (FIso.rotate hg I) (OL.mapRot hg tl)

def OL.ofMap (f : Prefix.Regular L → POrig L) (g : RT L → ROrig L)
    (hb : ∀ x y, skOf x = y.sk → (f x).born = (g y).born)
    (hs : ∀ x y, skOf x = y.sk → skOf (f x).seed = (g y).seed.sk)
    (hI : ∀ x y, skOf x = y.sk → FIso (f x).fam (g y).fam) :
    (xs : List (Prefix.Regular L)) → (ys : List (RT L)) → LSk xs ys → OL (xs.map f) (ys.map g)
  | [], [], _ => .nil
  | x :: xs, y :: ys, h =>
    .cons (hb x y (lsk_cons.mp h).1) (hs x y (lsk_cons.mp h).1) (hI x y (lsk_cons.mp h).1)
      (OL.ofMap f g hb hs hI xs ys (lsk_cons.mp h).2)
  | [], _ :: _, h => absurd h.length (by simp)
  | _ :: _, [], h => absurd h.length (by simp)

/-- The family isomorphism of the `i`-th pair. -/
def OL.get : {ps : List (POrig L)} → {rs : List (ROrig L)} → (h : OL ps rs) →
    (i : Fin ps.length) → FIso (ps.get i).fam (rs.get (Fin.cast h.length i)).fam
  | _, _, .nil, i => i.elim0
  | _, _, .cons _ _ I _, ⟨0, _⟩ => I
  | _, _, .cons _ _ _ tl, ⟨i + 1, hi⟩ => tl.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem OL.seed : {ps : List (POrig L)} → {rs : List (ROrig L)} → (h : OL ps rs) →
    (i : Fin ps.length) → skOf (ps.get i).seed = (rs.get (Fin.cast h.length i)).seed.sk
  | _, _, .nil, i => i.elim0
  | _, _, .cons _ hs _ _, ⟨0, _⟩ => hs
  | _, _, .cons _ _ _ tl, ⟨i + 1, hi⟩ => tl.seed ⟨i, Nat.lt_of_succ_lt_succ hi⟩

end I1ZSkel
