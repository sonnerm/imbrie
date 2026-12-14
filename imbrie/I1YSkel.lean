import imbrie.I1ZRoster
import imbrie.I1YRoster
import imbrie.I1ZSkel

/-! # I1YSkel · the prefix against the paper's roster, entry by entry (stage Y-1)

Round `i1c`, worker Z2. Log `I1Y_log.md`.

1. **Shape.** `run_relY`, `prunOLY`: `Prefix.run`, `SB.prun` have the shape of the paper's roster
   `I1YRoster.yRun`, `yPrun` (degree, visit, flip entry by entry; families isomorphic), at every
   sample (the roster's split scalars do not change syntactic data).
2. **Pair predicates.** For predicates `Qc` (coefficient records), `Qg` (generators), `Qp` (pending
   records) between a prefix sector and a roster term, closed under the prefix's constructors
   (`RunClosed`, `PendClosed`), every sector satisfies its predicate against its roster term:
   lists (`run_Q`), the words of the tail through `I1ZSkel.tailIso` (`tailIso_holds`), the pending
   families through `prunOLY` (`prun_Q`). Used twice: here with `Qz` (**a dead roster term carries
   the zero sector**: `run_zero`, `prun_zero`), and in `I1YP2*` with the norm bound of P2.

The isomorphisms are those of `I1ZSkel` (`FIso.ofList`, `add`, `series`, `rotate`, `integral`,
`tailIso`, `OL.*`); only the roster lists change. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1YSkel

open ImbrieModel PX.SB I1ZRoster I1ZSkel I1YRoster
open Birth.Geometry (Ival)
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## Lists related entry by entry -/

/-- **Two lists with the same syntactic data and a pair predicate, entry by entry.** -/
def LQ {b : Bool} (Q : Prefix.Term L b → RT L → Prop) (xs : List (Prefix.Term L b))
    (ys : List (RT L)) : Prop :=
  List.Forall₂ (fun x y => skOf x = y.sk ∧ Q x y) xs ys

section LQ
variable {b c : Bool}

theorem LQ.lsk {Q : Prefix.Term L b → RT L → Prop} {xs : List (Prefix.Term L b)} {ys : List (RT L)}
    (h : LQ Q xs ys) : LSk xs ys := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => exact lsk_cons.mpr ⟨hxy.1, ih⟩

theorem lq_append {Q : Prefix.Term L b → RT L → Prop} {xs xs' : List (Prefix.Term L b)}
    {ys ys' : List (RT L)} (h : LQ Q xs ys) (h' : LQ Q xs' ys') : LQ Q (xs ++ xs') (ys ++ ys') :=
  List.rel_append h h'

theorem lq_filter {Q : Prefix.Term L b → RT L → Prop} {xs : List (Prefix.Term L b)}
    {ys : List (RT L)} {p : Prefix.Term L b → Bool} {q : RT L → Bool} (h : LQ Q xs ys)
    (hpq : ∀ x y, skOf x = y.sk → p x = q y) : LQ Q (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    have hp := hpq x y hxy.1
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.filter_cons_of_pos (hp ▸ hx)]
      exact List.Forall₂.cons hxy ih
    · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg (hp ▸ hx)]
      exact ih

theorem lq_map {Q : Prefix.Term L b → RT L → Prop} {Q' : Prefix.Term L c → RT L → Prop}
    {xs : List (Prefix.Term L b)} {ys : List (RT L)} {f : Prefix.Term L b → Prefix.Term L c}
    {g : RT L → RT L} (h : LQ Q xs ys)
    (hfg : ∀ x y, skOf x = y.sk → Q x y → skOf (f x) = (g y).sk ∧ Q' (f x) (g y)) :
    LQ Q' (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons (hfg _ _ hxy.1 hxy.2) ih

theorem lq_flatMap {Q : Prefix.Term L b → RT L → Prop} {Q' : Prefix.Term L c → RT L → Prop}
    {xs : List (Prefix.Term L b)} {ys : List (RT L)} {f : Prefix.Term L b → List (Prefix.Term L c)}
    {g : RT L → List (RT L)} (h : LQ Q xs ys)
    (hfg : ∀ x y, skOf x = y.sk → Q x y → LQ Q' (f x) (g y)) :
    LQ Q' (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih =>
    simp only [List.flatMap_cons]
    exact lq_append (hfg _ _ hxy.1 hxy.2) ih

theorem lq_range_flatMap {Q : Prefix.Term L b → RT L → Prop} (N : ℕ)
    {f : ℕ → List (Prefix.Term L b)} {g : ℕ → List (RT L)} (h : ∀ k, LQ Q (f k) (g k)) :
    LQ Q ((List.range N).flatMap f) ((List.range N).flatMap g) := by
  induction N with
  | zero => exact List.Forall₂.nil
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append]
    refine lq_append ih ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact h N

theorem lq_get {Q : Prefix.Term L b → RT L → Prop} {xs : List (Prefix.Term L b)}
    {ys : List (RT L)} (h : LQ Q xs ys) (i : Fin xs.length) :
    skOf (xs.get i) = (ys.get (Fin.cast h.length_eq i)).sk ∧
      Q (xs.get i) (ys.get (Fin.cast h.length_eq i)) :=
  h.get i.2 (h.length_eq ▸ i.2)

theorem lq_single {Q : Prefix.Term L b → RT L → Prop} {x : Prefix.Term L b} {y : RT L}
    (hs : skOf x = y.sk) (hq : Q x y) : LQ Q [x] [y] :=
  List.Forall₂.cons ⟨hs, hq⟩ List.Forall₂.nil

end LQ

/-! ## Closure of a pair predicate under the bracket and the scalars -/

/-- The bracket of related terms is related. -/
def BrC (Qg : Prefix.Generator L → RT L → Prop) (Q : Prefix.Regular L → RT L → Prop) : Prop :=
  ∀ g g' x y, skOf g = g'.sk → Qg g g' → skOf x = y.sk → Q x y →
    Q (Prefix.bracket g x) (rBracket g' y)

/-- A nonnegative rational scalar on related terms keeps them related. -/
def ScC (Q : Prefix.Regular L → RT L → Prop) : Prop :=
  ∀ (c : ℚ) x y, 0 ≤ c → Q x y → Q (Prefix.scale (c : ℝ) x) (rScale c y)

section Words
variable {Qg : Prefix.Generator L → RT L → Prop} {Q : Prefix.Regular L → RT L → Prop}

theorem sk_bracket {g : Prefix.Generator L} {g' : RT L} {x : Prefix.Regular L} {y : RT L}
    (hg : skOf g = g'.sk) (hx : skOf x = y.sk) : skOf (Prefix.bracket g x) = (rBracket g' y).sk := by
  obtain ⟨hgd, hgv, hgf⟩ := sk_eq_iff.mp hg
  obtain ⟨hxd, hxv, hxf⟩ := sk_eq_iff.mp hx
  rw [sk_eq_iff]
  exact ⟨by simp [Prefix.bracket, rBracket, hgd, hxd], by simp [Prefix.bracket, rBracket, hgv, hxv],
    by simp [Prefix.bracket, rBracket, hgf, hxf]⟩

theorem lq_children (hb : BrC Qg Q) {g : Prefix.Generator L} {g' : RT L} (hg : skOf g = g'.sk)
    (hgq : Qg g g') {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LQ Q xs ys) :
    LQ Q (Prefix.children g xs) (rChildren g' ys) := by
  unfold Prefix.children rChildren
  apply lq_flatMap h
  intro x y hxy hq
  obtain ⟨-, hgv, -⟩ := sk_eq_iff.mp hg
  obtain ⟨-, hxv, -⟩ := sk_eq_iff.mp hxy
  have hj : Prefix.Joins g.visit x.visit ↔ rJoins g'.visit y.visit = true := by
    rw [hgv, hxv]; simp [rJoins, Prefix.Joins]
  by_cases hJ : Prefix.Joins g.visit x.visit
  · have hJ' : rJoins g'.visit y.visit = true := hj.mp hJ
    simp only [hJ, hJ', ↓reduceIte]
    exact lq_single (sk_bracket hg hxy) (hb g g' x y hg hgq hxy hq)
  · have hJ' : ¬ rJoins g'.visit y.visit = true := fun h' => hJ (hj.mpr h')
    simp only [hJ, hJ', ↓reduceIte, Bool.false_eq_true]
    exact List.Forall₂.nil

theorem lq_layer (hb : BrC Qg Q) {gs : List (Prefix.Generator L)} {gs' : List (RT L)}
    (hg : LQ Qg gs gs') {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LQ Q xs ys) (p : ℕ) :
    LQ Q (Prefix.layer gs xs p) (rLayer gs' ys p) := by
  induction p with
  | zero => exact h
  | succ p ih => exact lq_flatMap hg (fun g g' hgg hq => lq_children hb hgg hq ih)

theorem lq_scale (hs : ScC Q) {c : ℚ} (hc : 0 ≤ c) {xs : List (Prefix.Regular L)}
    {ys : List (RT L)} (h : LQ Q xs ys) :
    LQ Q (xs.map (Prefix.scale (c : ℝ))) (ys.map (rScale c)) :=
  lq_map h (fun x y hxy hq => ⟨hxy, hs c x y hc hq⟩)

theorem cast_principal (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) = ((((k + 1 : ℚ) / ((k + 2).factorial : ℚ)) : ℚ) : ℝ) := by
  push_cast; ring

theorem cast_inv_fact (m : ℕ) : ((m.factorial : ℝ)⁻¹) = ((((m.factorial : ℚ))⁻¹ : ℚ) : ℝ) := by
  push_cast; ring

theorem lq_correction (hb : BrC Qg Q) (hs : ScC Q) {gs : List (Prefix.Generator L)}
    {gs' : List (RT L)} (hg : LQ Qg gs gs') {off ord : List (Prefix.Regular L)}
    {off' ord' : List (RT L)} (ho : LQ Q off off') (hr : LQ Q ord ord') (k : ℕ) :
    LQ Q (Prefix.correction gs off ord k) (rCorrection gs' off' ord' k) := by
  unfold Prefix.correction rCorrection
  rw [cast_principal, cast_inv_fact]
  exact lq_append (lq_scale hs (by positivity) (lq_layer hb hg ho _))
    (lq_scale hs (by positivity) (lq_layer hb hg hr _))

end Words

/-! ## The run -/

/-- The words of a tail against a roster tail, with the pair predicates (`Q` on the words, `Qg` on
the generators of every rotation). -/
def TailQ {N : ℕ} (Q : Prefix.Regular L → RT L → Prop) (Qg : Prefix.Generator L → RT L → Prop) :
    Prefix.Tail L N → RTail L → Prop
  | .zero, .zero => True
  | .series w _ _, .series w' => ∀ k, LQ Q (w k) (w' k)
  | .rotate gs t, .rotate gs' t' => LQ Qg gs gs' ∧ TailQ Q Qg t t'
  | .add a b, .add a' b' => TailQ Q Qg a a' ∧ TailQ Q Qg b b'
  | _, _ => False

theorem TailQ.rel {N : ℕ} {Q : Prefix.Regular L → RT L → Prop}
    {Qg : Prefix.Generator L → RT L → Prop} :
    (t : Prefix.Tail L N) → (t' : RTail L) → TailQ Q Qg t t' → TailRel t t'
  | .zero, .zero, _ => trivial
  | .series _ _ _, .series _, h => fun k => (h k).lsk
  | .rotate _ t, .rotate _ t', h => ⟨h.1.lsk, TailQ.rel t t' h.2⟩
  | .add a b, .add a' b', h => ⟨TailQ.rel a a' h.1, TailQ.rel b b' h.2⟩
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

/-- **A prefix state against a roster state, with the pair predicates.** -/
structure RunQ {N : ℕ} (Q : Prefix.Regular L → RT L → Prop) (Qg : Prefix.Generator L → RT L → Prop)
    (s : Prefix.State L N) (r : RState L) : Prop where
  diag : LQ Q s.diagonal r.diagonal
  reg : LQ Q s.regular r.regular
  tail : TailQ Q Qg s.tail r.tail

theorem RunQ.rel {N : ℕ} {Q : Prefix.Regular L → RT L → Prop}
    {Qg : Prefix.Generator L → RT L → Prop} {s : Prefix.State L N} {r : RState L}
    (h : RunQ Q Qg s r) : RunRel s r :=
  ⟨h.diag.lsk, h.reg.lsk, TailQ.rel _ _ h.tail⟩

/-- **The closure hypotheses for the regular part**: hard letters, the two sides of a split, the
inverse of an off part, brackets, nonnegative scalars. -/
structure RunClosed (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (Qc : Prefix.Regular L → RT L → Prop) (Qg : Prefix.Generator L → RT L → Prop) : Prop where
  leaf : ∀ i : Fin L, mask (o + i) = true → Qc (Prefix.leaf γ ω o i) (rLeaf i)
  diag : ∀ x y, skOf x = y.sk → Qc x y → Qc (Prefix.diagonalPart x) (yDiag y)
  off : ∀ x y, skOf x = y.sk → Qc x y → Qc (Prefix.offPart x) (yOff y)
  gen : ∀ x y, skOf x = y.sk → Qc x y →
    Qg (Prefix.invert χ n ω o (Prefix.offPart x)) (yOff y)
  br : BrC Qg Qc
  sc : ScC Qc

theorem lq_leaves (γ : ℝ) (ω : Disorder) (o : ℤ) (mask : ℤ → Bool)
    {Q : Prefix.Regular L → RT L → Prop} (b : Bool)
    (hl : ∀ i : Fin L, mask (o + i) = b → Q (Prefix.leaf γ ω o i) (rLeaf i)) :
    LQ Q ((Prefix.leaves γ ω o L).filter fun x => mask (o + x.visit.lo) == b)
      ((rLeaves L).filter fun x => mask (o + x.visit.lo) == b) := by
  unfold Prefix.leaves rLeaves
  have key : ∀ (m : ℕ) (f : Fin m → Fin L),
      LQ Q ((List.ofFn fun i => Prefix.leaf γ ω o (f i)).filter fun x => mask (o + x.visit.lo) == b)
        ((List.ofFn fun i => rLeaf (f i)).filter fun x => mask (o + x.visit.lo) == b) := by
    intro m
    induction m with
    | zero => intro f; exact List.Forall₂.nil
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.ofFn_succ]
      by_cases hm : (mask (o + (f 0).val) == b) = true
      · rw [List.filter_cons_of_pos (by simpa [Prefix.leaf, Ival.point] using hm),
          List.filter_cons_of_pos (by simpa [rLeaf, Ival.point] using hm)]
        refine List.Forall₂.cons ⟨rfl, hl (f 0) (by simpa using hm)⟩ (ih _)
      · rw [List.filter_cons_of_neg (by simpa [Prefix.leaf, Ival.point] using hm),
          List.filter_cons_of_neg (by simpa [rLeaf, Ival.point] using hm)]
        exact ih _
  exact key L id

theorem filter_beq_true (xs : List (Prefix.Regular L)) (f : Prefix.Regular L → Bool) :
    xs.filter (fun x => f x == true) = xs.filter f :=
  List.filter_congr (fun x _ => by cases f x <;> rfl)

theorem rfilter_beq_true (xs : List (RT L)) (f : RT L → Bool) :
    xs.filter (fun x => f x == true) = xs.filter f :=
  List.filter_congr (fun x _ => by cases f x <;> rfl)

theorem filter_beq_false (xs : List (Prefix.Regular L)) (f : Prefix.Regular L → Bool) :
    xs.filter (fun x => f x == false) = xs.filter (fun x => !f x) :=
  List.filter_congr (fun x _ => by cases f x <;> rfl)

theorem rfilter_beq_false (xs : List (RT L)) (f : RT L → Bool) :
    xs.filter (fun x => f x == false) = xs.filter (fun x => !f x) :=
  List.filter_congr (fun x _ => by cases f x <;> rfl)

theorem advance_Q {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {γ : ℝ} {ω : Disorder} {o : ℤ}
    {Qc : Prefix.Regular L → RT L → Prop} {Qg : Prefix.Generator L → RT L → Prop}
    (hQ : RunClosed χ n mask γ ω o Qc Qg) {N : ℕ} (j : ℕ) {s : Prefix.State L N} {r : RState L}
    (h : RunQ Qc Qg s r) : RunQ Qc Qg (Prefix.advance χ n ω o j s) (yAdvance N j r) := by
  obtain ⟨hd, hr, ht⟩ := h
  have hc : LQ Qc (s.regular.filter (Prefix.select j)) (r.regular.filter (rSelect j)) :=
    lq_filter hr (fun x y hxy => by simp [Prefix.select, rSelect, (sk_eq_iff.mp hxy).1])
  have hn : LQ Qc (s.regular.filter fun x => !Prefix.select j x)
      (r.regular.filter fun x => !rSelect j x) :=
    lq_filter hr (fun x y hxy => by simp [Prefix.select, rSelect, (sk_eq_iff.mp hxy).1])
  have hds : LQ Qc (s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) :=
    lq_append hd (lq_map hc (fun x y hxy hq => ⟨hxy, hQ.diag x y hxy hq⟩))
  have hoff : LQ Qc ((s.regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) :=
    lq_map hc (fun x y hxy hq => ⟨hxy, hQ.off x y hxy hq⟩)
  have hgs : LQ Qg (Prefix.generators χ n ω o j s) (yGens j r) := by
    unfold Prefix.generators yGens
    rw [List.map_map]
    exact lq_map hc (fun x y hxy hq => ⟨hxy, hQ.gen x y hxy hq⟩)
  have hord := lq_append hds hn
  refine ⟨hds, lq_append hn (lq_range_flatMap N (lq_correction hQ.br hQ.sc hgs hoff hord)), ?_⟩
  exact ⟨⟨hgs, ht⟩, fun k => lq_correction hQ.br hQ.sc hgs hoff hord (k + N)⟩

/-- **Every list and every tail word of the prefix satisfies the pair predicates against the
paper's roster.** -/
theorem run_Q {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {γ : ℝ} {ω : Disorder} {o : ℤ}
    {Qc : Prefix.Regular L → RT L → Prop} {Qg : Prefix.Generator L → RT L → Prop}
    (hQ : RunClosed χ n mask γ ω o Qc Qg) (N k : ℕ) :
    RunQ Qc Qg (Prefix.run χ n N mask γ ω o L k) (yRun N mask o L k) := by
  induction k with
  | zero =>
    have h := lq_leaves γ ω o mask (Q := Qc) true hQ.leaf
    rw [filter_beq_true, rfilter_beq_true] at h
    exact ⟨List.Forall₂.nil, h, trivial⟩
  | succ k ih => exact advance_Q hQ (k + 1) ih

/-! ## The shape alone -/

/-- The trivial pair predicate. -/
def QT {b : Bool} (_x : Prefix.Term L b) (_y : RT L) : Prop := True

theorem closed_true (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) :
    RunClosed (L := L) χ n mask γ ω o QT QT :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- **The prefix run has the shape of the paper's roster**, at every sample. -/
theorem run_relY (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (L k : ℕ) : RunRel (Prefix.run χ n N mask γ ω o L k) (yRun N mask o L k) :=
  (run_Q (closed_true χ n mask γ ω o) N k).rel

/-- **The pending families of the prefix against the paper's roster**, at every sample. -/
def prunOLY (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (L : ℕ) : (k : ℕ) → OL (prun χ n N mask γ ω o L k) (yPrun N mask o L k)
  | 0 => OL.ofMap (fun x => ⟨0, x, SFam.ofList [x]⟩) (fun y => ⟨0, y, RFam.ofList [y]⟩)
      (fun _ _ _ => rfl) (fun _ _ h => h) (fun _ _ h => FIso.ofList (lsk_single h))
      ((Prefix.leaves γ ω o L).filter fun x => !mask (o + x.visit.lo))
      ((rLeaves L).filter fun x => !mask (o + x.visit.lo))
      (lsk_filter (lsk_leaves γ ω o L) (fun x y hxy => by rw [(sk_eq_iff.mp hxy).2.1]))
  | k + 1 =>
    have hr := (run_relY χ n N mask γ ω o L k).reg
    have hc : LSk ((Prefix.run χ n N mask γ ω o L k).regular.filter (Prefix.select (k + 1)))
        ((yRun N mask o L k).regular.filter (rSelect (k + 1))) :=
      lsk_filter hr (fun x y hxy => by simp [Prefix.select, rSelect, (sk_eq_iff.mp hxy).1])
    have hoff : LSk (((Prefix.run χ n N mask γ ω o L k).regular.filter
        (Prefix.select (k + 1))).map Prefix.offPart)
        (((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yOff) :=
      lsk_map hc (fun _ _ h => h)
    have hgs : LSk (Prefix.generators χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k))
        (yGens (k + 1) (yRun N mask o L k)) := lsk_map_left hoff (fun _ => rfl)
    OL.append (OL.mapRot hgs (prunOLY χ n N mask γ ω o L k))
      (OL.ofMap
        (fun x => ⟨k + 1, Prefix.residual χ n ω o x,
          SFam.integral (Prefix.generators χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k))
            (Prefix.residual χ n ω o x)⟩)
        (fun y => ⟨k + 1, y, RFam.integral (yGens (k + 1) (yRun N mask o L k)) y⟩)
        (fun _ _ _ => rfl) (fun _ _ h => h) (fun _ _ h => FIso.integral hgs h)
        (((Prefix.run χ n N mask γ ω o L k).regular.filter (Prefix.select (k + 1))).map
          Prefix.offPart)
        (((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yOff) hoff)

/-! ## Families: the pair predicate along the isomorphisms -/

/-- **The pair predicate holds along a family isomorphism** (forward form). -/
def HoldsF (Q : Prefix.Regular L → RT L → Prop) {F : SFam L} {G : RFam L} (I : FIso F G) : Prop :=
  ∀ i, Q (F.term i) (G.term (I.e i))

theorem HoldsF.symm {Q : Prefix.Regular L → RT L → Prop} {F : SFam L} {G : RFam L} {I : FIso F G}
    (h : HoldsF Q I) (j : G.idx) : Q (F.term (I.e.symm j)) (G.term j) := by
  have := h (I.e.symm j)
  rwa [Equiv.apply_symm_apply] at this

section Holds
variable {Q : Prefix.Regular L → RT L → Prop} {Qg : Prefix.Generator L → RT L → Prop}

theorem holds_ofList {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LQ Q xs ys) :
    HoldsF Q (FIso.ofList h.lsk) := fun i => (lq_get h i).2

theorem holds_add {F F' : SFam L} {G G' : RFam L} {I : FIso F G} {J : FIso F' G'}
    (hI : HoldsF Q I) (hJ : HoldsF Q J) : HoldsF Q (FIso.add I J) := by
  rintro (i | i)
  · exact hI i
  · exact hJ i

theorem holds_series {w : ℕ → List (Prefix.Regular L)} {w' : ℕ → List (RT L)}
    (h : ∀ k, LQ Q (w k) (w' k)) : HoldsF Q (FIso.series (fun k => (h k).lsk)) := by
  rintro ⟨k, i⟩
  exact (lq_get (h k) i).2

theorem holds_rotate (hb : BrC Qg Q) (hs : ScC Q) {gs : List (Prefix.Generator L)}
    {gs' : List (RT L)} (hg : LQ Qg gs gs') {F : SFam L} {G : RFam L} {I : FIso F G}
    (hI : HoldsF Q I) : HoldsF Q (FIso.rotate hg.lsk I) := by
  rintro ⟨i, m, k⟩
  have hl := lq_layer hb hg (lq_single (I.sk i) (hI i)) m
  have hk := lq_get hl k
  show Q (Prefix.scale ((m.factorial : ℝ)⁻¹) _) (rScale ((m.factorial : ℚ)⁻¹) _)
  rw [cast_inv_fact]
  exact hs _ _ _ (by positivity) hk.2

theorem holds_integral (hb : BrC Qg Q) (hs : ScC Q) {gs : List (Prefix.Generator L)}
    {gs' : List (RT L)} (hg : LQ Qg gs gs') {x : Prefix.Regular L} {x' : RT L}
    (hx : skOf x = x'.sk) (hq : Q x x') : HoldsF Q (FIso.integral hg.lsk hx) := by
  rintro ⟨m, k⟩
  have hl := lq_layer hb hg (lq_single hx hq) m
  have hk := lq_get hl k
  show Q (Prefix.scale (((m + 1).factorial : ℝ)⁻¹) _) (rScale ((((m + 1).factorial : ℕ) : ℚ)⁻¹) _)
  rw [cast_inv_fact]
  exact hs _ _ _ (by positivity) hk.2

/-- **The words of a tail satisfy the predicate along `I1ZSkel.tailIso`.** -/
theorem tailIso_holds (hb : BrC Qg Q) (hs : ScC Q) {N : ℕ} :
    (t : Prefix.Tail L N) → (t' : RTail L) → (h : TailQ Q Qg t t') →
      HoldsF Q (tailIso t t' (TailQ.rel t t' h))
  | .zero, .zero, _ => fun e => e.elim
  | .series _ _ _, .series _, h => holds_series h
  | .rotate _ t, .rotate _ t', h => holds_rotate hb hs h.1 (tailIso_holds hb hs t t' h.2)
  | .add a b, .add a' b', h =>
    holds_add (tailIso_holds hb hs a a' h.1) (tailIso_holds hb hs b b' h.2)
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

end Holds

/-! ## Origins -/

/-- The pair predicate on every origin record and every family member of a list of origins. -/
def OL.AllQ (Q : Prefix.Regular L → RT L → Prop) :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → OL ps rs → Prop
  | _, _, .nil => True
  | _, _, @OL.cons _ p r _ _ _ _ I tl => Q p.seed r.seed ∧ HoldsF Q I ∧ OL.AllQ Q tl

theorem OL.AllQ.get {Q : Prefix.Regular L → RT L → Prop} :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → (h : OL ps rs) → OL.AllQ Q h →
      ∀ i : Fin ps.length, Q (ps.get i).seed (rs.get (Fin.cast h.length i)).seed ∧
        HoldsF Q (h.get i)
  | _, _, .nil, _, i => i.elim0
  | _, _, .cons _ _ _ _, hq, ⟨0, _⟩ => ⟨hq.1, hq.2.1⟩
  | _, _, .cons _ _ _ tl, hq, ⟨i + 1, hi⟩ => OL.AllQ.get tl hq.2.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem OL.AllQ.append {Q : Prefix.Regular L → RT L → Prop} :
    {ps ps' : List (POrig L)} → {rs rs' : List (ROrig L)} → (I : OL ps rs) → (J : OL ps' rs') →
      OL.AllQ Q I → OL.AllQ Q J → OL.AllQ Q (I.append J)
  | _, _, _, _, .nil, _, _, hJ => hJ
  | _, _, _, _, .cons _ _ _ tl, J, hI, hJ => ⟨hI.1, hI.2.1, OL.AllQ.append tl J hI.2.2 hJ⟩

theorem OL.AllQ.mapRot {Q : Prefix.Regular L → RT L → Prop}
    {Qg : Prefix.Generator L → RT L → Prop} (hb : BrC Qg Q) (hs : ScC Q)
    {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LQ Qg gs gs') :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → (I : OL ps rs) → OL.AllQ Q I →
      OL.AllQ Q (OL.mapRot hg.lsk I)
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ tl, hI =>
    ⟨hI.1, holds_rotate hb hs hg hI.2.1, OL.AllQ.mapRot hb hs hg tl hI.2.2⟩

/-- **The closure hypotheses for the pending part**: soft letters, residuals of off parts, brackets,
nonnegative scalars. -/
structure PendClosed (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (Qc : Prefix.Regular L → RT L → Prop) (Qg : Prefix.Generator L → RT L → Prop)
    (Qp : Prefix.Regular L → RT L → Prop) : Prop where
  soft : ∀ i : Fin L, mask (o + i) = false → Qp (Prefix.leaf γ ω o i) (rLeaf i)
  res : ∀ x y, skOf x = y.sk → Qc x y →
    Qp (Prefix.residual χ n ω o (Prefix.offPart x)) (yOff y)
  br : BrC Qg Qp
  sc : ScC Qp

theorem allQ_ofMap {Q : Prefix.Regular L → RT L → Prop} (f : Prefix.Regular L → POrig L)
    (g : RT L → ROrig L) (hb : ∀ x y, skOf x = y.sk → (f x).born = (g y).born)
    (hs : ∀ x y, skOf x = y.sk → skOf (f x).seed = (g y).seed.sk)
    (hI : ∀ x y, skOf x = y.sk → FIso (f x).fam (g y).fam) (Q' : Prefix.Regular L → RT L → Prop)
    (hq : ∀ x y (h : skOf x = y.sk), Q' x y → Q (f x).seed (g y).seed ∧ HoldsF Q (hI x y h)) :
    (xs : List (Prefix.Regular L)) → (ys : List (RT L)) → (h : LSk xs ys) → LQ Q' xs ys →
      OL.AllQ Q (OL.ofMap f g hb hs hI xs ys h)
  | [], [], _, _ => trivial
  | x :: xs, y :: ys, h, hq' => by
    obtain ⟨⟨-, hq1⟩, hrest⟩ := List.forall₂_cons.mp hq'
    have e := hq x y (lsk_cons.mp h).1 hq1
    simp only [OL.ofMap, OL.AllQ]
    exact ⟨e.1, e.2, allQ_ofMap f g hb hs hI Q' hq xs ys (lsk_cons.mp h).2 hrest⟩
  | [], _ :: _, h, _ => absurd h.length (by simp)
  | _ :: _, [], h, _ => absurd h.length (by simp)

/-- **Every origin record and every member of every pending family satisfies the pending predicate
against the paper's roster**, along `prunOLY`. -/
theorem prun_Q {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {γ : ℝ} {ω : Disorder} {o : ℤ}
    {Qc : Prefix.Regular L → RT L → Prop} {Qg : Prefix.Generator L → RT L → Prop}
    {Qp : Prefix.Regular L → RT L → Prop} (hQ : RunClosed χ n mask γ ω o Qc Qg)
    (hP : PendClosed χ n mask γ ω o Qc Qg Qp) (N : ℕ) :
    (k : ℕ) → OL.AllQ Qp (prunOLY χ n N mask γ ω o L k)
  | 0 => by
    have h := lq_leaves γ ω o mask (Q := Qp) false hP.soft
    rw [filter_beq_false, rfilter_beq_false] at h
    exact allQ_ofMap _ _ _ _ _ Qp (fun x y hs hq => ⟨hq, holds_ofList (lq_single hs hq)⟩) _ _ _ h
  | k + 1 => by
    have hR := run_Q hQ N k
    have hc : LQ Qc ((Prefix.run χ n N mask γ ω o L k).regular.filter (Prefix.select (k + 1)))
        ((yRun N mask o L k).regular.filter (rSelect (k + 1))) :=
      lq_filter hR.reg (fun x y hxy => by simp [Prefix.select, rSelect, (sk_eq_iff.mp hxy).1])
    have hgs : LQ Qg (Prefix.generators χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k))
        (yGens (k + 1) (yRun N mask o L k)) := by
      unfold Prefix.generators yGens
      rw [List.map_map]
      exact lq_map hc (fun x y hxy hq => ⟨hxy, hQ.gen x y hxy hq⟩)
    have hres : LQ (fun x y => ∃ x0 y0, skOf x0 = y0.sk ∧ Qc x0 y0 ∧ x = Prefix.offPart x0 ∧
        y = yOff y0)
        (((Prefix.run χ n N mask γ ω o L k).regular.filter (Prefix.select (k + 1))).map
          Prefix.offPart)
        (((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yOff) :=
      lq_map hc (fun x y hxy hq => ⟨hxy, x, y, hxy, hq, rfl, rfl⟩)
    refine OL.AllQ.append _ _ (OL.AllQ.mapRot hP.br hP.sc hgs _ (prun_Q hQ hP N k)) ?_
    refine allQ_ofMap _ _ _ _ _ _ ?_ _ _ _ hres
    rintro x y hs ⟨x0, y0, hs0, hq0, rfl, rfl⟩
    have hr := hP.res x0 y0 hs0 hq0
    exact ⟨hr, holds_integral (x := Prefix.residual χ n ω o (Prefix.offPart x0)) hP.br hP.sc hgs hs hr⟩

/-! ## A dead roster term carries the zero sector -/

/-- **The zero predicate**: if the roster term is dead (weight `0`), the sector's row is zero. -/
def Qz {b : Bool} (x : Prefix.Term L b) (y : RT L) : Prop := y.wt = 0 → x.row = 0

theorem value_of_row_zero {b : Bool} {x : Prefix.Term L b} (h : x.row = 0) : x.value = 0 := by
  ext s t
  simp [Prefix.Term.value, GraphRotation.op, h]

theorem scale_row_zero (c : ℝ) {x : Prefix.Regular L} (h : x.row = 0) : (Prefix.scale c x).row = 0 := by
  funext s; simp [Prefix.scale, h]

theorem closed_zero (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) :
    RunClosed (L := L) χ n mask γ ω o Qz Qz where
  leaf := fun i _ h => absurd h (by simp [rLeaf])
  diag := by
    intro x y hxy hq hw
    have hf : x.flip = y.flip := (sk_eq_iff.mp hxy).2.2
    by_cases h0 : y.flip = 0
    · have hw' : y.wt = 0 := by
        have : dFlag y * y.wt = 0 := hw
        simpa [dFlag, h0] using this
      unfold Prefix.diagonalPart
      exact scale_row_zero _ (hq hw')
    · funext s
      simp [Prefix.diagonalPart, Prefix.scale, hf, h0]
  off := by
    intro x y hxy hq hw
    have hf : x.flip = y.flip := (sk_eq_iff.mp hxy).2.2
    by_cases h0 : y.flip = 0
    · funext s
      simp [Prefix.offPart, Prefix.scale, hf, h0]
    · have hw' : y.wt = 0 := by
        have : oFlag y * y.wt = 0 := hw
        simpa [oFlag, h0] using this
      unfold Prefix.offPart
      exact scale_row_zero _ (hq hw')
  gen := by
    intro x y hxy hq hw
    have hf : x.flip = y.flip := (sk_eq_iff.mp hxy).2.2
    have hoff : (Prefix.offPart x).row = 0 := by
      by_cases h0 : y.flip = 0
      · funext s
        simp [Prefix.offPart, Prefix.scale, hf, h0]
      · have hw' : y.wt = 0 := by
          have : oFlag y * y.wt = 0 := hw
          simpa [oFlag, h0] using this
        unfold Prefix.offPart
        exact scale_row_zero _ (hq hw')
    funext s
    show χ.fδ _ _ * (Prefix.offPart x).row s = 0
    rw [hoff]; simp
  br := by
    intro g g' x y _ hg _ hx hw
    have hw' : 2 * g'.wt * y.wt = 0 := hw
    funext s
    rcases mul_eq_zero.mp hw' with h | h
    · have hg0 : g.row = 0 := hg (by simpa using h)
      simp [Prefix.bracket, hg0]
    · have hx0 : x.row = 0 := hx h
      simp [Prefix.bracket, hx0]
  sc := by
    intro c x y _ hq hw
    have hw' : c * y.wt = 0 := hw
    rcases mul_eq_zero.mp hw' with h | h
    · funext s; simp [Prefix.scale, h]
    · exact scale_row_zero _ (hq h)

theorem pclosed_zero (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) :
    PendClosed (L := L) χ n mask γ ω o Qz Qz Qz where
  soft := fun i _ h => absurd h (by simp [rLeaf])
  res := by
    intro x y hxy hq hw
    have hoff : (Prefix.offPart x).row = 0 := (closed_zero χ n mask γ ω o).off x y hxy hq hw
    funext s
    rw [Prefix.residual_filter, hoff]
    simp
  br := (closed_zero χ n mask γ ω o).br
  sc := (closed_zero χ n mask γ ω o).sc

/-- **Every dead roster term of the regular part carries the zero sector**, at every sample. -/
theorem run_zero (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (L k : ℕ) : RunQ Qz Qz (Prefix.run χ n N mask γ ω o L k) (yRun N mask o L k) :=
  run_Q (closed_zero χ n mask γ ω o) N k

/-- **Every dead pending roster term carries the zero sector**, at every sample. -/
theorem prun_zero (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (L k : ℕ) : OL.AllQ Qz (prunOLY χ n N mask γ ω o L k) :=
  prun_Q (closed_zero χ n mask γ ω o) (pclosed_zero χ n mask γ ω o) N k

end I1YSkel
