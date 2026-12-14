import imbrie.CDReplay
import imbrie.CDOwners
import imbrie.CDPrune
import imbrie.CertificatePly

/-! # The certificate machine (paper section A)

A nondeterministic interval process between closed stages. Every theorem about
`Reachable` states covers every tie-breaking, every order of the coalescence moves,
every admissible padding and every choice of active seeds (the star of the paper).

Generic plan lemmas come first: substitution of plans (`bind`), transfer along
`Tree.Same`, and the replay of `CDReplay` restricted to a finite set of inputs. -/

noncomputable section
namespace ImbrieModel.CD
open Finset

/-! ## Plans -/

namespace Plan
variable {ι κ : Type*}

def atoms [DecidableEq ι] : Plan ι → Finset ι
  | .atom i => {i}
  | .join l r => l.atoms ∪ r.atoms

theorem first_mem [DecidableEq ι] (p : Plan ι) : p.first ∈ p.atoms := by
  induction p with
  | atom i => simp [first, atoms]
  | join l r ih _ => simp [first, atoms, ih]

def bind : Plan ι → (ι → Plan κ) → Plan κ
  | .atom i, f => f i
  | .join l r, f => .join (l.bind f) (r.bind f)

theorem eval_bind (p : Plan ι) (f : ι → Plan κ) (old : κ → Object) :
    (p.bind f).eval old = p.eval (fun i => (f i).eval old) := by
  induction p with
  | atom i => rfl
  | join l r ihl ihr => simp [bind, eval, ihl, ihr]

theorem atoms_bind [DecidableEq ι] [DecidableEq κ] (p : Plan ι) (f : ι → Plan κ) :
    (p.bind f).atoms = p.atoms.biUnion (fun i => (f i).atoms) := by
  induction p with
  | atom i => simp [bind, atoms]
  | join l r ihl ihr => simp [bind, atoms, ihl, ihr, Finset.union_biUnion]

theorem legal_bind [DecidableEq ι] {g : Geometry} (p : Plan ι) (f : ι → Plan κ)
    (old : κ → Object) (hf : ∀ i ∈ p.atoms, (f i).Legal g old)
    (hp : p.Legal g (fun i => (f i).eval old)) : (p.bind f).Legal g old := by
  induction p with
  | atom i => exact hf i (by simp [atoms])
  | join l r ihl ihr =>
    obtain ⟨hl, hr, e⟩ := hp
    refine ⟨ihl (fun i hi => hf i (by simp [atoms, hi])) hl,
      ihr (fun i hi => hf i (by simp [atoms, hi])) hr, ?_⟩
    rw [eval_bind, eval_bind]
    exact e

theorem same_eval [DecidableEq ι] (p : Plan ι) {o₁ o₂ : ι → Object}
    (h : ∀ i ∈ p.atoms, Tree.Same (o₁ i) (o₂ i)) : Tree.Same (p.eval o₁) (p.eval o₂) := by
  induction p with
  | atom i => exact h i (by simp [atoms])
  | join l r ihl ihr =>
    exact Tree.same_join (ihl fun i hi => h i (by simp [atoms, hi]))
      (ihr fun i hi => h i (by simp [atoms, hi]))

theorem legal_of_same [DecidableEq ι] {g : Geometry} (p : Plan ι) {o₁ o₂ : ι → Object}
    (h : ∀ i ∈ p.atoms, Tree.Same (o₁ i) (o₂ i)) (hp : p.Legal g o₂) : p.Legal g o₁ := by
  induction p with
  | atom i => trivial
  | join l r ihl ihr =>
    obtain ⟨hl, hr, e⟩ := hp
    have hl' : ∀ i ∈ l.atoms, Tree.Same (o₁ i) (o₂ i) := fun i hi => h i (by simp [atoms, hi])
    have hr' : ∀ i ∈ r.atoms, Tree.Same (o₁ i) (o₂ i) := fun i hi => h i (by simp [atoms, hi])
    exact ⟨ihl hl' hl, ihr hr' hr, Tree.legal_same (same_eval l hl') (same_eval r hr') e⟩

/-- The result of a plan contains every input, with at least its mass; a processed
result is its single input. -/
theorem eval_represents [DecidableEq ι] (p : Plan ι) (old : ι → Object) :
    ∀ i ∈ p.atoms, (p.eval old).Represents (old i) := by
  induction p with
  | atom i => intro j hj; simp [atoms] at hj; subst hj; exact .refl _
  | join l r ihl ihr =>
    intro j hj
    simp only [atoms, mem_union] at hj
    rcases hj with hj | hj
    · exact (Object.join_left ..).trans (ihl j hj)
    · exact (Object.join_right ..).trans (ihr j hj)

/-- A waiting result contains a waiting input, whose mass it dominates. -/
theorem eval_wait [DecidableEq ι] {g : Geometry} (p : Plan ι) (old : ι → Object)
    (hp : p.Legal g old) (w : (p.eval old).wait = true) :
    ∃ i ∈ p.atoms, (old i).wait = true := by
  induction p with
  | atom i => exact ⟨i, by simp [atoms], w⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, e⟩ := hp
    rcases e.waiting with h | h
    · obtain ⟨i, hi, hw⟩ := ihl hl h
      exact ⟨i, by simp [atoms, hi], hw⟩
    · obtain ⟨i, hi, hw⟩ := ihr hr h
      exact ⟨i, by simp [atoms, hi], hw⟩

theorem eval_processed (p : Plan ι) (old : ι → Object) (w : (p.eval old).wait = false) :
    ∃ i, p = .atom i := by
  cases p with
  | atom i => exact ⟨i, rfl⟩
  | join l r => simp [eval, Object.join] at w

/-! ### Replay on a finite set of inputs -/

variable [DecidableEq κ]

structure ForestOn (g : Geometry) (dest : Object) (S : Finset ι) (s : ι → Tree κ) : Prop where
  valid : ∀ i ∈ S, (s i).Valid g
  separated : ∀ i ∈ S, ∀ j ∈ S, s i = s j ∨ Disjoint (s i).ids (s j).ids
  confined : ∀ i ∈ S, dest.Represents (s i).obj

theorem combine_forestOn {s : ι → Tree κ} {g : Geometry} {dest : Object} {S : Finset ι}
    (hs : ForestOn g dest S s) {u v : ι} (hu : u ∈ S) (hv : v ∈ S)
    (legal : Object.Legal g (s u).obj (s v).obj) :
    ForestOn g dest S (fun i => combine (s u) (s v) (s i)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold combine
    split
    · exact hs.valid i hi
    next ne =>
      split
      · exact .join (hs.valid u hu) (hs.valid v hv) ((hs.separated u hu v hv).resolve_left ne) legal
      · exact hs.valid i hi
  · intro i hi j hj
    by_cases same : s u = s v
    · simpa [combine, same] using hs.separated i hi j hj
    simp only [combine, same, ite_false]
    by_cases ki : s i = s u ∨ s i = s v <;> by_cases kj : s j = s u ∨ s j = s v
    · simp [ki, kj]
    · simp only [ki, ite_true, kj, ite_false]
      right
      exact Finset.disjoint_union_left.mpr
        ⟨(hs.separated u hu j hj).resolve_left (fun e => kj (.inl e.symm)),
          (hs.separated v hv j hj).resolve_left (fun e => kj (.inr e.symm))⟩
    · simp only [ki, ite_false, kj, ite_true]
      right
      exact Finset.disjoint_union_right.mpr
        ⟨(hs.separated i hi u hu).resolve_left (fun e => ki (.inl e)),
          (hs.separated i hi v hv).resolve_left (fun e => ki (.inr e))⟩
    · simpa only [ki, ite_false, kj] using hs.separated i hi j hj
  · intro i hi
    unfold combine
    split
    · exact hs.confined i hi
    · split
      · apply (hs.confined u hu).hull (hs.confined v hv)
        exact legal.waiting.elim (hs.confined u hu).waiting (hs.confined v hv).waiting
      · exact hs.confined i hi

theorem replay_correct_on [DecidableEq ι] (p : Plan ι) {g : Geometry} {old : ι → Object}
    {dest : Object} (legal : p.Legal g old) (S : Finset ι) (hS : p.atoms ⊆ S)
    (s : ι → Tree κ) (hs : ForestOn g dest S s)
    (initial : ∀ i ∈ p.atoms, (s i).obj.Represents (old i)) :
    ForestOn g dest S (p.replay s) ∧ (∀ i, (p.replay s i).obj.Represents (s i).obj) ∧
      (p.replay s p.first).obj.Represents (p.eval old) := by
  induction p generalizing s with
  | atom i => exact ⟨hs, fun j => .refl _, initial i (by simp [atoms])⟩
  | join l r ihl ihr =>
    obtain ⟨hl, hr, edge⟩ := legal
    have hSl : l.atoms ⊆ S := fun x hx => hS (by simp [atoms, hx])
    have hSr : r.atoms ⊆ S := fun x hx => hS (by simp [atoms, hx])
    have L := ihl hl hSl s hs (fun i hi => initial i (by simp [atoms, hi]))
    have R := ihr hr hSr _ L.1
      (fun i hi => (L.2.1 i).trans (initial i (by simp [atoms, hi])))
    let m := r.replay (l.replay s)
    have lc : (m l.first).obj.Represents (l.eval old) := (R.2.1 _).trans L.2.2
    have rc : (m r.first).obj.Represents (r.eval old) := R.2.2
    have edge' := edge.enlarge lc rc
    refine ⟨combine_forestOn R.1 (hSl l.first_mem) (hSr r.first_mem) edge', fun i =>
      (combine_grows (m l.first) (m r.first) (m i)).trans ((R.2.1 i).trans (L.2.1 i)), ?_⟩
    change (combine (m l.first) (m r.first) (m l.first)).obj.Represents
      ((l.eval old).join (r.eval old))
    by_cases same : m l.first = m r.first
    · have rc' : (m l.first).obj.Represents (r.eval old) := same ▸ rc
      have w := edge.waiting.elim lc.waiting rc'.waiting
      simpa [combine, same] using lc.hull rc' w
    · simp only [combine, same, ite_false, true_or, ite_true, Tree.obj]
      exact ((Object.join_left ..).trans lc).hull ((Object.join_right ..).trans rc) rfl

/-- The replayed root has the destination's interval, mass and type. -/
theorem exact_root_on [DecidableEq ι] (p : Plan ι) {g : Geometry} {old : ι → Object}
    (legal : p.Legal g old) (S : Finset ι) (hS : p.atoms ⊆ S)
    (s : ι → Tree κ) (hs : ForestOn g (p.eval old) S s)
    (initial : ∀ i ∈ p.atoms, (s i).obj.Represents (old i)) :
    (p.replay s p.first).Valid g ∧ Tree.Same (p.replay s p.first).obj (p.eval old) := by
  have h := p.replay_correct_on legal S hS s hs initial
  have f := h.1.confined p.first (hS p.first_mem)
  have c := h.2.2
  refine ⟨h.1.valid _ (hS p.first_mem), le_antisymm c.lo f.lo, le_antisymm f.hi c.hi,
    le_antisymm f.mass c.mass, ?_⟩
  cases w : (p.eval old).wait with
  | true => exact c.waiting w
  | false => rw [← f.frozen w, w]

end Plan

/-! ### Trees built from given pieces by joins -/

namespace Tree
variable {κ : Type*}

inductive Built (B : Set (Tree κ)) : Tree κ → Prop
  | base {t} : t ∈ B → Built B t
  | join {a b} : Built B a → Built B b → Built B (.join a b)

theorem combine_built [DecidableEq κ] {B : Set (Tree κ)} {a b t : Tree κ}
    (ha : Built B a) (hb : Built B b) (ht : Built B t) : Built B (Plan.combine a b t) := by
  unfold Plan.combine
  split_ifs
  · exact ht
  · exact .join ha hb
  · exact ht

theorem replay_built {ι : Type*} [DecidableEq ι] [DecidableEq κ] (p : Plan ι) (S : Set ι)
    (hS : ∀ i ∈ p.atoms, i ∈ S) (s : ι → Tree κ) (B : Set (Tree κ))
    (hs : ∀ i ∈ S, Built B (s i)) : ∀ i ∈ S, Built B (p.replay s i) := by
  induction p generalizing s with
  | atom i => exact hs
  | join l r ihl ihr =>
    have hl := ihl (fun i hi => hS i (by simp [Plan.atoms, hi])) s hs
    have hr := ihr (fun i hi => hS i (by simp [Plan.atoms, hi])) _ hl
    intro i hi
    exact combine_built (hr _ (hS _ (by simp [Plan.atoms, l.first_mem])))
      (hr _ (hS _ (by simp [Plan.atoms, r.first_mem]))) (hr i hi)

end Tree

/-! ## The machine -/

/-- Leaf identities: a fresh leaf is named by its owner key, a processed terminal by its
owner key and its core interval. The owner of a leaf is the first component. -/
abbrev ID := Key × Option (ℤ × ℤ)

/-- Constants of sections A and B. `a 0` is the prefix. -/
structure Params extends Geometry where
  a : ℕ → ℕ
  mono : StrictMono a
  a0 : 1 ≤ a 0
  A : ℝ
  H : ℝ
  d : ℝ
  qm : ℝ
  qp : ℝ
  hd : 1 ≤ d
  hHd : d ≤ H
  hqm : 1 < qm
  lo_ratio : ∀ n, qm * a n ≤ a (n + 1)
  hi_ratio : ∀ n, (a (n + 1) : ℝ) ≤ qp * a n
  hHq : d + G + 2 < H * (qm - 1)
  hAq : 2 * H + 3 * d + 2 * G + 20 < A / qp ^ p
  hAgA : A * qp ^ p ≤ Ag
  hKq : G * qp ≤ K
  hκq : qp ≤ κ
  hκH : d + 2 * H + 2 ≤ κ

/-- A key of stage `n`: its scale, a nonempty box of at most `d a` sites. -/
structure KeyOK (M : Params) (n : ℕ) (e : Key) : Prop where
  scale : scale e = M.a n
  ordered : lo e ≤ hi e
  small : ((hi e - lo e + 1 : ℤ) : ℝ) ≤ M.d * M.a n

/-- The object lies within distance `r` of the box of `e`. -/
def InHalo (o : Object) (e : Key) (r : ℝ) : Prop :=
  (lo e : ℝ) - r ≤ o.lo ∧ (o.hi : ℝ) ≤ hi e + r

/-- A seed of stage `n`: owner retained, a wait with the next requirement, meeting its
owner's box (its anchor), of length at most `d a`. Omitted seeds are given to a retained
box containing their anchor before they reach the machine (paper C, "Form the
replacements"); their base is then still within `d a` of that box. -/
structure SeedOK (M : Params) (n : ℕ) (retained : Finset Key) (s : Key × Object) : Prop where
  owner : s.1 ∈ retained
  wait : s.2.wait = true
  req : s.2.req = M.a (n + 1)
  meets : s.2.lo ≤ hi s.1 ∧ lo s.1 ≤ s.2.hi
  small : (s.2.len : ℝ) ≤ M.d * M.a n

/-- Disjoint intervals. -/
def Apart (x y : Object) : Prop := x.hi < y.lo ∨ y.hi < x.lo

/-- The interval of `x` lies inside that of `y`. -/
def Inside (x y : Object) : Prop := y.lo ≤ x.lo ∧ x.hi ≤ y.hi

instance (x y : Object) : Decidable (Apart x y) := by unfold Apart; infer_instance
instance (x y : Object) : Decidable (Inside x y) := by unfold Inside; infer_instance

/-- A closed-stage state: operational roots and the live core registry. -/
structure St where
  roots : Finset Object
  cores : Finset Object

/-- An input of a stage: an old operational root or a seed. -/
abbrev Unit' := Object ⊕ (Key × Object)

def uobj : Unit' → Object
  | .inl r => r
  | .inr s => s.2

def units (st : St) (seeds : Finset (Key × Object)) : Finset Unit' :=
  st.roots.image Sum.inl ∪ seeds.image Sum.inr

/-- At a regular stage a wait is eligible when its mass is at most the scale. -/
def Eligible (M : Params) (n : ℕ) (D : Object) : Prop :=
  n ≠ 0 ∧ D.wait = true ∧ D.mass ≤ M.a n

instance (M : Params) (n : ℕ) (D : Object) : Decidable (Eligible M n D) := by
  unfold Eligible; infer_instance

def eligPlans (M : Params) (n : ℕ) (plans : Finset (Plan Unit')) : Finset (Plan Unit') :=
  plans.filter (fun P => Eligible M n (P.eval uobj))

def bornCores (M : Params) (n : ℕ) (plans : Finset (Plan Unit')) (out : Plan Unit' → Object) :
    Finset Object :=
  (eligPlans M n plans).image out

/-- Results of the stable closure that are not processed and not swallowed by padding. -/
def survivors (M : Params) (n : ℕ) (plans : Finset (Plan Unit')) (out : Plan Unit' → Object) :
    Finset Object :=
  ((plans.filter (fun P => ¬ Eligible M n (P.eval uobj))).image (fun P => P.eval uobj)).filter
    (fun x => ∀ c ∈ bornCores M n plans out, ¬ Inside x c)

def nextSt (M : Params) (n : ℕ) (st : St) (plans : Finset (Plan Unit'))
    (out : Plan Unit' → Object) : St :=
  ⟨survivors M n plans out ∪ bornCores M n plans out,
    st.cores.filter (fun c => ∀ c' ∈ bornCores M n plans out, ¬ Inside c c') ∪
      bornCores M n plans out⟩

/-- One stage `n` (scale `a n`): packet, seeds, coalescence records, stability, births.
Binary records use the failed-attempt constant `A_g ≥ A`; stability is the `A` test. -/
structure StageData (M : Params) (occ : Key → Prop) (n : ℕ) (st : St) where
  retained : Finset Key
  seeds : Finset (Key × Object)
  plans : Finset (Plan Unit')
  out : Plan Unit' → Object
  minimal : CertificatePly.Minimal retained lo hi
  key_ok : ∀ e ∈ retained, KeyOK M n e ∧ occ e
  seed_ok : ∀ s ∈ seeds, SeedOK M n retained s
  seeded : ∀ e ∈ retained, ∃ s ∈ seeds, s.1 = e
  inside : ∀ P ∈ plans, P.atoms ⊆ units st seeds
  cover : ∀ u ∈ units st seeds, ∃ P ∈ plans, u ∈ P.atoms
  unique : ∀ P ∈ plans, ∀ P' ∈ plans, ∀ u, u ∈ P.atoms → u ∈ P'.atoms → P = P'
  legal : ∀ P ∈ plans, P.Legal M.toGeometry uobj
  stable : ∀ P ∈ plans, ∀ P' ∈ plans, P ≠ P' →
    ((P.eval uobj).wait = true ∧ (P'.eval uobj).wait = true) →
    M.A * (min ((P.eval uobj).mass : ℝ) (P'.eval uobj).mass) ^ M.p <
      ((P.eval uobj).gap (P'.eval uobj) : ℝ)
  born_proc : ∀ P ∈ eligPlans M n plans, (out P).wait = false
  born_tag : ∀ P ∈ eligPlans M n plans, (out P).req = M.a n
  born_lo : ∀ P ∈ eligPlans M n plans, (out P).lo ≤ (P.eval uobj).lo
  born_hi : ∀ P ∈ eligPlans M n plans, (P.eval uobj).hi ≤ (out P).hi
  born_len : ∀ P ∈ eligPlans M n plans, ((out P).len : ℝ) ≤ M.G * M.a n
  born_apart : ∀ P ∈ eligPlans M n plans, ∀ P' ∈ eligPlans M n plans, P ≠ P' →
    Apart (out P) (out P')
  born_wait : ∀ P ∈ eligPlans M n plans, ∀ P' ∈ plans, P' ≠ P →
    (P'.eval uobj).wait = true → Apart (out P) (P'.eval uobj)
  born_swallow : ∀ P ∈ eligPlans M n plans, ∀ P' ∈ plans, P' ≠ P →
    (P'.eval uobj).wait = false → Apart (out P) (P'.eval uobj) ∨ Inside (P'.eval uobj) (out P)
  born_cores : ∀ P ∈ eligPlans M n plans, ∀ c ∈ st.cores, Apart (out P) c ∨ Inside c (out P)
  born_sep : ∀ P ∈ eligPlans M n plans, ∀ c ∈ (nextSt M n st plans out).cores, c ≠ out P →
    M.A * (min (c.req : ℝ) (out P).req) ^ M.p < (c.gap (out P) : ℝ)

def Stage (M : Params) (occ : Key → Prop) (n : ℕ) (st st' : St) : Prop :=
  ∃ D : StageData M occ n st, nextSt M n st D.plans D.out = st'

/-- `Reachable M occ n st`: `st` is the closed state after stages `0, …, n-1`. -/
inductive Reachable (M : Params) (occ : Key → Prop) : ℕ → St → Prop
  | zero : Reachable M occ 0 ⟨∅, ∅⟩
  | step {n st st'} : Reachable M occ n st → Stage M occ n st st' → Reachable M occ (n + 1) st'

end ImbrieModel.CD
