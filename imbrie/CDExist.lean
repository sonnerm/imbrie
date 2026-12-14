import imbrie.CDExistBase
import imbrie.CDReplacement

/-! # Existence of certificate forests for every run (paper section C)

`Inv` is the forest invariant at a closed stage. `step_inv` proves that one stage of the
machine preserves it, with the forest built by the replay of `CDReplay`: old frontier inputs
and seeds are replaced (keep / fresh hull / cut to a terminal), and every destination's
records (old waiting binary nodes, then the physical records of the stage) are replayed.
`exists_forest` is the induction over stages. -/

noncomputable section
namespace ImbrieModel.CD
open Finset

/-- Leaf rules: a waiting tip is a fresh leaf in its owner's `H`-halo with requirement at
most the current scale; a processed tip is a terminal named by its core interval. -/
def TipOK (M : Params) (n : ℕ) (t : Tip ID) : Prop :=
  (t.obj.wait = true →
    t.id.2 = none ∧ InHalo t.obj t.id.1 (M.H * scale t.id.1) ∧ t.obj.req ≤ M.a n) ∧
  (t.obj.wait = false → t.id.2 = some (t.obj.lo, t.obj.hi))

/-- The forest invariant after `n` stages. -/
structure Inv (M : Params) (occ : Key → Prop) (n : ℕ) (st : St) (cert : Object → Tree ID) :
    Prop where
  empty0 : n = 0 → st.roots = ∅
  valid : ∀ r ∈ st.roots, (cert r).Valid M.toGeometry
  same : ∀ r ∈ st.roots, Tree.Same (cert r).obj r
  disj : ∀ r ∈ st.roots, ∀ r' ∈ st.roots, r ≠ r' → Disjoint (cert r).ids (cert r').ids
  owners : ∀ r ∈ st.roots, ∀ i ∈ (cert r).ids, ∃ j < n, KeyOK M j i.1 ∧ occ i.1
  tips : ∀ r ∈ st.roots, Tree.AllTips (TipOK M n) (cert r)
  floor_wait : ∀ r ∈ st.roots, r.wait = true → ∀ k, n = k + 1 → M.a k < r.mass
  floor_proc : ∀ r ∈ st.roots, r.wait = false → ∀ k, n = k + 1 → (r.mass : ℝ) ≤ M.G * M.a k
  apart : ∀ r ∈ st.roots, ∀ r' ∈ st.roots, ∀ f ∈ (cert r).frontier, ∀ f' ∈ (cert r').frontier,
    f.obj.wait = false → f'.obj.wait = false → f ≠ f' → Apart f.obj f'.obj

/-! ## The ghost construction -/

def seedTree (s : Key × Object) : Tree ID := .tip ⟨(s.1, none), s.2, scale s.1⟩

def unitPlan (cert : Object → Tree ID) : Unit' → Plan (Tree ID)
  | .inl r => (cert r).frontierPlan
  | .inr s => .atom (seedTree s)

def oldAtoms (st : St) (cert : Object → Tree ID) : Finset (Tree ID) :=
  st.roots.biUnion (fun r => (cert r).frontier)

def inputs (st : St) (cert : Object → Tree ID) (seeds : Finset (Key × Object)) :
    Finset (Tree ID) :=
  oldAtoms st cert ∪ seeds.image seedTree

/-- A seed tip is recognised by a key of the current packet. -/
def seedKey (retained : Finset Key) : Tree ID → Option Key
  | .tip t => if t.id.2 = none ∧ t.id.1 ∈ retained then some t.id.1 else none
  | _ => none

/-- Seeds go to their own key; old inputs are kept, cut, or sent to a fresh hull. -/
def action (retained : Finset Key) (t : Tree ID) : Action :=
  match seedKey retained t with
  | some e => .fresh e
  | none => cutAction Prod.fst retained t

def pieces (st : St) (cert : Object → Tree ID) (retained : Finset Key)
    (seeds : Finset (Key × Object)) (e : Key) : Finset Object :=
  ((inputs st cert seeds).filter (fun t => action retained t = .fresh e)).image Tree.obj

def freshTip (M : Params) (n : ℕ) (pc : Key → Finset Object) (e : Key) : Tree ID :=
  .tip ⟨(e, none), hullOf (pc e) (M.a (n + 1)), scale e⟩

def repl (M : Params) (n : ℕ) (retained : Finset Key) (pc : Key → Finset Object)
    (t : Tree ID) : Tree ID :=
  match action retained t with
  | .keep => t
  | .fresh e => freshTip M n pc e
  | .core e => .tip ⟨(e, some (t.obj.lo, t.obj.hi)), t.obj, t.obj.mass⟩

/-- The records of a destination: the old waiting forest of each old root, then the
physical records of the stage. -/
def ghost (cert : Object → Tree ID) (P : Plan Unit') : Plan (Tree ID) := P.bind (unitPlan cert)

section Step
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}

def StageData.R (D : StageData M occ n st) (cert : Object → Tree ID) : Tree ID → Tree ID :=
  repl M n D.retained (pieces st cert D.retained D.seeds)

def StageData.rootTree (D : StageData M occ n st) (cert : Object → Tree ID) (P : Plan Unit') :
    Tree ID :=
  (ghost cert P).replay (D.R cert) (ghost cert P).first

open Classical in
def StageData.newCert (D : StageData M occ n st) (cert : Object → Tree ID) : Object → Tree ID :=
  fun x =>
    if h : ∃ P ∈ eligPlans M n D.plans, D.out P = x then .birth x (D.rootTree cert h.choose)
    else if h' : ∃ P ∈ D.plans, ¬ Eligible M n (P.eval uobj) ∧ P.eval uobj = x then
      D.rootTree cert h'.choose
    else D.rootTree cert (.atom (.inl x))

variable (I : Inv M occ n st cert) (D : StageData M occ n st)
include I D

/-! ### Inputs -/

omit I in
theorem unit_cases {u : Unit'} (hu : u ∈ units st D.seeds) {t : Tree ID}
    (ht : t ∈ (unitPlan cert u).atoms) :
    (∃ r ∈ st.roots, u = .inl r ∧ t ∈ (cert r).frontier) ∨
      (∃ s ∈ D.seeds, u = .inr s ∧ t = seedTree s) := by
  simp only [units, mem_union, mem_image] at hu
  rcases hu with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩
  · exact .inl ⟨r, hr, rfl, ht⟩
  · right
    refine ⟨s, hs, rfl, ?_⟩
    simpa [unitPlan, Plan.atoms] using ht

omit I D in
theorem seedTree_inj {s s' : Key × Object} (h : seedTree s = seedTree s') : s = s' := by
  simp only [seedTree, Tree.tip.injEq, Tip.mk.injEq] at h
  exact Prod.ext (Prod.mk.inj h.1).1 h.2.1

omit I in
theorem seedKey_seedTree {s : Key × Object} (hs : s ∈ D.seeds) :
    seedKey D.retained (seedTree s) = some s.1 := by
  simp [seedKey, seedTree, (D.seed_ok s hs).owner]

theorem unit_same {u : Unit'} (hu : u ∈ units st D.seeds) :
    Tree.Same ((unitPlan cert u).eval Tree.obj) (uobj u) := by
  simp only [units, mem_union, mem_image] at hu
  rcases hu with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩
  · simpa [unitPlan, uobj] using I.same r hr
  · exact Tree.same_refl _

theorem ghost_atoms {P : Plan Unit'} (hP : P ∈ D.plans) :
    (ghost cert P).atoms ⊆ inputs st cert D.seeds := by
  refine (fun (_ : Inv M occ n st cert) => ?_) I
  intro t ht
  unfold ghost at ht
  rw [Plan.atoms_bind, mem_biUnion] at ht
  obtain ⟨u, hu, htu⟩ := ht
  rcases unit_cases D (D.inside P hP hu) htu with ⟨r, hr, rfl, h⟩ | ⟨s, hs, rfl, rfl⟩
  · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨r, hr, h⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨s, hs, rfl⟩))

theorem ghost_atom_unit {P : Plan Unit'} {t : Tree ID} (ht : t ∈ (ghost cert P).atoms) :
    ∃ u ∈ P.atoms, t ∈ (unitPlan cert u).atoms := by
  refine (fun (_ : Inv M occ n st cert) (_ : StageData M occ n st) => ?_) I D
  unfold ghost at ht
  rw [Plan.atoms_bind, mem_biUnion] at ht
  exact ht

theorem old_owner {r : Object} (hr : r ∈ st.roots) {t : Tree ID} (ht : t ∈ (cert r).frontier)
    {i : ID} (hi : i ∈ t.ids) : ∃ j < n, KeyOK M j i.1 ∧ occ i.1 := by
  refine (fun (_ : StageData M occ n st) => ?_) D
  exact I.owners r hr i (Tree.frontier_ids _ t ht hi)

theorem seedKey_old {r : Object} (hr : r ∈ st.roots) {t : Tree ID} (ht : t ∈ (cert r).frontier) :
    seedKey D.retained t = none := by
  unfold seedKey
  split
  · rename_i tp
    split_ifs with h
    · exfalso
      obtain ⟨j, hj, hk, _⟩ := old_owner I D hr ht (i := tp.id) (by simp [Tree.ids])
      have hk2 := (D.key_ok _ h.2).1
      have : M.a j = M.a n := hk.scale.symm.trans hk2.scale
      exact absurd (M.mono.injective this) (Nat.ne_of_lt hj)
    · rfl
  · rfl

theorem action_seed {s : Key × Object} (hs : s ∈ D.seeds) :
    action D.retained (seedTree s) = .fresh s.1 := by
  refine (fun (_ : Inv M occ n st cert) => ?_) I
  simp [action, seedKey_seedTree D hs]

/-- Every input lies in the records of some destination. -/
theorem input_in_plan {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    ∃ P ∈ D.plans, t ∈ (ghost cert P).atoms := by
  refine (fun (_ : Inv M occ n st cert) => ?_) I
  rcases mem_union.mp ht with h | h
  · simp only [oldAtoms, mem_biUnion] at h
    obtain ⟨r, hr, hf⟩ := h
    have hu : (Sum.inl r : Unit') ∈ units st D.seeds :=
      mem_union.mpr (.inl (mem_image.mpr ⟨r, hr, rfl⟩))
    obtain ⟨P, hP, hrP⟩ := D.cover _ hu
    refine ⟨P, hP, ?_⟩
    unfold ghost
    rw [Plan.atoms_bind, mem_biUnion]
    exact ⟨_, hrP, hf⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    have hu : (Sum.inr s : Unit') ∈ units st D.seeds :=
      mem_union.mpr (.inr (mem_image.mpr ⟨s, hs, rfl⟩))
    obtain ⟨P, hP, hrP⟩ := D.cover _ hu
    refine ⟨P, hP, ?_⟩
    unfold ghost
    rw [Plan.atoms_bind, mem_biUnion]
    exact ⟨_, hrP, by simp only [unitPlan, Plan.atoms, mem_singleton]⟩

/-- An input belongs to the records of one destination only. -/
theorem input_unique {P P' : Plan Unit'} (hP : P ∈ D.plans) (hP' : P' ∈ D.plans) {t : Tree ID}
    (ht : t ∈ (ghost cert P).atoms) (ht' : t ∈ (ghost cert P').atoms) : P = P' := by
  obtain ⟨u, hu, htu⟩ := ghost_atom_unit I D ht
  obtain ⟨u', hu', htu'⟩ := ghost_atom_unit I D ht'
  by_cases huu : u = u'
  · subst huu
    exact D.unique P hP P' hP' u hu hu'
  exfalso
  rcases unit_cases D (D.inside P hP hu) htu with ⟨r, hr, rfl, h⟩ | ⟨s, hs, rfl, rfl⟩ <;>
    rcases unit_cases D (D.inside P' hP' hu') htu' with ⟨r', hr', rfl, h'⟩ | ⟨s', hs', rfl, h'⟩
  · have hne : r ≠ r' := fun e => huu (by rw [e])
    obtain ⟨i, hi⟩ := Tree.ids_nonempty t
    exact Finset.disjoint_left.mp (I.disj r hr r' hr' hne)
      (Tree.frontier_ids _ t h hi) (Tree.frontier_ids _ t h' hi)
  · subst h'
    have := seedKey_old I D hr h
    rw [seedKey_seedTree D hs'] at this
    simp at this
  · have := seedKey_old I D hr' h'
    rw [seedKey_seedTree D hs] at this
    simp at this
  · have := seedTree_inj h'
    subst this
    exact huu rfl

/-- Every piece of a fresh hull is a wait in the new owner's `H`-halo. -/
theorem fresh_piece {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {e : Key}
    (he : action D.retained t = .fresh e) :
    e ∈ D.retained ∧ t.obj.wait = true ∧ InHalo t.obj e (M.H * M.a n) ∧
      t.obj.req ≤ M.a (n + 1) := by
  rcases mem_union.mp ht with h | h
  · simp only [oldAtoms, mem_biUnion] at h
    obtain ⟨r, hr, hf⟩ := h
    have hact : action D.retained t = cutAction Prod.fst D.retained t := by
      simp [action, seedKey_old I D hr hf]
    rw [hact] at he
    have hw : t.obj.wait = true := by
      unfold cutAction at he
      split at he
      · split at he
        · assumption
        · simp at he
      · simp at he
    obtain ⟨hret, i, hi, hmeet⟩ := cutAction_source (Or.inl he)
    obtain ⟨tp, rfl⟩ := Tree.Valid.frontier_wait_tip (I.valid r hr) t hf hw
    have hi' : i = tp.id := by simpa [Tree.ids] using hi
    subst hi'
    have tok : TipOK M n tp := Tree.frontier_allTips (I.tips r hr) _ hf
    obtain ⟨j, hj, hk, _⟩ := old_owner I D hr hf (i := tp.id) (by simp [Tree.ids])
    obtain ⟨_, ho, hreq⟩ := tok.1 hw
    refine ⟨hret, hw, ?_, ?_⟩
    · have ho' : InHalo tp.obj tp.id.1 (M.H * M.a j) := by rw [← hk.scale]; exact ho
      exact M.halo_transport hj ho' hk hmeet
    · exact hreq.trans (by exact_mod_cast M.mono.monotone (Nat.le_succ n))
  · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    have ha := action_seed I D hs
    rw [ha] at he
    have he' : s.1 = e := Action.fresh.inj he
    subst he'
    have so := D.seed_ok s hs
    refine ⟨so.owner, so.wait, M.seed_halo so, ?_⟩
    simp [seedTree, Tree.obj, so.req]

/-- A destination containing a piece of a fresh hull waits, with mass at least `a n / q_+`. -/
theorem fresh_dest {P : Plan Unit'} (hP : P ∈ D.plans) {t : Tree ID}
    (ht : t ∈ (ghost cert P).atoms) {e : Key} (he : action D.retained t = .fresh e) :
    (P.eval uobj).wait = true ∧ 1 ≤ ((P.eval uobj).mass : ℝ) ∧
      (M.a n : ℝ) ≤ M.qp * (P.eval uobj).mass := by
  have hti := ghost_atoms I D hP ht
  have fp := fresh_piece I D hti he
  obtain ⟨u, hu, htu⟩ := ghost_atom_unit I D ht
  have key : ∀ x : Object, (P.eval uobj).Represents x → x.wait = true →
      (M.a n : ℝ) ≤ M.qp * x.mass →
      (P.eval uobj).wait = true ∧ 1 ≤ ((P.eval uobj).mass : ℝ) ∧
        (M.a n : ℝ) ≤ M.qp * (P.eval uobj).mass := by
    intro x hx hw ha
    have hm : (x.mass : ℝ) ≤ (P.eval uobj).mass := by exact_mod_cast hx.mass
    have hq := M.one_le_qp
    have h1 : (1 : ℝ) ≤ x.mass := by exact_mod_cast x.mass_pos
    refine ⟨hx.waiting hw, h1.trans hm, ?_⟩
    exact ha.trans (mul_le_mul_of_nonneg_left hm (by linarith))
  rcases unit_cases D (D.inside P hP hu) htu with ⟨r, hr, rfl, h⟩ | ⟨s, hs, rfl, rfl⟩
  · have hrep := Plan.eval_represents P uobj _ hu
    have hw : r.wait = true := by
      have h1 := Tree.frontier_obj _ _ h
      have h2 := h1.waiting fp.2.1
      rw [(I.same r hr).wait] at h2
      exact h2
    refine key r hrep hw ?_
    obtain _ | k := n
    · simp [I.empty0 rfl] at hr
    · have f1 := I.floor_wait r hr hw k rfl
      have f2 := M.hi_ratio k
      have f1' : (M.a k : ℝ) ≤ r.mass := by exact_mod_cast f1.le
      have hq := M.one_le_qp
      exact f2.trans (mul_le_mul_of_nonneg_left f1' (by linarith))
  · have so := D.seed_ok s hs
    have hrep := Plan.eval_represents P uobj _ hu
    refine key s.2 hrep so.wait ?_
    have h1 : (M.a (n + 1) : ℝ) ≤ s.2.mass := by
      have : s.2.req ≤ s.2.mass := le_max_right _ _
      rw [so.req] at this
      exact_mod_cast this
    have h2 : (M.a n : ℝ) ≤ M.a (n + 1) := by exact_mod_cast M.mono.monotone (Nat.le_succ n)
    have hq := M.one_le_qp
    have hx0 : (0 : ℝ) ≤ s.2.mass := Nat.cast_nonneg _
    calc (M.a n : ℝ) ≤ s.2.mass := h2.trans h1
      _ = 1 * s.2.mass := (one_mul _).symm
      _ ≤ M.qp * s.2.mass := mul_le_mul_of_nonneg_right hq hx0

theorem ghost_legal {P : Plan Unit'} (hP : P ∈ D.plans) :
    (ghost cert P).Legal M.toGeometry Tree.obj := by
  unfold ghost
  refine Plan.legal_bind _ _ _ ?_ ?_
  · intro u hu
    have hu' := D.inside P hP hu
    simp only [units, mem_union, mem_image] at hu'
    rcases hu' with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Tree.Valid.frontier_legal (I.valid r hr)
    · simp [unitPlan, Plan.Legal]
  · exact Plan.legal_of_same P (o₂ := uobj)
      (fun u hu => unit_same I D (D.inside P hP hu)) (D.legal P hP)

theorem ghost_same {P : Plan Unit'} (hP : P ∈ D.plans) :
    Tree.Same ((ghost cert P).eval Tree.obj) (P.eval uobj) := by
  unfold ghost
  rw [Plan.eval_bind]
  exact Plan.same_eval P (o₂ := uobj) (fun u hu => unit_same I D (D.inside P hP hu))

/-- **All inputs of a fresh leaf have the same physical destination** (paper C). -/
theorem same_dest {P P' : Plan Unit'} (hP : P ∈ D.plans) (hP' : P' ∈ D.plans) {t t' : Tree ID}
    (ht : t ∈ (ghost cert P).atoms) (ht' : t' ∈ (ghost cert P').atoms) {e : Key}
    (he : action D.retained t = .fresh e) (he' : action D.retained t' = .fresh e) : P = P' := by
  by_contra hne
  have ti := ghost_atoms I D hP ht
  have ti' := ghost_atoms I D hP' ht'
  have fp := fresh_piece I D ti he
  have fp' := fresh_piece I D ti' he'
  obtain ⟨w, m1, am⟩ := fresh_dest I D hP ht he
  obtain ⟨w', m1', am'⟩ := fresh_dest I D hP' ht' he'
  have r1 := Plan.eval_represents (ghost cert P) Tree.obj t ht
  have r2 := Plan.eval_represents (ghost cert P') Tree.obj t' ht'
  have s1 := ghost_same I D hP
  have s2 := ghost_same I D hP'
  have gle : ((P.eval uobj).gap (P'.eval uobj) : ℝ) ≤ (t.obj.gap t'.obj : ℝ) := by
    have := PR.gapI_anti (l₁ := t.obj.lo) (h₁ := t.obj.hi) (l₂ := t'.obj.lo) (h₂ := t'.obj.hi)
      (l₁' := (P.eval uobj).lo) (h₁' := (P.eval uobj).hi)
      (l₂' := (P'.eval uobj).lo) (h₂' := (P'.eval uobj).hi)
      (s1.lo ▸ r1.lo) (s1.hi ▸ r1.hi) (s2.lo ▸ r2.lo) (s2.hi ▸ r2.hi) t.obj.ordered t'.obj.ordered
    exact_mod_cast this
  have hg := Params.gap_of_halo fp.2.2.1 fp'.2.2.1
  have ke := (D.key_ok _ fp.1).1
  have sm := ke.small
  have hm : (1 : ℝ) ≤ min ((P.eval uobj).mass : ℝ) (P'.eval uobj).mass := le_min m1 m1'
  have ha : (M.a n : ℝ) ≤ M.qp * min ((P.eval uobj).mass : ℝ) (P'.eval uobj).mass := by
    rcases min_choice ((P.eval uobj).mass : ℝ) (P'.eval uobj).mass with h | h <;> rw [h] <;> assumption
  have hr := M.reach n hm ha
  have hs := D.stable P hP P' hP' hne ⟨w, w'⟩
  have hsm : ((hi e - lo e + 1 : ℤ) : ℝ) ≤ M.d * M.a n := by exact_mod_cast sm
  linarith

end Step

end ImbrieModel.CD
