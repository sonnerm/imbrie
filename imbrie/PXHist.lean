import imbrie.PXHistDefs
import imbrie.PXStrong

/-! # PX · preservation of the history clauses `Hist` (see `PXHistDefs`)

`init_hist`; `weak_hist` (needs only (J2) of the state, for the promotion interval);
`strong_hist` (needs (J0), (J2), (J6), (J7), (J8) of the intermediate state and `IsStrong`;
**not** `Clears`, so it serves `NRun`). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL ImbrieModel

/-! ## Helpers for the strong step -/

section Strong
variable {L : ℕ} {I : Inter L} (s : StrongData I)

theorem cell_sub_of_refines (hr : I.st.part.Refines s.part) {c : Fin I.st.part.n}
    {c' : Fin s.part.n} (h : (I.st.part.cell c ∩ s.part.cell c').Nonempty) :
    I.st.part.cell c ⊆ s.part.cell c' := by
  obtain ⟨c'', hc''⟩ := hr c
  obtain ⟨x, hx⟩ := h
  rw [Finset.mem_inter] at hx
  have : c'' = c' := by
    by_contra hne
    exact Finset.disjoint_left.1 (s.part.cell_disjoint hne) (hc'' hx.1) hx.2
  subst this
  exact hc''

def StrongData.sOwner (j : I.st.aIdx) : {j // s.asgA j = none} ⊕ s.tIdx :=
  match h : s.asgA j with
  | some τ => Sum.inr τ
  | none => Sum.inl ⟨j, h⟩

theorem StrongData.sOwner_some {j : I.st.aIdx} {τ : s.tIdx} (h : s.asgA j = some τ) :
    s.sOwner j = Sum.inr τ := by
  unfold sOwner; split <;> simp_all

theorem StrongData.sOwner_none {j : I.st.aIdx} (h : s.asgA j = none) :
    s.sOwner j = Sum.inl ⟨j, h⟩ := by
  unfold sOwner; split <;> simp_all

theorem StrongData.sOwner_eq_inr {j : I.st.aIdx} {τ : s.tIdx} :
    s.sOwner j = Sum.inr τ ↔ s.asgA j = some τ := by
  cases h : s.asgA j with
  | none => rw [s.sOwner_none h]; simp
  | some τ' => rw [s.sOwner_some h]; simp

theorem StrongData.sOwner_eq_inl {j j0 : I.st.aIdx} {h0 : s.asgA j0 = none} :
    s.sOwner j = Sum.inl ⟨j0, h0⟩ ↔ j = j0 := by
  cases h : s.asgA j with
  | none => rw [s.sOwner_none h]; simp
  | some τ' =>
    rw [s.sOwner_some h]
    constructor
    · intro e; cases e
    · intro e; subst e; rw [h0] at h; cases h

theorem StrongData.sOwner_table {j : I.st.aIdx} (hT : (I.st.atom j).IsTable) :
    (s.out.atom (s.sOwner j)).IsTable := by
  cases h : s.asgA j with
  | none =>
    rw [s.sOwner_none h]
    obtain ⟨K, ρ, hk⟩ := hT
    exact ⟨K, ρ, hk⟩
  | some τ => rw [s.sOwner_some h]; exact ⟨_, _, rfl⟩

theorem StrongData.loc_transfer (hs : IsStrong s) (h8 : J8 P I.st) {j : I.st.aIdx}
    (hT : (I.st.atom j).IsTable) {x : Fin L} (hx : x ∈ I.st.part.phys (I.st.atom j).book) :
    x ∈ s.part.phys (s.out.atom (s.sOwner j)).book := by
  cases h : s.asgA j with
  | none =>
    rw [s.sOwner_none h]
    exact I.st.part.phys_subset_rebook s.part _ hx
  | some τ =>
    rw [s.sOwner_some h]
    show x ∈ s.part.phys {s.tCell τ}
    rw [Partition.phys_singleton]
    obtain ⟨K, ρ, hk⟩ := hT
    obtain ⟨c0, hc0, -⟩ := h8.table j K ρ hk
    obtain ⟨y, hy⟩ := hs.locA j τ h
    rw [hc0, Partition.phys_singleton] at hx hy
    exact cell_sub_of_refines s hs.coarsen ⟨y, hy⟩ hx

theorem sum_sub {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (g : α → ℝ) :
    ∑ x : {x // p x}, g x.1 = ∑ x, if p x then g x else 0 := by
  rw [← Finset.sum_filter]; exact (Finset.sum_subtype _ (by simp) g).symm

theorem sum_split {α β : Type*} [Fintype α] (f : α → Option β) (g : α → ℝ) :
    ∑ x : {x // f x = none}, g x.1 + ∑ x : {x // (f x).isSome}, g x.1 = ∑ x, g x := by
  rw [sum_sub (fun x => f x = none) g, sum_sub (fun x => (f x).isSome) g, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> simp

theorem sum_sub_some {α β : Type*} [Fintype α] (f : α → Option β) (τ : β) (g : α → ℝ) :
    ∑ x : {x // (f x).isSome}, (if f x.1 = some τ then g x.1 else 0) =
      ∑ x, if f x = some τ then g x else 0 := by
  refine (sum_sub (fun x => (f x).isSome) (fun x => if f x = some τ then g x else 0)).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp

theorem get_eq_iff {β : Type*} (o : Option β) (h : o.isSome) (τ : β) :
    o.get h = τ ↔ o = some τ := by
  cases o with
  | none => exact absurd h (by simp)
  | some a => simp

theorem regroup {ι A : Type*} [Fintype ι] [Fintype A] (own : ι → A) (c : A → Prop) [DecidablePred c] (b : ι → ℝ) :
    ∑ r, (if c (own r) then b r else 0) =
      ∑ j, if c j then ∑ r ∈ univ.filter (fun r => own r = j), b r else 0 := by
  rw [← Finset.sum_fiberwise univ own (fun r => if c (own r) then b r else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c j
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := (Finset.mem_filter.1 hr).2
    simp [this, hc]
  · simp only [hc, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have := (Finset.mem_filter.1 hr).2
    simp [this, hc]

/-- The raw ledger of the output of a strong step. -/
def StrongData.sRaw [Fintype I.st.pend.idx] (R : RawLedger I.st) : RawLedger s.out where
  ι := R.ι ⊕ ({j : I.st.aIdx // (s.asgA j).isSome} ⊕ {q : I.st.pend.idx // (s.asgQ q).isSome})
  fin := inferInstance
  kind := Sum.elim R.kind (Sum.elim (fun j => (I.st.atom j.1).kind.toRaw)
    (fun q => RawKind.res (I.st.pend.entry q.1).grade (I.st.pend.entry q.1).anchor
      (I.st.pend.entry q.1).weight))
  owner := Sum.elim (fun r => s.sOwner (R.owner r))
    (Sum.elim (fun j => Sum.inr ((s.asgA j.1).get j.2)) (fun q => Sum.inr ((s.asgQ q.1).get q.2)))

theorem StrongData.sRaw_sum [Fintype I.st.pend.idx] (R : RawLedger I.st)
    (f : (s.sRaw R).ι → ℝ) :
    ∑ r, f r = ∑ r, f (Sum.inl r) + ∑ j : {j : I.st.aIdx // (s.asgA j).isSome}, f (Sum.inr (Sum.inl j))
      + ∑ q : {q : I.st.pend.idx // (s.asgQ q).isSome}, f (Sum.inr (Sum.inr q)) := by
  rw [add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type _))

theorem AtomKind.toRaw_bare {k : AtomKind L} {src} (h : k.toRaw = .bare src) :
    k = .bare src := by
  cases k <;> simp_all [AtomKind.toRaw]

theorem AtomKind.toRaw_pos {k : AtomKind L} {p x α I0} (h : k.toRaw = .pos p x α I0) :
    k = .pos p x α I0 := by
  cases k <;> simp_all [AtomKind.toRaw]

theorem AtomKind.toRaw_resW (k : AtomKind L) (y : Fin L) (p : ℕ) : k.toRaw.resW y p = 0 := by
  cases k <;> rfl

theorem fiber_zero {X : State L} (P : Params) (ω : Disorder) (o : ℤ) (R : RawLedger X)
    (hR : R.Good P ω o) {j : X.aIdx} (hnt : ¬ (X.atom j).IsTable) (f : R.ι → ℝ) :
    ∑ r ∈ univ.filter (fun r => R.owner r = j), f r = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  exfalso
  have h3 := hR.ownerTable r
  rw [(Finset.mem_filter.1 hr).2] at h3
  exact hnt h3

theorem StrongData.sRaw_budget_tab [Fintype I.st.pend.idx] (P : Params) (ω : Disorder) (o : ℤ)
    (h0 : J0 ω o I.st) (h6 : J6 P I.st)
    (R : RawLedger I.st) (hR : R.Good P ω o) (τ : s.tIdx) :
    s.rho τ ≤ ∑ r' ∈ univ.filter (fun r' => (s.sRaw R).owner r' = Sum.inr τ),
      ((s.sRaw R).kind r').bound P ω o := by
  rw [Finset.sum_filter, s.sRaw_sum]
  have e1 : s.rho τ = ∑ j, (if s.asgA j = some τ then (I.st.atom j).raw else 0) +
      ∑ q, (if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0) := by
    unfold StrongData.rho
    rw [Finset.sum_filter, tsum_fintype]
  have h1 : ∀ j, (if s.asgA j = some τ then (I.st.atom j).raw else 0) ≤
      (if s.asgA j = some τ then ((I.st.atom j).kind.toRaw).bound P ω o else 0) +
      (if s.asgA j = some τ then
        ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o else 0) := by
    intro j
    by_cases hc : s.asgA j = some τ
    · simp only [hc, ↓reduceIte]
      cases hk : (I.st.atom j).kind with
      | bare src =>
        have hfib := fiber_zero P ω o R hR (j := j) (by
          rintro ⟨K, ρ, hk'⟩; rw [hk] at hk'; cases hk') (fun r => (R.kind r).bound P ω o)
        have hraw : (I.st.atom j).raw = ‖(I.st.atom j).op‖ := by unfold Atom.raw; rw [hk]
        rw [hfib, add_zero, hraw, (h0.bare j src hk).1]
        rfl
      | pos p x α I0 =>
        have hfib := fiber_zero P ω o R hR (j := j) (by
          rintro ⟨K, ρ, hk'⟩; rw [hk] at hk'; cases hk') (fun r => (R.kind r).bound P ω o)
        have hraw : (I.st.atom j).raw = ‖(I.st.atom j).op‖ := by unfold Atom.raw; rw [hk]
        rw [hfib, add_zero, hraw]
        exact h6.pos j p x α I0 hk
      | table K ρ =>
        have hraw : (I.st.atom j).raw = ρ := by unfold Atom.raw; rw [hk]
        rw [hraw]
        have := hR.budget j K ρ hk
        have e0 : (AtomKind.table K ρ).toRaw.bound P ω o = 0 := rfl
        rw [e0, zero_add]
        exact this
    · simp [hc]
  have h2 : ∀ q, (if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0) ≤
      (if s.asgQ q = some τ then P.M (I.st.pend.entry q).weight (I.st.pend.entry q).grade
        else 0) := by
    intro q
    by_cases hc : s.asgQ q = some τ
    · simp only [hc, ↓reduceIte]; exact h6.pend q
    · simp [hc]
  have h3 := add_le_add (Finset.sum_le_sum fun j (_ : j ∈ univ) => h1 j)
    (Finset.sum_le_sum fun q (_ : q ∈ univ) => h2 q)
  rw [Finset.sum_add_distrib] at h3
  refine (e1.le.trans h3).trans (le_of_eq ?_)
  have eA : ∑ j, (if s.asgA j = some τ then
        ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o else 0) =
      ∑ r, (if (s.sRaw R).owner (Sum.inl r) = Sum.inr τ then
        ((s.sRaw R).kind (Sum.inl r)).bound P ω o else 0) := by
    refine (regroup R.owner (fun j => s.asgA j = some τ)
      (fun r => (R.kind r).bound P ω o)).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    exact if_congr s.sOwner_eq_inr.symm rfl rfl
  have eB : ∑ j, (if s.asgA j = some τ then ((I.st.atom j).kind.toRaw).bound P ω o else 0) =
      ∑ j : {j : I.st.aIdx // (s.asgA j).isSome},
        (if (s.sRaw R).owner (Sum.inr (Sum.inl j)) = Sum.inr τ then
          ((s.sRaw R).kind (Sum.inr (Sum.inl j))).bound P ω o else 0) := by
    refine (sum_sub_some s.asgA τ (fun j => ((I.st.atom j).kind.toRaw).bound P ω o)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr ((get_eq_iff (s.asgA j.1) j.2 τ).symm.trans Sum.inr_injective.eq_iff.symm)
      rfl rfl
  have eC : ∑ q, (if s.asgQ q = some τ then
        P.M (I.st.pend.entry q).weight (I.st.pend.entry q).grade else 0) =
      ∑ q : {q : I.st.pend.idx // (s.asgQ q).isSome},
        (if (s.sRaw R).owner (Sum.inr (Sum.inr q)) = Sum.inr τ then
          ((s.sRaw R).kind (Sum.inr (Sum.inr q))).bound P ω o else 0) := by
    refine (sum_sub_some s.asgQ τ
      (fun q => P.M (I.st.pend.entry q).weight (I.st.pend.entry q).grade)).symm.trans ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    exact if_congr ((get_eq_iff (s.asgQ q.1) q.2 τ).symm.trans Sum.inr_injective.eq_iff.symm)
      rfl rfl
  linarith [eA, eB, eC]

theorem StrongData.sRaw_good [Fintype I.st.pend.idx] (P : Params) (ω : Disorder) (o : ℤ)
    (hs : IsStrong s) (h0 : J0 ω o I.st) (h2 : J2 I.st)
    (h6 : J6 P I.st) (h7 : J7 P I.st) (h8 : J8 P I.st)
    (hpos : ∀ j p x α I0, (I.st.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0)
    (R : RawLedger I.st) (hR : R.Good P ω o) : (s.sRaw R).Good P ω o := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩)
    · exact s.sOwner_table (hR.ownerTable r)
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · -- budget
    rintro (⟨j0, hj0⟩ | τ) K ρ hk
    · have hk' : (I.st.atom j0).kind = .table K ρ := hk
      refine (hR.budget j0 K ρ hk').trans (le_of_eq ?_)
      rw [Finset.sum_filter, Finset.sum_filter, s.sRaw_sum]
      have eA : ∑ r, (if R.owner r = j0 then (R.kind r).bound P ω o else 0) =
          ∑ r, (if (s.sRaw R).owner (Sum.inl r) = Sum.inl ⟨j0, hj0⟩ then
            ((s.sRaw R).kind (Sum.inl r)).bound P ω o else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact if_congr s.sOwner_eq_inl.symm rfl rfl
      have eB : ∑ j : {j : I.st.aIdx // (s.asgA j).isSome},
          (if (s.sRaw R).owner (Sum.inr (Sum.inl j)) = Sum.inl ⟨j0, hj0⟩ then
            ((s.sRaw R).kind (Sum.inr (Sum.inl j))).bound P ω o else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => nomatch h
      have eC : ∑ q : {q : I.st.pend.idx // (s.asgQ q).isSome},
          (if (s.sRaw R).owner (Sum.inr (Sum.inr q)) = Sum.inl ⟨j0, hj0⟩ then
            ((s.sRaw R).kind (Sum.inr (Sum.inr q))).bound P ω o else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => nomatch h
      linarith [eA, eB, eC]
    · have hk' : AtomKind.table (s.tCore τ) (s.rho τ) = AtomKind.table K ρ := hk
      cases hk'
      exact s.sRaw_budget_tab P ω o h0 h6 R hR τ
  · -- bareLoc
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) src h
    · obtain ⟨x, hx⟩ := hR.bareLoc r src h
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, s.loc_transfer hs h8 (hR.ownerTable r) hx.2⟩⟩
    · have hk : (I.st.atom j).kind = .bare src := AtomKind.toRaw_bare h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hj
      have hbook := (h0.bare j src hk).2
      obtain ⟨y, hy⟩ := hs.locA j τ hτ
      rw [Finset.mem_inter] at hy
      have hy1 := hy.1
      rw [hbook, Partition.mem_phys] at hy1
      obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hy1
      rw [Finset.mem_inter] at hx
      have hsub := cell_sub_of_refines s hs.coarsen
        ⟨y, Finset.mem_inter.2 ⟨I.st.part.mem_cellOf y, hy.2⟩⟩
      refine ⟨x, Finset.mem_inter.2 ⟨hx.2, ?_⟩⟩
      show x ∈ s.part.phys {s.tCell ((s.asgA j).get hj)}
      rw [Partition.phys_singleton, (get_eq_iff _ hj τ).2 hτ]
      exact hsub hx.1
    · change RawKind.res _ _ _ = RawKind.bare src at h
      cases h
  · -- bareInjR
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) (r' | ⟨j', hj'⟩ | ⟨q', hq'⟩) src h h'
    · exact congrArg Sum.inl (hR.bareInjR r r' src h h')
    · exact absurd h (hR.bareDisj j' r src (AtomKind.toRaw_bare h'))
    · change RawKind.res _ _ _ = RawKind.bare src at h'
      cases h'
    · exact absurd h' (hR.bareDisj j r' src (AtomKind.toRaw_bare h))
    · have := hR.bareInjA j j' src (AtomKind.toRaw_bare h) (AtomKind.toRaw_bare h')
      subst this
      rfl
    · change RawKind.res _ _ _ = RawKind.bare src at h'
      cases h'
    · change RawKind.res _ _ _ = RawKind.bare src at h
      cases h
    · change RawKind.res _ _ _ = RawKind.bare src at h
      cases h
    · change RawKind.res _ _ _ = RawKind.bare src at h
      cases h
  · -- bareInjA
    rintro (⟨j, hj⟩ | τ) (⟨j', hj'⟩ | τ') src h h'
    · have := hR.bareInjA j j' src h h'
      subst this
      rfl
    · change AtomKind.table _ _ = AtomKind.bare src at h'
      cases h'
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · -- bareDisj
    rintro (⟨j, hj⟩ | τ) r' src h
    · rcases r' with r | ⟨j', hj'⟩ | ⟨q, hq⟩
      · exact hR.bareDisj j r src h
      · intro h'
        have e := hR.bareInjA j j' src h (AtomKind.toRaw_bare h')
        subst e
        rw [hj] at hj'
        exact absurd hj' (by simp)
      · intro h'
        change RawKind.res _ _ _ = RawKind.bare src at h'
        cases h'
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · -- posData
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) p x α I0 h
    · obtain ⟨a, b, c, d, e, f⟩ := hR.posData r p x α I0 h
      refine ⟨a, b, c, d, e, ?_⟩
      obtain ⟨z, hz⟩ := f
      rw [Finset.mem_inter] at hz
      exact ⟨z, Finset.mem_inter.2 ⟨hz.1, s.loc_transfer hs h8 (hR.ownerTable r) hz.2⟩⟩
    · have hk : (I.st.atom j).kind = .pos p x α I0 := AtomKind.toRaw_pos h
      obtain ⟨hp, hα⟩ := h0.pos j p x α I0 hk
      obtain ⟨-, -, -, hxI, hcell⟩ := h2.pos j p x α I0 hk
      refine ⟨hp, hα.le, hxI, hpos j p x α I0 hk, h7 j p x α I0 hk, ?_⟩
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hj
      obtain ⟨y, hy⟩ := hs.locA j τ hτ
      rw [Finset.mem_inter] at hy
      have hy1 := hy.1
      rw [Partition.mem_phys] at hy1
      obtain ⟨z, hz⟩ := hcell _ hy1
      rw [Finset.mem_inter] at hz
      have hsub := cell_sub_of_refines s hs.coarsen
        ⟨y, Finset.mem_inter.2 ⟨I.st.part.mem_cellOf y, hy.2⟩⟩
      refine ⟨z, Finset.mem_inter.2 ⟨hz.2, ?_⟩⟩
      show z ∈ s.part.phys {s.tCell ((s.asgA j).get hj)}
      rw [Partition.phys_singleton, (get_eq_iff _ hj τ).2 hτ]
      exact hsub hz.1
    · change RawKind.res _ _ _ = RawKind.pos p x α I0 at h
      cases h
  · -- resData
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) p x α h
    · obtain ⟨a, b, c⟩ := hR.resData r p x α h
      exact ⟨a, b, s.loc_transfer hs h8 (hR.ownerTable r) c⟩
    · exfalso
      have h' : (I.st.atom j).kind.toRaw = RawKind.res p x α := h
      cases hk : (I.st.atom j).kind <;> rw [hk] at h' <;> cases h'
    · have h' : RawKind.res (I.st.pend.entry q).grade (I.st.pend.entry q).anchor
          (I.st.pend.entry q).weight = RawKind.res p x α := h
      cases h'
      obtain ⟨-, hg, hw, hbb⟩ := h0.pend q
      have hanc := (h2.pend q).2.1
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
      refine ⟨hg, hw.le, ?_⟩
      show _ ∈ s.part.phys {s.tCell ((s.asgQ q).get hq)}
      rw [Partition.phys_singleton, (get_eq_iff _ hq τ).2 hτ]
      exact hs.locQ q τ hτ (I.st.part.phys_mono hbb hanc)
  · -- posReg
    intro y p
    have h1 := hR.posReg y p
    have e1 := sum_split s.asgA (fun j => (I.st.atom j).kind.posW y p)
    have eN : ∑ j : s.out.aIdx, (s.out.atom j).kind.posW y p =
        ∑ j : {j // s.asgA j = none}, (I.st.atom j.1).kind.posW y p + ∑ τ : s.tIdx, (0 : ℝ) :=
      Fintype.sum_sum_type _
    have eR : ∑ r', ((s.sRaw R).kind r').posW y p = ∑ r, (R.kind r).posW y p +
        ∑ j : {j : I.st.aIdx // (s.asgA j).isSome}, (I.st.atom j.1).kind.posW y p +
        ∑ q : {q : I.st.pend.idx // (s.asgQ q).isSome}, (0 : ℝ) := s.sRaw_sum R _
    refine le_of_le_of_eq ?_ (rfl : I.st.Npos y p = s.out.Npos y p)
    simp only [Finset.sum_const_zero] at eN eR
    linarith
  · -- resReg
    intro y p
    have h1 := hR.resReg y p
    have t1 : ∑' q : I.st.pend.idx, (I.st.pend.entry q).resW y p =
        ∑ q : I.st.pend.idx, (I.st.pend.entry q).resW y p := tsum_fintype _
    have t2 : ∑' q : s.out.pend.idx, (s.out.pend.entry q).resW y p =
        ∑ q : {q // s.asgQ q = none}, (I.st.pend.entry q.1).resW y p :=
      tsum_fintype (L := SummationFilter.unconditional {q // s.asgQ q = none})
        (fun q : {q // s.asgQ q = none} => (I.st.pend.entry q.1).resW y p)
    have e1 := sum_split s.asgQ (fun q => (I.st.pend.entry q).resW y p)
    have eR : ∑ r', ((s.sRaw R).kind r').resW y p = ∑ r, (R.kind r).resW y p +
        ∑ j : {j : I.st.aIdx // (s.asgA j).isSome}, ((I.st.atom j.1).kind.toRaw).resW y p +
        ∑ q : {q : I.st.pend.idx // (s.asgQ q).isSome}, (I.st.pend.entry q.1).resW y p :=
      s.sRaw_sum R _
    have e0 : ∑ j : {j : I.st.aIdx // (s.asgA j).isSome}, ((I.st.atom j.1).kind.toRaw).resW y p
        = 0 := Finset.sum_eq_zero fun j _ => AtomKind.toRaw_resW _ y p
    refine le_of_le_of_eq ?_ (rfl : I.st.Nres y p = s.out.Nres y p)
    rw [t1] at h1
    rw [t2]
    linarith

end Strong

/-! ## Preservation -/

section Pres
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem init_hist (L : ℕ) (plus : Config L) : Hist P ω o (init P ω o L plus) := by
  refine ⟨inferInstanceAs (Finite Empty), ?_, ?_⟩
  · intro (j : Fin L ⊕ Fin (L + 1)) p x α I0 h
    change AtomKind.bare j = AtomKind.pos p x α I0 at h
    cases h
  · refine ⟨⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim⟩, ?_⟩
    refine ⟨fun r => r.elim, ?_, fun r => r.elim, fun r => r.elim, ?_, fun j r => r.elim,
      fun r => r.elim, fun r => r.elim, ?_, ?_⟩
    · intro (j : Fin L ⊕ Fin (L + 1)) K ρ h
      change AtomKind.bare j = AtomKind.table K ρ at h
      cases h
    · intro (j : Fin L ⊕ Fin (L + 1)) (j' : Fin L ⊕ Fin (L + 1)) src h h'
      change AtomKind.bare j = AtomKind.bare src at h
      change AtomKind.bare j' = AtomKind.bare src at h'
      cases h; cases h'; rfl
    · intro y p
      have h1 : ∀ j : Fin L ⊕ Fin (L + 1), ((init P ω o L plus).atom j).kind.posW y p = 0 :=
        fun j => rfl
      have e1 : ∑ j, ((init P ω o L plus).atom j).kind.posW y p = 0 :=
        Finset.sum_eq_zero fun j _ => h1 j
      rw [e1, Finset.sum_eq_zero (fun r _ => nomatch (r : Empty))]
      show (0:ℝ) + 0 ≤ 0
      simp
    · intro y p
      have : IsEmpty (init P ω o L plus).pend.idx := inferInstanceAs (IsEmpty Empty)
      rw [Finset.sum_eq_zero (fun r _ => nomatch (r : Empty)), tsum_empty]
      show (0:ℝ) + 0 ≤ 0
      simp

theorem weak_hist {X : State L} (h2 : J2 X) (hH : Hist P ω o X) :
    Hist P ω o (Weak.out P X).st := by
  obtain ⟨hfin, hpos, R, hR⟩ := hH
  refine ⟨?_, ?_, ?_⟩
  · have := hfin
    show Finite (X.pend.idx ⊕ {i // i ∈ Weak.seeds P X})
    infer_instance
  · rintro (j | i) p x α I0 h
    · exact hpos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      cases h
      exact X.part.phys_interval (h2.ord i.1).2.2
  · refine ⟨⟨R.ι, R.fin, R.kind, fun r => Sum.inl (R.owner r)⟩, ?_⟩
    refine ⟨hR.ownerTable, ?_, hR.bareLoc, hR.bareInjR, ?_, ?_, hR.posData, hR.resData, ?_, ?_⟩
    · rintro (j | i) K ρ h
      · have := hR.budget j K ρ h
        refine this.trans (le_of_eq ?_)
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Sum.inl_injective.eq_iff.symm
      · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
        cases h
    · rintro (j | i) (j' | i') src h h'
      · rw [hR.bareInjA j j' src h h']
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h'
        cases h'
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
    · rintro (j | i) r src h
      · exact hR.bareDisj j r src h
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
    · intro y p
      have h1 := hR.posReg y p
      change ∑ j : X.aIdx ⊕ {i // i ∈ Weak.short P X}, _ + _ ≤
        X.Npos y p + ∑ i ∈ (Weak.short P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight
      rw [Fintype.sum_sum_type]
      have e : ∑ i : {i // i ∈ Weak.short P X}, (Weak.promote X i.1).kind.posW y p =
          ∑ i ∈ (Weak.short P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort (Weak.short P X)]
        rfl
      change ∑ j : X.aIdx, (X.atom j).kind.posW y p +
        ∑ i : {i // i ∈ Weak.short P X}, (Weak.promote X i.1).kind.posW y p + _ ≤ _
      rw [e]
      linarith
    · intro y p
      have h1 := hR.resReg y p
      have := hfin
      have : Fintype X.pend.idx := Fintype.ofFinite _
      have e1 : ∑' q : X.pend.idx, (X.pend.entry q).resW y p =
          ∑ q : X.pend.idx, (X.pend.entry q).resW y p := tsum_fintype _
      have e2 : ∑' q : X.pend.idx ⊕ {i // i ∈ Weak.seeds P X}, ((Weak.pendW P X).entry q).resW y p =
          ∑ q : X.pend.idx ⊕ {i // i ∈ Weak.seeds P X}, ((Weak.pendW P X).entry q).resW y p :=
        tsum_fintype _
      rw [e1] at h1
      change ∑ r, (R.kind r).resW y p + ∑' q : (Weak.out P X).st.pend.idx,
        ((Weak.out P X).st.pend.entry q).resW y p ≤ X.Nres y p + ∑ i ∈ (Weak.seeds P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), Weak.Rweight P X i
      change _ + ∑' q : X.pend.idx ⊕ {i // i ∈ Weak.seeds P X}, ((Weak.pendW P X).entry q).resW y p ≤ _
      rw [e2, Fintype.sum_sum_type]
      have e : ∑ i : {i // i ∈ Weak.seeds P X}, ((Weak.pendW P X).entry (Sum.inr i)).resW y p =
          ∑ i ∈ (Weak.seeds P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), Weak.Rweight P X i := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort (Weak.seeds P X)]
        rfl
      rw [e]
      have e3 : ∑ q : X.pend.idx, ((Weak.pendW P X).entry (Sum.inl q)).resW y p =
          ∑ q : X.pend.idx, (X.pend.entry q).resW y p := rfl
      rw [e3]
      linarith

theorem strong_hist {I : Inter L} (s : StrongData I) (hs : IsStrong s) (h0 : J0 ω o I.st)
    (h2 : J2 I.st) (h6 : J6 P I.st) (h7 : J7 P I.st) (h8 : J8 P I.st) (hH : Hist P ω o I.st) :
    Hist P ω o s.out := by
  obtain ⟨hfin, hpos, R, hR⟩ := hH
  have : Fintype I.st.pend.idx := @Fintype.ofFinite _ hfin
  refine ⟨?_, ?_, ⟨s.sRaw R, s.sRaw_good P ω o hs h0 h2 h6 h7 h8 hpos R hR⟩⟩
  · show Finite {q : I.st.pend.idx // s.asgQ q = none}
    infer_instance
  · rintro (⟨j, hj⟩ | τ) p x α I0 h
    · exact hpos j p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h

end Pres

end PX
