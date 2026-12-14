import imbrie.PWStep
import imbrie.PWWeakPres
import imbrie.PXHist
import imbrie.PXTableNorm

/-! # PW · gated step, sub-batch C (frozen statements, `PW_workorder.md` batch S-c)

S-7, S-11, S-12: norms, history, graded finiteness.

Model every proof on the corresponding `strong_*` proof (PXInvStrong*). Statements frozen by the
designer; a worker may not change them. If one is false, report it with a counterexample. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX.PW

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section Raw
variable {L : ℕ} {Z : GState L} (g : GData Z)

/-- The assigned pending records (finitely many: grade `< b`, `pendGF`). -/
abbrev scA : Type := {q : Z.st.pend.idx // (g.asgQ q).isSome}

/-- The raw ledger of the output of a gated step: `PX.StrongData.sRaw` on the finite type of the
assigned pending records. -/
def scRaw [Fintype (scA g)] (R : RawLedger Z.st) : RawLedger g.outSt where
  ι := R.ι ⊕ ({j : Z.st.aIdx // (g.asgA j).isSome} ⊕ scA g)
  fin := inferInstance
  kind := Sum.elim R.kind (Sum.elim (fun j => (Z.st.atom j.1).kind.toRaw)
    (fun q => RawKind.res (Z.st.pend.entry q.1).grade (Z.st.pend.entry q.1).anchor
      (Z.st.pend.entry q.1).weight))
  owner := Sum.elim (fun r => g.sOwner (R.owner r))
    (Sum.elim (fun j => Sum.inr ((g.asgA j.1).get j.2)) (fun q => Sum.inr ((g.asgQ q.1).get q.2)))

theorem scRaw_sum [Fintype (scA g)] (R : RawLedger Z.st) (f : (scRaw g R).ι → ℝ) :
    ∑ r, f r = ∑ r, f (Sum.inl r) + ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome}, f (Sum.inr (Sum.inl j))
      + ∑ q : scA g, f (Sum.inr (Sum.inr q)) := by
  rw [add_assoc]
  exact (Fintype.sum_sum_type f).trans (congrArg _ (Fintype.sum_sum_type _))

theorem scResW_nonneg {n : ℕ} (g : PRecord L n) (hg : 0 ≤ g.weight)
    (y : Fin L) (p : ℕ) : 0 ≤ g.resW y p := by
  unfold PRecord.resW; split_ifs <;> simp [hg]

theorem scTsum [Fintype (scA g)] (f : Z.st.pend.idx → ℝ) (hf : ∀ q : Z.st.pend.idx, g.asgQ q = none → f q = 0) :
    ∑' q, f q = ∑ q : scA g, f q.1 := by
  rw [tsum_eq_sum (s := (Finset.univ : Finset (scA g)).map ⟨Subtype.val, Subtype.val_injective⟩)]
  · rw [Finset.sum_map]; rfl
  · intro q hq
    apply hf
    by_contra h
    exact hq (Finset.mem_map.2 ⟨⟨q, Option.isSome_iff_ne_none.2 h⟩, Finset.mem_univ _, rfl⟩)

variable (P : Params) (ω : Disorder) (o : ℤ)

theorem scRaw_budget_tab [Fintype (scA g)] (h0 : J0 ω o Z.st) (h6 : J6 P Z.st)
    (R : RawLedger Z.st) (hR : R.Good P ω o) (τ : g.tIdx) :
    g.rho τ ≤ ∑ r' ∈ univ.filter (fun r' => (scRaw g R).owner r' = Sum.inr τ),
      ((scRaw g R).kind r').bound P ω o := by
  rw [Finset.sum_filter, scRaw_sum g]
  have e1 : g.rho τ = ∑ j, (if g.asgA j = some τ then (Z.st.atom j).raw else 0) +
      ∑ q : scA g, (if g.asgQ q.1 = some τ then ‖(Z.st.pend.entry q.1).op‖ else 0) := by
    unfold StrongData.rho
    rw [Finset.sum_filter]
    congr 1
    exact scTsum g _ (fun q hq => by simp [hq])
  have h1 : ∀ j, (if g.asgA j = some τ then (Z.st.atom j).raw else 0) ≤
      (if g.asgA j = some τ then ((Z.st.atom j).kind.toRaw).bound P ω o else 0) +
      (if g.asgA j = some τ then
        ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o else 0) := by
    intro j
    by_cases hc : g.asgA j = some τ
    · simp only [hc, ↓reduceIte]
      cases hk : (Z.st.atom j).kind with
      | bare src =>
        have hfib := fiber_zero P ω o R hR (j := j) (by
          rintro ⟨K, ρ, hk'⟩; rw [hk] at hk'; cases hk') (fun r => (R.kind r).bound P ω o)
        have hraw : (Z.st.atom j).raw = ‖(Z.st.atom j).op‖ := by unfold Atom.raw; rw [hk]
        rw [hfib, add_zero, hraw, (h0.bare j src hk).1]
        rfl
      | pos p x α I0 =>
        have hfib := fiber_zero P ω o R hR (j := j) (by
          rintro ⟨K, ρ, hk'⟩; rw [hk] at hk'; cases hk') (fun r => (R.kind r).bound P ω o)
        have hraw : (Z.st.atom j).raw = ‖(Z.st.atom j).op‖ := by unfold Atom.raw; rw [hk]
        rw [hfib, add_zero, hraw]
        exact h6.pos j p x α I0 hk
      | table K ρ =>
        have hraw : (Z.st.atom j).raw = ρ := by unfold Atom.raw; rw [hk]
        rw [hraw]
        have := hR.budget j K ρ hk
        have e0 : (AtomKind.table K ρ).toRaw.bound P ω o = 0 := rfl
        rw [e0, zero_add]
        exact this
    · simp [hc]
  have h2 : ∀ q : scA g, (if g.asgQ q.1 = some τ then ‖(Z.st.pend.entry q.1).op‖ else 0) ≤
      (if g.asgQ q.1 = some τ then P.M (Z.st.pend.entry q.1).weight (Z.st.pend.entry q.1).grade
        else 0) := by
    intro q
    by_cases hc : g.asgQ q.1 = some τ
    · simp only [hc, ↓reduceIte]; exact h6.pend q.1
    · simp [hc]
  have h3 := add_le_add (Finset.sum_le_sum fun j (_ : j ∈ univ) => h1 j)
    (Finset.sum_le_sum fun q (_ : q ∈ univ) => h2 q)
  rw [Finset.sum_add_distrib] at h3
  refine (e1.le.trans h3).trans (le_of_eq ?_)
  have eA : ∑ j, (if g.asgA j = some τ then
        ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o else 0) =
      ∑ r, (if (scRaw g R).owner (Sum.inl r) = Sum.inr τ then
        ((scRaw g R).kind (Sum.inl r)).bound P ω o else 0) := by
    refine (@regroup _ _ _ _ R.owner (fun j => g.asgA j = some τ) (fun j => inferInstance)
      (fun r => (R.kind r).bound P ω o)).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    exact if_congr g.sOwner_eq_inr.symm rfl rfl
  have eB : ∑ j, (if g.asgA j = some τ then ((Z.st.atom j).kind.toRaw).bound P ω o else 0) =
      ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome},
        (if (scRaw g R).owner (Sum.inr (Sum.inl j)) = Sum.inr τ then
          ((scRaw g R).kind (Sum.inr (Sum.inl j))).bound P ω o else 0) := by
    refine (sum_sub_some g.asgA τ (fun j => ((Z.st.atom j).kind.toRaw).bound P ω o)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr ((get_eq_iff (g.asgA j.1) j.2 τ).symm.trans Sum.inr_injective.eq_iff.symm)
      rfl rfl
  have eC : ∑ q : scA g, (if g.asgQ q.1 = some τ then
        P.M (Z.st.pend.entry q.1).weight (Z.st.pend.entry q.1).grade else 0) =
      ∑ q : scA g,
        (if (scRaw g R).owner (Sum.inr (Sum.inr q)) = Sum.inr τ then
          ((scRaw g R).kind (Sum.inr (Sum.inr q))).bound P ω o else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    exact if_congr ((get_eq_iff (g.asgQ q.1) q.2 τ).symm.trans Sum.inr_injective.eq_iff.symm)
      rfl rfl
  linarith [eA, eB, eC]


theorem scRaw_good [Fintype (scA g)] (hs : IsStrong g.toStrongData)
    (hGF : ∀ p, Set.Finite {q : Z.st.pend.idx | (Z.st.pend.entry q).grade = p})
    (h0 : J0 ω o Z.st) (h2 : J2 Z.st)
    (h6 : J6 P Z.st) (h7 : J7 P Z.st) (h8 : J8 P Z.st)
    (hpos : ∀ j p x α I0, (Z.st.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0)
    (R : RawLedger Z.st) (hR : R.Good P ω o) : (scRaw g R).Good P ω o := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩)
    · exact g.sOwner_table (hR.ownerTable r)
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · -- budget
    rintro (⟨j0, hj0⟩ | τ) K ρ hk
    · have hk' : (Z.st.atom j0).kind = .table K ρ := hk
      refine (hR.budget j0 K ρ hk').trans (le_of_eq ?_)
      rw [Finset.sum_filter, Finset.sum_filter, scRaw_sum g]
      have eA : ∑ r, (if R.owner r = j0 then (R.kind r).bound P ω o else 0) =
          ∑ r, (if (scRaw g R).owner (Sum.inl r) = Sum.inl ⟨j0, hj0⟩ then
            ((scRaw g R).kind (Sum.inl r)).bound P ω o else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact if_congr g.sOwner_eq_inl.symm rfl rfl
      have eB : ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome},
          (if (scRaw g R).owner (Sum.inr (Sum.inl j)) = Sum.inl ⟨j0, hj0⟩ then
            ((scRaw g R).kind (Sum.inr (Sum.inl j))).bound P ω o else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => nomatch h
      have eC : ∑ q : {q : Z.st.pend.idx // (g.asgQ q).isSome},
          (if (scRaw g R).owner (Sum.inr (Sum.inr q)) = Sum.inl ⟨j0, hj0⟩ then
            ((scRaw g R).kind (Sum.inr (Sum.inr q))).bound P ω o else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => nomatch h
      linarith [eA, eB, eC]
    · have hk' : AtomKind.table (g.tCore τ) (g.rho τ) = AtomKind.table K ρ := hk
      cases hk'
      exact scRaw_budget_tab g P ω o h0 h6 R hR τ
  · -- bareLoc
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) src h
    · obtain ⟨x, hx⟩ := hR.bareLoc r src h
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, g.loc_transfer hs h8 (hR.ownerTable r) hx.2⟩⟩
    · have hk : (Z.st.atom j).kind = .bare src := AtomKind.toRaw_bare h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hj
      have hbook := (h0.bare j src hk).2
      obtain ⟨y, hy⟩ := hs.locA j τ hτ
      rw [Finset.mem_inter] at hy
      have hy1 : y ∈ Z.st.part.phys (Z.st.atom j).book := hy.1
      rw [hbook, Partition.mem_phys] at hy1
      obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hy1
      rw [Finset.mem_inter] at hx
      have hsub := cell_sub_of_refines g.toStrongData hs.coarsen
        ⟨y, Finset.mem_inter.2 ⟨Z.st.part.mem_cellOf y, hy.2⟩⟩
      refine ⟨x, Finset.mem_inter.2 ⟨hx.2, ?_⟩⟩
      show x ∈ g.part.phys {g.tCell ((g.asgA j).get hj)}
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
      exact ⟨z, Finset.mem_inter.2 ⟨hz.1, g.loc_transfer hs h8 (hR.ownerTable r) hz.2⟩⟩
    · have hk : (Z.st.atom j).kind = .pos p x α I0 := AtomKind.toRaw_pos h
      obtain ⟨hp, hα⟩ := h0.pos j p x α I0 hk
      obtain ⟨-, -, -, hxI, hcell⟩ := h2.pos j p x α I0 hk
      refine ⟨hp, hα.le, hxI, hpos j p x α I0 hk, h7 j p x α I0 hk, ?_⟩
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hj
      obtain ⟨y, hy⟩ := hs.locA j τ hτ
      rw [Finset.mem_inter] at hy
      have hy1 : y ∈ Z.st.part.phys (Z.st.atom j).book := hy.1
      rw [Partition.mem_phys] at hy1
      obtain ⟨z, hz⟩ := hcell _ hy1
      rw [Finset.mem_inter] at hz
      have hsub := cell_sub_of_refines g.toStrongData hs.coarsen
        ⟨y, Finset.mem_inter.2 ⟨Z.st.part.mem_cellOf y, hy.2⟩⟩
      refine ⟨z, Finset.mem_inter.2 ⟨hz.2, ?_⟩⟩
      show z ∈ g.part.phys {g.tCell ((g.asgA j).get hj)}
      rw [Partition.phys_singleton, (get_eq_iff _ hj τ).2 hτ]
      exact hsub hz.1
    · change RawKind.res _ _ _ = RawKind.pos p x α I0 at h
      cases h
  · -- resData
    rintro (r | ⟨j, hj⟩ | ⟨q, hq⟩) p x α h
    · obtain ⟨a, b, c⟩ := hR.resData r p x α h
      exact ⟨a, b, g.loc_transfer hs h8 (hR.ownerTable r) c⟩
    · exfalso
      have h' : (Z.st.atom j).kind.toRaw = RawKind.res p x α := h
      cases hk : (Z.st.atom j).kind <;> rw [hk] at h' <;> cases h'
    · have h' : RawKind.res (Z.st.pend.entry q).grade (Z.st.pend.entry q).anchor
          (Z.st.pend.entry q).weight = RawKind.res p x α := h
      cases h'
      obtain ⟨-, hg, hw, hbb⟩ := h0.pend q
      have hanc := (h2.pend q).2.1
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
      refine ⟨hg, hw.le, ?_⟩
      show _ ∈ g.part.phys {g.tCell ((g.asgQ q).get hq)}
      rw [Partition.phys_singleton, (get_eq_iff _ hq τ).2 hτ]
      exact hs.locQ q τ hτ (Z.st.part.phys_mono hbb hanc)
  · -- posReg
    intro y p
    have h1 := hR.posReg y p
    have e1 : ∑ x : {j // g.asgA j = none}, (Z.st.atom x.1).kind.posW y p +
        ∑ x : {j : Z.st.aIdx // (g.asgA j).isSome}, (Z.st.atom x.1).kind.posW y p =
        ∑ j, (Z.st.atom j).kind.posW y p :=
      sum_split g.asgA (fun j => (Z.st.atom j).kind.posW y p)
    have eN : ∑ j : g.outSt.aIdx, (g.outSt.atom j).kind.posW y p =
        ∑ j : {j // g.asgA j = none}, (Z.st.atom j.1).kind.posW y p + ∑ τ : g.tIdx, (0 : ℝ) :=
      Fintype.sum_sum_type _
    have eR : ∑ r', ((scRaw g R).kind r').posW y p = ∑ r, (R.kind r).posW y p +
        ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome}, (Z.st.atom j.1).kind.posW y p +
        ∑ q : scA g, (0 : ℝ) := scRaw_sum g R _
    refine le_of_le_of_eq ?_ (rfl : Z.st.Npos y p = g.outSt.Npos y p)
    simp only [Finset.sum_const_zero] at eN eR
    linarith
  · -- resReg
    intro y p
    have h1 := hR.resReg y p
    have hs := resW_summable_of_pendGF hGF y p
    have hnn : ∀ q, 0 ≤ (Z.st.pend.entry q).resW y p := fun q =>
      scResW_nonneg _ (h0.pend q).2.2.1.le y p
    have eR : ∑ r', ((scRaw g R).kind r').resW y p = ∑ r, (R.kind r).resW y p +
        ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome}, ((Z.st.atom j.1).kind.toRaw).resW y p +
        ∑ q : scA g, (Z.st.pend.entry q.1).resW y p :=
      scRaw_sum g R _
    have e0 : ∑ j : {j : Z.st.aIdx // (g.asgA j).isSome}, ((Z.st.atom j.1).kind.toRaw).resW y p
        = 0 := Finset.sum_eq_zero fun j _ => AtomKind.toRaw_resW _ y p
    have hinj : Function.Injective (Sum.elim (fun q : scA g => q.1)
        (fun q : {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} => q.1)) := by
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso
        have : a = b := h
        subst this
        rw [hb.1] at ha; simp at ha
      · exfalso
        have : a = b := h
        subst this
        rw [ha.1] at hb
        simp at hb
      · exact congrArg Sum.inr (Subtype.ext h)
    have hle : ∑' z : scA g ⊕ {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false},
        (Z.st.pend.entry (Sum.elim (fun q : scA g => q.1)
        (fun q : {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} => q.1) z)).resW y p ≤
        ∑' q, (Z.st.pend.entry q).resW y p := tsum_comp_le_tsum_of_inj hs hnn hinj
    have hA : Summable fun q : scA g => (Z.st.pend.entry q.1).resW y p :=
      hs.comp_injective Subtype.val_injective
    have hB : Summable fun q : {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} =>
        (Z.st.pend.entry q.1).resW y p := hs.comp_injective Subtype.val_injective
    have hsplit := Summable.tsum_sum (f := fun z : scA g ⊕
        {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} =>
        (Z.st.pend.entry (Sum.elim (fun q : scA g => q.1)
        (fun q : {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} => q.1) z)).resW y p)
        hA hB
    have eA : ∑' q : scA g, (Z.st.pend.entry q.1).resW y p =
        ∑ q : scA g, (Z.st.pend.entry q.1).resW y p := tsum_fintype _
    refine le_of_le_of_eq ?_ (rfl : Z.st.Nres y p = g.outSt.Nres y p)
    change ∑ r', ((scRaw g R).kind r').resW y p + ∑' q : {q : Z.st.pend.idx //
      g.asgQ q = none ∧ g.rel q = false}, (Z.st.pend.entry q.1).resW y p ≤ Z.st.Nres y p
    rw [eR, e0]
    have hsp : ∑' z : scA g ⊕ {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false},
        (Z.st.pend.entry (Sum.elim (fun q : scA g => q.1)
        (fun q : {q : Z.st.pend.idx // g.asgQ q = none ∧ g.rel q = false} => q.1) z)).resW y p =
        ∑' q : scA g, (Z.st.pend.entry q.1).resW y p + ∑' q : {q : Z.st.pend.idx //
        g.asgQ q = none ∧ g.rel q = false}, (Z.st.pend.entry q.1).resW y p := hsplit
    linarith

end Raw

section T1S
variable {Z : GState L} (g : GData Z) (hP : P.Valid) (hI : InterWF P ω o Z.inter)
  (hg : IsGated P g)
include hP hI hg

/-- S-7 (J6) after the step (tables by `table_norm_le`; released and staying records keep their
norms under conjugation by a unitary). -/
theorem gstrong_j6 : J6 P g.outSt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | ⟨q, hq⟩)
    · exact (norm_unitary_conj g.Tall _).trans (hI.j6.ord i)
    · show ‖(g.Tall : Op L) * (Z.st.pend.entry q).op * star (g.Tall : Op L)‖ ≤
        P.M (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade
      exact (norm_unitary_conj g.Tall _).trans (hI.j6.pend q)
  · rintro ⟨q, hq⟩
    exact (norm_unitary_conj g.Tall _).trans (hI.j6.pend q)
  · rintro (j | τ) p x α I0 h
    · exact hI.j6.pos j.1 p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h
  · rintro (j | τ) K ρ h
    · exact hI.j6.table j.1 K ρ h
    · change AtomKind.table _ _ = AtomKind.table K ρ at h
      cases h
      exact table_norm_le P ω o g.toStrongData hg.strong hI τ

/-- S-11 **(restated 2026-12-06)** history after the step, with per-grade finiteness: as
`strong_hist`, the released records dropped from the pending sum of `resReg` (≤). Note: PX's raw
ledger of the step (`StrongData.sRaw`) uses a `Fintype` on the pending index; here the assigned
records are finitely many because they have grade `< b` (`IsGated.asg`) and the pending stock is
finite per grade (`GHist.pendGF`). -/
theorem gstrong_hist (hH : GHist P ω o Z.st) : GHist P ω o g.outSt := by
  have hfinS : Set.Finite {q : Z.st.pend.idx | (g.asgQ q).isSome} := by
    refine ((Set.finite_Iio (P.b Z.st.k)).biUnion fun p _ => hH.pendGF p).subset ?_
    intro q hq
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
    exact Set.mem_biUnion (x := (Z.st.pend.entry q).grade)
      (Set.mem_Iio.2 (hg.asg q τ hτ).2) rfl
  have : Finite (scA g) := hfinS.to_subtype
  have : Fintype (scA g) := Fintype.ofFinite _
  have hGF := hH.pendGF
  obtain ⟨-, hpos, R, hR⟩ := hH
  refine ⟨fun p => ?_, ?_, ⟨scRaw g R, ?_⟩⟩
  · exact ((hGF p).preimage Subtype.val_injective.injOn).subset fun q hq => hq
  · rintro (⟨j, hj⟩ | τ) p x α I0 h
    · exact hpos j p x α I0 h
    · change AtomKind.table _ _ = AtomKind.pos p x α I0 at h
      cases h
  · exact scRaw_good g P ω o hg.strong hGF hI.j0 hI.j2 hI.j6 hI.j7 hI.j8 hpos R hR

/-- S-12 **(restated 2026-12-06)** graded finiteness after the step: released records of grade
`p` are finitely many by `GHist.pendGF` (the first-round form cited `Hist.pendFin`, false). -/
theorem gstrong_gradedFinite (hG : Z.st.GradedFinite) (hH : GHist P ω o Z.st) :
    g.outSt.GradedFinite := by
  intro p
  have h1 := hG p
  have h2 := hH.pendGF p
  refine Set.Finite.subset (Set.Finite.union (h1.image Sum.inl)
    ((h2.preimage Subtype.val_injective.injOn).image Sum.inr)) ?_
  rintro (i | ⟨q, hq⟩) h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨⟨q, hq⟩, h, rfl⟩

end T1S

end PX.PW
