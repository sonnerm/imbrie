import imbrie.I1RLDefs
import imbrie.I1RLStepAux
import imbrie.I1RLStep

/-! # I1RLStepIso · one strong step preserves "the same names inside `K`" (stage RL-4, step)

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-4. Statement and sources: header of `I1RLStep`.

**`stepIso hy e R R'`**: under `I1RLStep.Hyp` (same schedule; (P2) and `Σ_q ⊆ B_q` for the pending records of
both inputs; the same commits near `K`, in order, with `C ⊆ B ⊆ S`; the same cells inside `K` after the step)
and `e : LocIso K Z Z'`, the two outputs `stripW (opData P D Z bs x R).out` and
`stripW (opData P' D' Z' bs' x' R').out` satisfy `LocIso K`. The names: unassigned atoms (carried by `e.ea`),
**new tables** (by the commits, `I1RLStep.tabE`), carried ordinary records (`e.eo`), **released** pending records
(`e.ep`), pending records that stay (`e.ep`), origins (`e.eg`, liveness after retirement).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RLStepIso

open PX PX.PW PX.RS PX.FH I1RLDefs I1RLStepAux I1RLStep

variable {L : ℕ}

/-- The output of a strong step. -/
abbrev Out (P : Params) (D : RS.Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)
    (R : PP.Reg) : GState L :=
  stripW (opData P D Z bs x R).out

/-- The support after the step of an unassigned atom. -/
abbrev newA (x : CC) (Z : GState L) (j : Z.st.aIdx) : Finset (Fin L) :=
  pm (oPart (L := L) x) (Z.st.part.phys (Z.st.atom j).book) ∪ kindSupp (Z.st.atom j).kind

/-- The support after the step of a carried ordinary record. -/
abbrev newO (x : CC) (Z : GState L) (i : Z.st.ord.idx) : Finset (Fin L) :=
  insert (Z.st.ord.entry i).anchor (pm (oPart (L := L) x) (Z.st.part.phys (Z.st.ord.entry i).book))

/-- The support after the step of a released pending record. -/
abbrev newR (x : CC) (Z : GState L) (q : Z.st.pend.idx) : Finset (Fin L) :=
  insert (Z.st.pend.entry q).anchor (pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry q).base))

/-- The support after the step of a pending record that stays. -/
abbrev newP (x : CC) (Z : GState L) (q : Z.st.pend.idx) : Finset (Fin L) :=
  insert (Z.st.pend.entry q).anchor (pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry q).book) ∪
    pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry q).base) ∪ (Z.ori q).I)

theorem aSupp_sub_newA (x : CC) (Z : GState L) (j : Z.st.aIdx) : aSupp Z j ⊆ newA x Z j :=
  Finset.union_subset_union (sub_pm _ _) subset_rfl

theorem oSupp_sub_newO (x : CC) (Z : GState L) (i : Z.st.ord.idx) : oSupp Z i ⊆ newO x Z i :=
  Finset.insert_subset_insert _ (sub_pm _ _)

theorem pSupp_sub_newP (x : CC) (Z : GState L) (q : Z.st.pend.idx) : pSupp Z q ⊆ newP x Z q :=
  Finset.insert_subset_insert _
    (Finset.union_subset_union (Finset.union_subset_union (sub_pm _ _) (sub_pm _ _)) subset_rfl)

theorem pSub_of_newR {x : CC} {Z : GState L} {K : Finset (Fin L)} (hP2 : PW.P2 Z)
    (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base) (q : Z.st.pend.idx)
    (h : newR x Z q ⊆ K) : pSupp Z q ⊆ K ∧ (Z.ori q).I.Nonempty := by
  have hb : Z.st.part.phys (Z.st.pend.entry q).base ⊆ K :=
    (sub_pm _ _).trans ((Finset.subset_insert _ _).trans h)
  refine ⟨?_, (hP2.ival q).2⟩
  unfold pSupp
  rw [Finset.insert_subset_iff]
  exact ⟨h (Finset.mem_insert_self _ _), Finset.union_subset
    (Finset.union_subset ((Z.st.part.phys_mono (hbb q)).trans hb) hb) ((hP2.sub q).trans hb)⟩

section Iso
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

theorem newA_iff (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') (j : ASub K Z) :
    newA x Z j.1 ⊆ K ↔ newA x' Z' (e.ea j).1 ⊆ K := by
  unfold newA
  rw [e.ea_book, ← kindSupp_eraseρ (Z'.st.atom (e.ea j).1).kind, e.ea_kind, kindSupp_eraseρ,
    Finset.union_subset_iff, Finset.union_subset_iff, physMeet_sub_iff hy.cells]

theorem newO_iff (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') (i : OSub K Z) :
    newO x Z i.1 ⊆ K ↔ newO x' Z' (e.eo i).1 ⊆ K := by
  unfold newO
  rw [e.eo_anchor, e.eo_book, Finset.insert_subset_iff, Finset.insert_subset_iff,
    physMeet_sub_iff hy.cells]

theorem newR_iff (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') (q : PSub K Z) :
    newR x Z q.1 ⊆ K ↔ newR x' Z' (e.ep q).1 ⊆ K := by
  unfold newR
  rw [e.ep_anchor, e.ep_base, Finset.insert_subset_iff, Finset.insert_subset_iff,
    physMeet_sub_iff hy.cells]

theorem newP_iff (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') (q : PSub K Z) :
    (newP x Z q.1 ⊆ K ∧ (Z.ori q.1).I.Nonempty) ↔
      (newP x' Z' (e.ep q).1 ⊆ K ∧ (Z'.ori (e.ep q).1).I.Nonempty) := by
  unfold newP
  rw [e.ep_anchor, e.ep_book, e.ep_base, e.ori_ep]
  simp only [Finset.insert_subset_iff, Finset.union_subset_iff, physMeet_sub_iff hy.cells]

theorem tab_kind (hy : Hyp P P' Z Z' bs bs' x x' K) (τ : OTIdx (L := L) bs)
    (hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K) :
    AtomKind.table (clip L (oB (tabE hy ⟨τ, hj⟩).1)) 0 = AtomKind.table (clip L (oB τ)) 0 := by
  show AtomKind.table (clip L (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1) 0 =
    AtomKind.table (clip L (bs.get τ.1).2.1) 0
  rw [tabE_get]

theorem tab_book (hy : Hyp P P' Z Z' bs bs' x x' K) (τ : OTIdx (L := L) bs)
    (hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K) :
    (oPart (L := L) x').phys {oCell bs' x' (tabE hy ⟨τ, hj⟩).1} =
      (oPart (L := L) x).phys {oCell bs x τ} := by
  have hj2 : (oPart (L := L) x).cell ((oPart (L := L) x).cellOf ((clip L (oB τ)).min' τ.2)) ⊆ K := by
    have h3 := Finset.subset_union_left.trans hj
    rw [Partition.phys_singleton] at h3
    exact h3
  rw [Partition.phys_singleton, Partition.phys_singleton]
  have hB : clip L (oB (tabE hy ⟨τ, hj⟩).1) = clip L (oB τ) := by
    show clip L (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1 = clip L (bs.get τ.1).2.1
    rw [tabE_get]
  have hm : (clip L (oB (tabE hy ⟨τ, hj⟩).1)).min' (tabE hy ⟨τ, hj⟩).1.2 = (clip L (oB τ)).min' τ.2 :=
    min'_congr _ _ hB
  show (oPart (L := L) x').cell ((oPart (L := L) x').cellOf
      ((clip L (oB (tabE hy ⟨τ, hj⟩).1)).min' (tabE hy ⟨τ, hj⟩).1.2)) =
    (oPart (L := L) x).cell ((oPart (L := L) x).cellOf ((clip L (oB τ)).min' τ.2))
  rw [hm]
  exact cell_agree hy.cells _ hj2

theorem live_out (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') (o : GSub K Z) :
    (Z'.geo.live (e.eg o).1 && !oRet Z' bs' (e.eg o).1) = (Z.geo.live o.1 && !oRet Z bs o.1) := by
  rw [e.eg_live, ← ret_eq hy e o]

variable (R R' : PP.Reg)

/-- Unassigned atoms lying in `K` after the step. -/
def eAtomL (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    {a : {j : Z.st.aIdx // (opData P D Z bs x R).asgA j = none} //
        aSupp (Out P D Z bs x R) (.inl a) ⊆ K} ≃
      {a : {j : Z'.st.aIdx // (opData P' D' Z' bs' x' R').asgA j = none} //
        aSupp (Out P' D' Z' bs' x' R') (.inl a) ⊆ K} :=
  nestDom e.ea (V := fun a => aSupp (Out P D Z bs x R) (.inl a) ⊆ K)
    (V' := fun a => aSupp (Out P' D' Z' bs' x' R') (.inl a) ⊆ K)
    (fun j _ hv => (aSupp_sub_newA x Z j).trans hv) (fun j _ hv => (aSupp_sub_newA x' Z' j).trans hv)
    (fun j => ⟨fun ⟨h1, h2⟩ => ⟨(asgA_none_eq hy e R R' j).1 h1, (newA_iff hy e j).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(asgA_none_eq hy e R R' j).2 h1, (newA_iff hy e j).2 h2⟩⟩)

/-- Atoms lying in `K` after the step: unassigned atoms and new tables. -/
def eAtom (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    ASub K (Out P D Z bs x R) ≃ ASub K (Out P' D' Z' bs' x' R') :=
  sumDom (eAtomL R R' hy e) (tabE hy)

/-- Carried ordinary records lying in `K` after the step. -/
def eOrdL (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    {i : Z.st.ord.idx // oSupp (Out P D Z bs x R) (.inl i) ⊆ K} ≃
      {i : Z'.st.ord.idx // oSupp (Out P' D' Z' bs' x' R') (.inl i) ⊆ K} :=
  restrictEquiv e.eo (U := fun i => oSupp (Out P D Z bs x R) (.inl i) ⊆ K)
    (U' := fun i => oSupp (Out P' D' Z' bs' x' R') (.inl i) ⊆ K)
    (fun i h => (oSupp_sub_newO x Z i).trans h) (fun i h => (oSupp_sub_newO x' Z' i).trans h)
    (fun i => newO_iff hy e i)

/-- Released records lying in `K` after the step. -/
def eRel (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    {r : (opData P D Z bs x R).Rel // oSupp (Out P D Z bs x R) (.inr r) ⊆ K} ≃
      {r : (opData P' D' Z' bs' x' R').Rel // oSupp (Out P' D' Z' bs' x' R') (.inr r) ⊆ K} :=
  nestDom e.ep (V := fun r => oSupp (Out P D Z bs x R) (.inr r) ⊆ K)
    (V' := fun r => oSupp (Out P' D' Z' bs' x' R') (.inr r) ⊆ K)
    (fun q _ hv => pSub_of_newR hy.p2 hy.bb q hv) (fun q _ hv => pSub_of_newR hy.p2' hy.bb' q hv)
    (fun q => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(asgQ_none_eq hy e R R' q).1 h1,
        (rel_eq hy e R R' q).symm.trans h2⟩, (newR_iff hy e q).1 h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(asgQ_none_eq hy e R R' q).2 h1,
        (rel_eq hy e R R' q).trans h2⟩, (newR_iff hy e q).2 h3⟩⟩)

/-- Ordinary records lying in `K` after the step. -/
def eOrd (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    OSub K (Out P D Z bs x R) ≃ OSub K (Out P' D' Z' bs' x' R') :=
  sumDom (eOrdL R R' hy e) (eRel R R' hy e)

/-- Pending records lying in `K` after the step (those that stay). -/
def eStay (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    PSub K (Out P D Z bs x R) ≃ PSub K (Out P' D' Z' bs' x' R') :=
  nestDom e.ep
    (V := fun s => pSupp (Out P D Z bs x R) s ⊆ K ∧ ((Out P D Z bs x R).ori s).I.Nonempty)
    (V' := fun s => pSupp (Out P' D' Z' bs' x' R') s ⊆ K ∧ ((Out P' D' Z' bs' x' R').ori s).I.Nonempty)
    (fun q _ hv => ⟨(pSupp_sub_newP x Z q).trans hv.1, hv.2⟩)
    (fun q _ hv => ⟨(pSupp_sub_newP x' Z' q).trans hv.1, hv.2⟩)
    (fun q => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(asgQ_none_eq hy e R R' q).1 h1,
        (rel_eq hy e R R' q).symm.trans h2⟩, (newP_iff hy e q).1 h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(asgQ_none_eq hy e R R' q).2 h1,
        (rel_eq hy e R R' q).trans h2⟩, (newP_iff hy e q).2 h3⟩⟩)

private theorem eOrd_inl (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z')
    (i : Z.st.ord.idx) (hi : oSupp (Out P D Z bs x R) (.inl i) ⊆ K) :
    (eOrd R R' hy e ⟨.inl i, hi⟩).1 =
      (Sum.inl (e.eo ⟨i, (oSupp_sub_newO x Z i).trans hi⟩).1 :
        (Out P' D' Z' bs' x' R').st.ord.idx) := rfl

/-- **One strong step preserves the same names inside `K`** (Lemma RL, clauses (i)–(ii), one strong
step of the formal run). -/
def stepIso (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z') :
    LocIso K (Out P D Z bs x R) (Out P' D' Z' bs' x' R') where
  k_eq := by show Z'.st.k + 1 = Z.st.k + 1; rw [e.k_eq]
  cells := hy.cells
  plus := e.plus
  ea := eAtom R R' hy e
  ea_kind := by
    rintro ⟨j | τ, hj⟩
    · exact e.ea_kind ⟨j.1, (aSupp_sub_newA x Z j.1).trans hj⟩
    · exact tab_kind hy τ hj
  ea_book := by
    rintro ⟨j | τ, hj⟩
    · have hj1 : newA x Z j.1 ⊆ K := hj
      show pm (oPart (L := L) x') (Z'.st.part.phys
          (Z'.st.atom (e.ea ⟨j.1, (aSupp_sub_newA x Z j.1).trans hj⟩).1).book) =
        pm (oPart (L := L) x) (Z.st.part.phys (Z.st.atom j.1).book)
      rw [e.ea_book]
      exact physMeet_agree hy.cells (Finset.subset_union_left.trans hj1)
    · exact tab_book hy τ hj
  eo := eOrd R R' hy e
  eo_grade := by
    rintro ⟨i | r, hi⟩
    · rw [eOrd_inl R R' hy e i hi]; exact e.eo_grade ⟨i, (oSupp_sub_newO x Z i).trans hi⟩
    · exact e.ep_grade ⟨r.1, pSub_of_newR hy.p2 hy.bb r.1 hi⟩
  eo_anchor := by
    rintro ⟨i | r, hi⟩
    · rw [eOrd_inl R R' hy e i hi]; exact e.eo_anchor ⟨i, (oSupp_sub_newO x Z i).trans hi⟩
    · exact e.ep_anchor ⟨r.1, pSub_of_newR hy.p2 hy.bb r.1 hi⟩
  eo_weight := by
    rintro ⟨i | r, hi⟩
    · rw [eOrd_inl R R' hy e i hi]; exact e.eo_weight ⟨i, (oSupp_sub_newO x Z i).trans hi⟩
    · exact e.ep_weight ⟨r.1, pSub_of_newR hy.p2 hy.bb r.1 hi⟩
  eo_book := by
    rintro ⟨i | r, hi⟩
    · rw [eOrd_inl R R' hy e i hi]
      have hi1 : newO x Z i ⊆ K := hi
      show pm (oPart (L := L) x') (Z'.st.part.phys
          (Z'.st.ord.entry (e.eo ⟨i, (oSupp_sub_newO x Z i).trans hi⟩).1).book) =
        pm (oPart (L := L) x) (Z.st.part.phys (Z.st.ord.entry i).book)
      rw [e.eo_book]
      exact physMeet_agree hy.cells ((Finset.subset_insert _ _).trans hi1)
    · have hi1 : newR x Z r.1 ⊆ K := hi
      show pm (oPart (L := L) x') (Z'.st.part.phys
          (Z'.st.pend.entry (e.ep ⟨r.1, pSub_of_newR hy.p2 hy.bb r.1 hi⟩).1).base) =
        pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry r.1).base)
      rw [e.ep_base]
      exact physMeet_agree hy.cells ((Finset.subset_insert _ _).trans hi1)
  ep := eStay R R' hy e
  ep_grade := fun s => e.ep_grade ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩
  ep_anchor := fun s => e.ep_anchor ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩
  ep_weight := fun s => e.ep_weight ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩
  ep_book := fun s => by
    have hs : newP x Z s.1.1 ⊆ K := s.2.1
    show pm (oPart (L := L) x') (Z'.st.part.phys
        (Z'.st.pend.entry (e.ep ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩).1).book) =
      pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry s.1.1).book)
    rw [e.ep_book]
    exact physMeet_agree hy.cells
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans
        ((Finset.subset_insert _ _).trans hs))
  ep_base := fun s => by
    have hs : newP x Z s.1.1 ⊆ K := s.2.1
    show pm (oPart (L := L) x') (Z'.st.part.phys
        (Z'.st.pend.entry (e.ep ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩).1).base) =
      pm (oPart (L := L) x) (Z.st.part.phys (Z.st.pend.entry s.1.1).base)
    rw [e.ep_base]
    exact physMeet_agree hy.cells
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans
        ((Finset.subset_insert _ _).trans hs))
  eg := e.eg
  eg_I := e.eg_I
  eg_n := e.eg_n
  eg_live := fun o => live_out hy e o
  ep_orig := fun s => Subtype.ext (by
    have h := congrArg Subtype.val
      (e.ep_orig ⟨s.1.1, (pSupp_sub_newP x Z s.1.1).trans s.2.1, s.2.2⟩)
    exact h)

end Iso

end I1RLStepIso
