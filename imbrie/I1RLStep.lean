import imbrie.I1RLDefs
import imbrie.I1RLStepAux

/-! # I1RLStep · Lemma RL for one strong step of the formal run: same names inside `K` (stage RL-4, step)

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-4.

**Source.** `formal_run.md` (FR) §7.2 Lemma RL and its (X1) (l.885–909): the strong step reads "*Retirement
and release* of a record of origin `o`: the first record with `I_o ⊂ C`; it has `I_o ⊂ S`, so it is read on
`I_o`"; "*Birth:* `S`, `B`, `C` are data of the record … the assignment reads bookings meeting cells that meet
`B`, and origins with `I_o ⊂ C`"; "*Cells.*" and "*Units.*". The Lean step is `FH.opData` (the action (f2) of a
list of commits on an intermediate state; `I1JPass.opStepF` is `stripW (opData P D (gpassF P Y) bs x x.toReg).out`).

**`stepIso`** (the metadata half of Lemma RL for one strong step). Let `Z`, `Z'` be two intermediate states with
the same names inside `K` (`LocIso K Z Z'`), with (P2) (`PW.P2`: every origin interval is a nonempty interval
inside the extent) and `Σ_q ⊆ B_q` for their pending records; let `bs`, `bs'` be lists of commits `(C, B, S)`
with `C ⊆ B ⊆ S` that have **the same commits near `K`** (guard meeting `K`), in the same order; let the cells
`x.cells`, `x'.cells` after the step give partitions with the same cells inside `K` (`I1RLReg` supplies this for
histories with the same restriction). Then the two outputs have the same names inside `K`: every atom (bare,
positive, **new table**), ordinary record (carried, **released**), pending record and origin lying in `K` after
the step corresponds, with the same kind, grade, anchor, weight, booking and extent as sets of sites, the same
`(I_o, n_o, live)` and the same origin map. Parameters may differ except the schedule `a` (the floor `b_k` of
the assignment and the release).

The values (operators: rotations `T_B`, tables `F_τ`, carried operators) are **not** compared here.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RLStep

open PX PX.PW PX.RS PX.FH I1RLDefs I1RLStepAux

variable {L : ℕ}

/-! ## Reading the step -/

/-- The sites of the cells of `Pt` meeting `S`. -/
abbrev pm (Pt : Partition L) (S : Finset (Fin L)) : Finset (Fin L) := Pt.phys (Pt.meeting S)

theorem sub_pm (Pt : Partition L) (S : Finset (Fin L)) : S ⊆ pm Pt S := Pt.subset_phys_meeting S

/-- The sites through which an atom is assigned: the core of a table, the sites of the booking otherwise. -/
def aset (Y : GState L) (j : Y.st.aIdx) : Finset (Fin L) :=
  match I1ZDefs.eraseρ (Y.st.atom j).kind with
  | .table K _ => K
  | _ => Y.st.part.phys (Y.st.atom j).book

theorem aset_sub (Y : GState L) (j : Y.st.aIdx) : aset Y j ⊆ aSupp Y j := by
  unfold aset aSupp
  rcases h : (Y.st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact Finset.subset_union_left
  · exact Finset.subset_union_left
  · show K ⊆ _ ∪ kindSupp (AtomKind.table K ρ)
    exact Finset.subset_union_right

theorem exists_cell_iff (Pt : Partition L) (B : Finset (Fin Pt.n)) (T : Finset (Fin L)) :
    (∃ c ∈ B, (Pt.cell c ∩ T).Nonempty) ↔ (Pt.phys B ∩ T).Nonempty := by
  constructor
  · rintro ⟨c, hc, s, hs⟩
    rw [Finset.mem_inter] at hs
    exact ⟨s, Finset.mem_inter.2 ⟨Pt.cell_subset_phys hc hs.1, hs.2⟩⟩
  · rintro ⟨s, hs⟩
    rw [Finset.mem_inter] at hs
    exact ⟨Pt.cellOf s, Pt.mem_phys.1 hs.1, s, Finset.mem_inter.2 ⟨Pt.mem_cellOf s, hs.2⟩⟩

theorem asgAtom_iff (Y : GState L) (B : PP.Iv) (j : Y.st.aIdx) :
    AsgAtom Y B j ↔ (aset Y j ∩ clip L B).Nonempty := by
  unfold AsgAtom aset
  rcases h : (Y.st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · simp only [I1ZDefs.eraseρ]
    exact exists_cell_iff _ _ _
  · simp only [I1ZDefs.eraseρ]
    exact exists_cell_iff _ _ _
  · simp only [I1ZDefs.eraseρ]

theorem asgA_none_iff (P : Params) (D : RS.Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (j : Z.st.aIdx) :
    (opData P D Z bs x R).asgA j = none ↔ ¬ ∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j := by
  show (if h : ∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j then some (Classical.choose h) else none) =
    none ↔ _
  split_ifs with h <;> simp only [h, not_true_eq_false, not_false_eq_true]

theorem asgQ_none_iff (P : Params) (D : RS.Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (q : Z.st.pend.idx) :
    (opData P D Z bs x R).asgQ q = none ↔ ¬ ∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q := by
  show (if h : ∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q then some (Classical.choose h) else none) =
    none ↔ _
  split_ifs with h <;> simp only [h, not_true_eq_false, not_false_eq_true]

theorem min'_congr {S T : Finset (Fin L)} (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) :
    S.min' hS = T.min' hT := by
  subst h; rfl

/-! ## The setting -/

section Setting
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

/-- The hypotheses of the step (see the header). -/
structure Hyp (P P' : Params) (Z Z' : GState L) (bs bs' : List (PP.Iv × PP.Iv × PP.Iv)) (x x' : CC)
    (K : Finset (Fin L)) : Prop where
  ha : P'.a = P.a
  p2 : PW.P2 Z
  p2' : PW.P2 Z'
  bb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base
  bb' : ∀ q, (Z'.st.pend.entry q).book ⊆ (Z'.st.pend.entry q).base
  near : bs.filter (fun c => decide (NearK K c)) = bs'.filter (fun c => decide (NearK K c))
  a0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2
  a0' : ∀ c ∈ bs', c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2
  cells : CellsAgree K (oPart (L := L) x) (flagOf L x.cells (oPart x)) (oPart (L := L) x')
    (flagOf L x'.cells (oPart x'))

theorem near_of_sub {l : List (PP.Iv × PP.Iv × PP.Iv)}
    (hl : ∀ c ∈ l, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ l)
    {T : Finset (Fin L)} (hT : T ⊆ K) (hn : (T ∩ clip L c.2.1).Nonempty) :
    NearK K c ∧ (clip L c.2.1).Nonempty := by
  obtain ⟨s, hs⟩ := hn
  rw [Finset.mem_inter] at hs
  exact ⟨⟨s, Finset.mem_inter.2 ⟨clip_mono (hl c hc).2 hs.2, hT hs.1⟩⟩, ⟨s, hs.2⟩⟩

variable (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z')
include hy

include e

theorem asg_iff (j : ASub K Z) :
    (∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j.1) ↔
      (∃ τ : OTIdx (L := L) bs', AsgAtom Z' (oB τ) (e.ea j).1) := by
  have hs : aset Z' (e.ea j).1 = aset Z j.1 := by unfold aset; rw [e.ea_kind, e.ea_book]
  simp only [asgAtom_iff, hs]
  have hT : aset Z j.1 ⊆ K := (aset_sub Z j.1).trans j.2
  exact exists_tab_iff hy.near (fun c => (aset Z j.1 ∩ clip L c.2.1).Nonempty)
    (fun c hc hn => near_of_sub hy.a0 hc hT hn) (fun c hc hn => near_of_sub hy.a0' hc hT hn)

theorem b_eq : P'.b Z'.st.k = P.b Z.st.k := by
  unfold Params.b; rw [hy.ha, e.k_eq]

theorem asgQ_iff (q : PSub K Z) :
    (∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q.1) ↔
      (∃ τ : OTIdx (L := L) bs', AsgPend P' Z' (oC τ) (e.ep q).1) := by
  unfold AsgPend
  rw [e.ep_grade, e.live_ep, e.ori_ep, b_eq hy e]
  have hT : (Z.ori q.1).I ⊆ K := (ori_sub_pSupp Z q.1).trans q.2.1
  have key : ∀ l : List (PP.Iv × PP.Iv × PP.Iv), (∀ c ∈ l, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2) →
      ∀ c ∈ l, ((Z.st.pend.entry q.1).grade < P.b Z.st.k ∧ Z.geo.live (Z.orig q.1) = true ∧
        (Z.ori q.1).I ⊆ clip L c.1) → NearK K c ∧ (clip L c.2.1).Nonempty := by
    intro l hl c hc hp
    obtain ⟨s, hs⟩ := q.2.2
    exact near_of_sub hl hc hT ⟨s, Finset.mem_inter.2 ⟨hs, clip_mono (hl c hc).1 (hp.2.2 hs)⟩⟩
  exact exists_tab_iff hy.near _ (key bs hy.a0) (key bs' hy.a0')

theorem ret_eq (o : GSub K Z) : oRet Z bs o.1 = oRet Z' bs' (e.eg o).1 := by
  unfold oRet
  rw [e.eg_live, e.eg_I]
  apply decide_eq_decide.2
  apply and_congr_right
  intro _
  have key : ∀ l : List (PP.Iv × PP.Iv × PP.Iv), (∀ c ∈ l, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2) →
      ∀ c ∈ l, (Z.geo.origin o.1).I ⊆ clip L c.1 → NearK K c ∧ (clip L c.2.1).Nonempty := by
    intro l hl c hc hp
    obtain ⟨s, hs⟩ := o.2.2
    exact near_of_sub hl hc o.2.1 ⟨s, Finset.mem_inter.2 ⟨hs, clip_mono (hl c hc).1 (hp hs)⟩⟩
  exact exists_tab_iff hy.near _ (key bs hy.a0) (key bs' hy.a0')

theorem retP_eq (q : PSub K Z) : oRet Z bs (Z.orig q.1) = oRet Z' bs' (Z'.orig (e.ep q).1) := by
  have h := ret_eq hy e (PSub.orig q)
  rw [e.ep_orig] at h
  exact h

variable (R R' : PP.Reg)

theorem rel_eq (q : PSub K Z) :
    (opData P D Z bs x R).rel q.1 = (opData P' D' Z' bs' x' R').rel (e.ep q).1 := by
  show (decide (P.b Z.st.k ≤ (Z.st.pend.entry q.1).grade) && oRet Z bs (Z.orig q.1)) =
    (decide (P'.b Z'.st.k ≤ (Z'.st.pend.entry (e.ep q).1).grade) && oRet Z' bs' (Z'.orig (e.ep q).1))
  rw [b_eq hy e, e.ep_grade, retP_eq hy e]

theorem asgQ_none_eq (q : PSub K Z) :
    (opData P D Z bs x R).asgQ q.1 = none ↔ (opData P' D' Z' bs' x' R').asgQ (e.ep q).1 = none := by
  rw [asgQ_none_iff, asgQ_none_iff, asgQ_iff hy e q]

theorem asgA_none_eq (j : ASub K Z) :
    (opData P D Z bs x R).asgA j.1 = none ↔ (opData P' D' Z' bs' x' R').asgA (e.ea j).1 = none := by
  rw [asgA_none_iff, asgA_none_iff, asg_iff hy e j]

end Setting

/-! ## The new tables -/

section Tables
variable {L : ℕ} (K : Finset (Fin L))

/-- A commit whose new table lies in `K` for the partition `Pt` after the step. -/
def TabIn (Pt : Partition L) (c : PP.Iv × PP.Iv × PP.Iv) : Prop :=
  ∃ h : (clip L c.2.1).Nonempty, Pt.cell (Pt.cellOf ((clip L c.2.1).min' h)) ∪ clip L c.2.1 ⊆ K

variable {K} (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)

/-- The new tables of the step lying in `K`, as indices of the list of commits. -/
def tabDom :
    {τ : OTIdx (L := L) bs // (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K} ≃
      {i : Fin bs.length // TabIn K (oPart (L := L) x) (bs.get i)} :=
  (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans (Equiv.subtypeEquivRight fun i => by
    unfold TabIn
    simp only [Partition.phys_singleton]
    rfl)

theorem tabDom_apply (τ : {τ : OTIdx (L := L) bs //
    (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K}) : (tabDom bs x τ).1 = τ.1.1 := rfl

theorem tabDom_symm_apply (i : {i : Fin bs.length // TabIn K (oPart (L := L) x) (bs.get i)}) :
    ((tabDom bs x).symm i).1.1 = i.1 := rfl

end Tables

section TabE
variable {P P' : Params} {Z Z' : GState L} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC}
  {K : Finset (Fin L)} (hy : Hyp P P' Z Z' bs bs' x x' K)

theorem tabIn_near {l : List (PP.Iv × PP.Iv × PP.Iv)} (hl : ∀ c ∈ l, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (Pt : Partition L) : ∀ c ∈ l, TabIn K Pt c → NearK K c := by
  rintro c hc ⟨h, hsub⟩
  obtain ⟨s, hs⟩ := h
  exact ⟨s, Finset.mem_inter.2 ⟨clip_mono (hl c hc).2 hs, hsub (Finset.mem_union_right _ hs)⟩⟩

include hy

theorem tabIn_iff (c : PP.Iv × PP.Iv × PP.Iv) :
    TabIn K (oPart (L := L) x) c ↔ TabIn K (oPart (L := L) x') c := by
  have one : ∀ (P1 P2 : Partition L) (f1 : Fin P1.n → Bool) (f2 : Fin P2.n → Bool),
      CellsAgree K P1 f1 P2 f2 → TabIn K P1 c → TabIn K P2 c := by
    rintro P1 P2 f1 f2 h ⟨hn, hsub⟩
    refine ⟨hn, ?_⟩
    rw [cell_agree h _ (Finset.subset_union_left.trans hsub)]
    exact hsub
  exact ⟨one _ _ _ _ hy.cells, one _ _ _ _ (cellsAgree_symm hy.cells)⟩

/-- The middle of `tabE`: indices of the two lists. -/
def tabMid : {i : Fin bs.length // TabIn K (oPart (L := L) x) (bs.get i)} ≃
    {i : Fin bs'.length // TabIn K (oPart (L := L) x) (bs'.get i)} :=
  idxEquiv (TabIn K (oPart (L := L) x))
    (filter_of_near hy.near _ (tabIn_near hy.a0 _) (tabIn_near hy.a0' _))

theorem tabMid_get (i : {i : Fin bs.length // TabIn K (oPart (L := L) x) (bs.get i)}) :
    bs'.get (tabMid hy i).1 = bs.get i.1 :=
  idxEquiv_get _ _ _

/-- **The new tables lying in `K` correspond**, commit by commit. -/
def tabE :
    {τ : OTIdx (L := L) bs // (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K} ≃
      {τ : OTIdx (L := L) bs' // (oPart (L := L) x').phys {oCell bs' x' τ} ∪ clip L (oB τ) ⊆ K} :=
  (tabDom bs x).trans ((tabMid hy).trans
      ((Equiv.subtypeEquivRight fun i => tabIn_iff hy (bs'.get i)).trans (tabDom bs' x').symm))

theorem tabE_get (τ : {τ : OTIdx (L := L) bs //
    (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K}) :
    bs'.get (tabE hy τ).1.1 = bs.get τ.1.1 :=
  tabMid_get hy (tabDom bs x τ)

end TabE

end I1RLStep
