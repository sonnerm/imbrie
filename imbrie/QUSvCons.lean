import imbrie.QUSvZone
import imbrie.QUExtFar
import imbrie.QLStep
import imbrie.QPRLV2Row
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.I1RLStep
import imbrie.I1RLStepIso
import imbrie.I1RPVal
import imbrie.QLPass
import imbrie.QLShell

/-! # QUSvCons · what the consumers read, re-derived from the zone invariant

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSv`. Log: `imbrie/QU_SV_log.md`.

Every global support field that S1 of `QU_SUP_log.md` falsifies is read by its consumers only (i) for
items inside a box, exactly, or (ii) for items away from a box, as "acts off the box". Both follow from
`QUSvZone.ZInv Z` as soon as the box lies in the zone `Z`:

* `ext` (`QUExt.FarOff X B`, the hypothesis of `QUExt.extLate_of_farOff`): **`farOff_of_zinv`** (`B`'s
  sites in the zone), **`farOffStmt_of_zinv`**, **`extLate_of_zinv`** (`QPDRL.ExtLateStmt` from the zone
  invariant of the local state at the row's clock, with the key's booking in the zone);
* QULh's outside supports: `SuppOutT V` (the collar-tolerant form of `QULh.SuppOut V`: every item acts
  inside its nominal support plus the outside of `V`; `QULh.SuppOut` itself asks EXACT supports of the
  items not inside `V`, which is what S1 falsifies), **`suppOutT_of_zinv`**;
* RLV's step values (`QLStep.stepVal_of`): its `osup`, `psup` are read only for records inside `K`:
  **`stepVal_of_in`** (the same conclusion from the records inside `K`), **`stepVal_of_zinv`**;
* QULb's rotations (`QULb.rot_supp_near`, `rot_supp_out`, through `GuardSepR.aop`, `pop`):
  **`rotZ_supp_nearZ`**, **`rotZ_supp_outZ`** (the same conclusions from the zone invariant);
* the pass's value lemma (`QLRun.ValSt.asup`, `asup'`, read only by `QLPass.comm_D_sub` to drop the atoms
  booked off a record lying in the box): **`comm_D_sub_zinv`**;
* the row's window (`QPRLV2Row.WinClos.asup`, read by `diff_near` / `eref_diff` for atoms off the window
  and atoms inside the box): **`diff_near_zinv`** (the far-atom half from the zone invariant). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSv

open MBL ImbrieModel PX PX.PW PX.RS I1RLDefs

variable {L : ℕ}

/-! ## 1. `ext` -/

/-- **`FarOff` from the zone invariant** when the sites of `B` lie in the zone. -/
theorem farOff_of_zinv {X : State L} {Z : Finset (Fin L)} (h : ZInv Z X) {B : Finset ℤ}
    (hB : ∀ y : Fin L, ((y : ℕ) : ℤ) ∈ B → y ∈ Z) : QUExt.FarOff X B := by
  intro j hj
  refine (h.atom j).mono fun y hy => QUExt.mem_offSites.2 ?_
  rcases Finset.mem_union.1 hy with hy | hy
  · exact hj y hy
  · exact fun hyB => (Finset.mem_compl.1 hy) (hB y hyB)

section Ext
open QPRun QPT1Price QPRLK
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`QUExt.FarOffStmt` from the zone invariant of the local states**: at every point of `Dr''` of every
witnessed later-clock row, some zone holding the key's booking carries the zone invariant of the local
state at the row's clock. -/
theorem farOffStmt_of_zinv
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∃ Z : Finset (Fin L),
        ZInv Z (QUT1Ref.stL F par' γ L e r.1 x) ∧ ∀ y : Fin L, ((y : ℕ) : ℤ) ∈ r.2 → y ∈ Z) :
    QUExt.FarOffStmt F par' γ := by
  intro L e n r hne h0 x hx
  obtain ⟨Z, hZ, hB⟩ := h L e n r hne h0 x hx
  exact farOff_of_zinv hZ hB

/-- **The field `ext` from the zone invariant** (`QUExt.extLate_of_farOff`; every `F`, `par'`, `γ`). -/
theorem extLate_of_zinv
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∃ Z : Finset (Fin L),
        ZInv Z (QUT1Ref.stL F par' γ L e r.1 x) ∧ ∀ y : Fin L, ((y : ℕ) : ℤ) ∈ r.2 → y ∈ Z) :
    QPDRL.ExtLateStmt F par' γ :=
  QUExt.extLate_of_farOff (farOffStmt_of_zinv h)

end Ext

/-! ## 2. The outside supports, collar-tolerant -/

/-- **The collar-tolerant form of `QULh.SuppOut V`**: every item acts inside its nominal support plus the
outside of `V` (no item intrudes into `V` beyond its support). -/
structure SuppOutT (V : Finset (Fin L)) (Y : GState L) : Prop where
  ord : ∀ i, MFI.SupportedOn (oSupp Y i ∪ Vᶜ) (Y.st.ord.entry i).op
  base : ∀ q, MFI.SupportedOn (pSupp Y q ∪ Vᶜ) (Y.st.pend.entry q).op
  atom : ∀ j, MFI.SupportedOn (aSupp Y j ∪ Vᶜ) (Y.st.atom j).op

/-- **`SuppOutT V` from the zone invariant at a zone containing `V`.** -/
theorem suppOutT_of_zinv {Y : GState L} {Z V : Finset (Fin L)} (h : ZInv Z Y.st) (hV : V ⊆ Z) :
    SuppOutT V Y := by
  have hc : Zᶜ ⊆ Vᶜ := Finset.compl_subset_compl.2 hV
  refine ⟨fun i => (h.ord i).mono (Finset.union_subset_union (Finset.subset_insert _ _) hc),
    fun q => (h.pend q).mono (Finset.union_subset_union (base_sub_pSupp Y q) hc),
    fun j => (h.atom j).mono (Finset.union_subset_union subset_union_left hc)⟩

/-- **The exact supports of the items inside `V`** from the zone invariant at a zone containing `V`
(what `QULh.aop_of_locEq` and its twins otherwise take from the agreement with the witness). -/
theorem inside_of_zinv {Y : GState L} {Z V : Finset (Fin L)} (h : ZInv Z Y.st) (hV : V ⊆ Z) :
    (∀ i, oSupp Y i ⊆ V →
      MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op) ∧
    (∀ q, pSupp Y q ⊆ V →
      MFI.SupportedOn (Y.st.part.phys (Y.st.pend.entry q).base) (Y.st.pend.entry q).op) ∧
    (∀ j, aSupp Y j ⊆ V → MFI.SupportedOn (aSupp Y j) (Y.st.atom j).op) := by
  refine ⟨fun i hi => h.ordIn i (((Finset.subset_insert _ _).trans hi).trans hV),
    fun q hq => h.pendIn q (((base_sub_pSupp Y q).trans hq).trans hV), fun j hj => ?_⟩
  exact (h.atomIn j ((subset_union_left.trans hj).trans hV)).mono subset_union_left

/-! ## 3. RLV's step values read the record supports inside `K` only -/

section StepVal
open PX.FH I1RLStep I1RLStepIso I1RPVal QLPass QLStep
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

/-- **Lemma RL (iv) for one strong step from the record supports INSIDE `K` only**
(`QLStep.stepVal_of`, whose global `osup`, `psup` are read only there). -/
theorem stepVal_of_in (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z')
    (hv : ValAgree e)
    (osup : ∀ i, oSupp Z i ⊆ K →
      MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (psup : ∀ q, pSupp Z q ⊆ K →
      MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (hc : StepConj (D := D) (D' := D') hy R R') :
    ValAgree (stepIso (D := D) (D' := D') R R' hy e) where
  atom := by
    rintro ⟨j | τ, hj⟩
    · exact hv.atom ⟨j.1, (aSupp_sub_newA x Z j.1).trans hj⟩
    · exact hc.tab τ hj
  ord := by
    rintro ⟨i | r, hi⟩
    · have hi1 : oSupp Z i ⊆ K := (oSupp_sub_newO x Z i).trans hi
      show ((opData P' D' Z' bs' x' R').Tall : Op L) * (Z'.st.ord.entry (e.eo ⟨i, hi1⟩).1).op *
          star ((opData P' D' Z' bs' x' R').Tall : Op L) =
        ((opData P D Z bs x R).Tall : Op L) * (Z.st.ord.entry i).op * star ((opData P D Z bs x R).Tall : Op L)
      rw [hv.ord ⟨i, hi1⟩]
      exact hc.conj _ (supp_mono (osup i hi1) ((Finset.subset_insert _ _).trans hi1))
    · have hr := pSub_of_newR hy.p2 hy.bb r.1 hi
      show ((opData P' D' Z' bs' x' R').Tall : Op L) * (Z'.st.pend.entry (e.ep ⟨r.1, hr⟩).1).op *
          star ((opData P' D' Z' bs' x' R').Tall : Op L) =
        ((opData P D Z bs x R).Tall : Op L) * (Z.st.pend.entry r.1).op *
          star ((opData P D Z bs x R).Tall : Op L)
      rw [hv.pend ⟨r.1, hr⟩]
      exact hc.conj _ (supp_mono (psup r.1 hr.1) ((base_sub_pSupp Z r.1).trans hr.1))
  pend := by
    intro s
    have hs : pSupp Z s.1.1 ⊆ K := (pSupp_sub_newP x Z s.1.1).trans s.2.1
    show ((opData P' D' Z' bs' x' R').Tall : Op L) * (Z'.st.pend.entry (e.ep ⟨s.1.1, hs, s.2.2⟩).1).op *
        star ((opData P' D' Z' bs' x' R').Tall : Op L) =
      ((opData P D Z bs x R).Tall : Op L) * (Z.st.pend.entry s.1.1).op *
        star ((opData P D Z bs x R).Tall : Op L)
    rw [hv.pend ⟨s.1.1, hs, s.2.2⟩]
    exact hc.conj _ (supp_mono (psup s.1.1 hs) ((base_sub_pSupp Z s.1.1).trans hs))

/-- **Lemma RL (iv) for one strong step from the zone invariant** of the first state at a zone containing
`K` (no global supports). -/
theorem stepVal_of_zinv (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z')
    (hv : ValAgree e) {Zn : Finset (Fin L)} (hz : ZInv Zn Z.st) (hK : K ⊆ Zn)
    (hc : StepConj (D := D) (D' := D') hy R R') :
    ValAgree (stepIso (D := D) (D' := D') R R' hy e) :=
  stepVal_of_in R R' hy e hv (inside_of_zinv hz hK).1 (inside_of_zinv hz hK).2.1 hc

end StepVal

/-! ## 4. QULb's rotations from the zone invariant -/

/-- The rotation of a triple is supported on any set `G ⊇ clip B` carrying its birth matrix. -/
theorem rotZ_suppG (P : Params) (D : RS.Diag L) (Zs : GState L) (c : PP.Iv × PP.Iv × PP.Iv)
    {G : Finset (Fin L)} (hBG : clip L c.2.1 ⊆ G) (hK : MFI.SupportedOn G (birthOp P Zs c.1 c.2.1)) :
    MFI.SupportedOn G (QPRLV2.rotZ P D Zs c : Op L) := by
  unfold QPRLV2.rotZ PX.FH.oRot
  apply controlled_supported hBG
  intro e e' hee
  rw [slice_congr hK e e' hee]

/-- **`QULb.rot_supp_near` from the zone invariant** (no global `aop`, `pop`): a birth whose guard lies in
`V ⊆ Z` and whose assigned items lie in its guard has its rotation on its guard. -/
theorem rotZ_supp_nearZ (P : Params) (D : RS.Diag L) (Zs : GState L) {Z V : Finset (Fin L)}
    (h : ZInv Z Zs.st) (hVZ : V ⊆ Z) {c : PP.Iv × PP.Iv × PP.Iv} (hBS : c.2.1.Sub c.2.2)
    (hSV : clip L c.2.2 ⊆ V) (hA : QPGLoc.AsgIn P (clip L c.2.2) Zs c.1 c.2.1) :
    MFI.SupportedOn (clip L c.2.2) (QPRLV2.rotZ P D Zs c : Op L) := by
  have hi := asg_items P Zs h hVZ hA (Or.inl hSV)
  exact rotZ_suppG P D Zs c (clip_mono hBS) (birthOp_suppG P Zs hi.1 hi.2)

/-- **`QULb.rot_supp_out` from the zone invariant**: any birth whose assigned items lie in its guard plus
the outside of `V ⊆ Z` has its rotation on its guard plus the outside of `V`. -/
theorem rotZ_supp_outZ (P : Params) (D : RS.Diag L) (Zs : GState L) {Z V : Finset (Fin L)}
    (h : ZInv Z Zs.st) (hVZ : V ⊆ Z) {c : PP.Iv × PP.Iv × PP.Iv} (hBS : c.2.1.Sub c.2.2)
    (hA : QPGLoc.AsgIn P (clip L c.2.2 ∪ Vᶜ) Zs c.1 c.2.1) :
    MFI.SupportedOn (clip L c.2.2 ∪ Vᶜ) (QPRLV2.rotZ P D Zs c : Op L) := by
  have hi := asg_items P Zs h hVZ hA (Or.inr subset_union_right)
  exact rotZ_suppG P D Zs c ((clip_mono hBS).trans subset_union_left)
    (birthOp_suppG P Zs hi.1 hi.2)

/-! ## 5. The pass's commutator with the diagonal energy (`QLPass.comm_D_sub`, read by `ValSt.asup`) -/

section CommD
open QLPass QLShell

/-- **`QLPass.comm_D_sub` from the zone invariant**: for `A` supported on `S` inside the zone, with every
atom meeting `S` inside `K'`, `[A, D] = Σ_{atoms inside K'} [A, d_j]`. This is the only place where the
pass's value lemma reads the GLOBAL atom supports `ValSt.asup`, `asup'` (through `comm_D_eq`). -/
theorem comm_D_sub_zinv {S Zn K' : Finset (Fin L)} (Z : GState L) (hz : ZInv Zn Z.st) (hSZ : S ⊆ Zn)
    (hc : AllClos S K' Z) {A : Op L} (hA : MFI.SupportedOn S A) :
    PX.comm A Z.st.D = ∑ j : ASub K' Z, PX.comm A (Z.st.atom j.1).op := by
  unfold State.D PX.comm
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j => aSupp Z j ⊆ K')) ?_).symm
    (Finset.sum_subtype _ (fun x => by simp) _)
  intro j _ hj
  have hnp : ¬ aSupp Z j ⊆ K' := by simpa using hj
  have hdis : Disjoint S (Z.st.part.phys (Z.st.atom j).book ∪ Znᶜ) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_union.1 hs2 with hs2 | hs2
    · exact hnp (hc j ⟨s, Finset.mem_inter.2 ⟨hs2, hs1⟩⟩)
    · exact (Finset.mem_compl.1 hs2) (hSZ hs1)
  have hcm := BoundedMBL.commute_supported_disjoint hA (hz.atom j) hdis
  rw [hcm.eq, sub_self]

end CommD

/-! ## 6. The row's window: atoms off the window -/

/-- **`QPRLV2Row.diff_near` from the zone invariant** (the window `Iw` inside the zone, every atom meeting
the window inside `K`): the `D`-difference of two configurations differing only on the window reads only
the atoms whose nominal support meets the window. The global `WinClos.asup` is not needed. -/
theorem diff_near_zinv {Iw Zn : Finset (Fin L)} {Y : GState L} (hz : ZInv Zn Y.st) (hIw : Iw ⊆ Zn)
    {s1 s2 : Config L} (h12 : ∀ i, i ∉ Iw → s1 i = s2 i) :
    Y.st.D s1 s1 - Y.st.D s2 s2 =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (aSupp Y j) Iw),
        ((Y.st.atom j).op s1 s1 - (Y.st.atom j).op s2 s2) := by
  rw [QPRLV2Row.D_apply, QPRLV2Row.D_apply, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_filter_of_ne fun j _ hne => ?_
  intro hd
  apply hne
  have hs : MFI.SupportedOn (aSupp Y j ∪ Znᶜ) (Y.st.atom j).op :=
    (hz.atom j).mono (Finset.union_subset_union subset_union_left subset_rfl)
  rw [CrowdedRun.diagonal_reads hs s1 s2 fun i hi => h12 i fun hw => by
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.disjoint_left.1 hd hi hw
    · exact (Finset.mem_compl.1 hi) (hIw hw), sub_self]

end QUSv
