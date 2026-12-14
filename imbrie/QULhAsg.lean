import imbrie.QULeAsg
import imbrie.QULbHist
import imbrie.I1RLDefs
import imbrie.QLRun

/-! # QULhAsg · the state fields of `GuardSepR` on a state from a correspondence WITH A MARGIN (worker QULh)

Round of 2026-12-07 20:00, item 3, row `QULh`; log `QU_LH_log.md`.

`QULb.AsgStR P Z bs V` asks, at the births `(C, B, S)` of the clock: `asg` (the items assigned to the birth
lie in `clip S`) when the guard lies in the value box `V`, `out` (they lie in `clip S ∪ Vᶜ`) at every birth,
and the supports `aop`, `pop`. Here they are obtained on a state `Z` (the local formal state) from a state
`Zw` (the witness's formal state, where the assignment is proved in metadata form, `QULe.AsgInM`) through
a correspondence `LocIso A Zw Z` on an agreement box `A`, provided the items of `Z` that meet `V` lie in `A`
(`Reach V A Z`). No `Unmatched` hypothesis: an item of `Z` meeting `V` is matched, hence assigned on the
witness's side to the same birth, hence in `clip S`; an item missing `V` lies in `Vᶜ`.

**Finding LH1 (the margin).** With `A = V` (the agreement after the pass is `T1RunsDR.mid`, on the box
`KmT k`, and the value box of `QULb.CClockGR.rest` is the same `KmT k`) `Reach V V Z` says that no item of
the local state straddles `∂V`, which fails generically; and nothing else in `LocEq V` speaks of a
straddling item. So the agreement must hold on a box `A` strictly larger than the value box, by the
diameter of the items after the pass.

* `Reach`, `Reach.of_diam` (a diameter bound gives the reach of the `d`-interior);
* **`asgInM_transfer`** (one birth), `AsgMR` (the assignment clauses of `AsgStR` in metadata form),
  `AsgMR.rIso` (carried by `I1QRel.RIso`), `AsgMR.toAsgStR`, **`asgMR_of_agree`**;
* supports inside the agreement box from the other state (`aop_of_locEq`, `pop_of_locEq`,
  `osup_of_locEq`, `psup_of_locEq`), the items outside it as the explicit `SuppOut`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULh

open PX PX.PW PX.RS I1RLDefs QLRun

variable {L : ℕ}

/-! ## 1. The reach of the value box in the agreement box -/

/-- **The reach of `V` in `A`**: every atom and every pending record of `Z` whose support meets `V` lies in
`A`. (With `A = V`: no item straddles `∂V`, finding LH1.) -/
structure Reach (V A : Finset (Fin L)) (Z : GState L) : Prop where
  atom : ∀ j, (aSupp Z j ∩ V).Nonempty → aSupp Z j ⊆ A
  pend : ∀ q, (pSupp Z q ∩ V).Nonempty → pSupp Z q ⊆ A

/-- **A diameter bound gives the reach**: if every item has its support inside an interval of at most `d`
sites, and every site of `Λ` within `d` of `V` lies in `A`, then `Reach V A`. -/
theorem Reach.of_diam {V A : Finset (Fin L)} {Z : GState L} {d : ℕ}
    (hA : ∀ x ∈ V, ∀ y : Fin L, y.val ≤ x.val + d → x.val ≤ y.val + d → y ∈ A)
    (ha : ∀ j, ∀ x ∈ aSupp Z j, ∀ y ∈ aSupp Z j, y.val ≤ x.val + d)
    (hp : ∀ q, ∀ x ∈ pSupp Z q, ∀ y ∈ pSupp Z q, y.val ≤ x.val + d) : Reach V A Z := by
  refine ⟨fun j ⟨x, hx⟩ y hy => ?_, fun q ⟨x, hx⟩ y hy => ?_⟩
  · rw [Finset.mem_inter] at hx
    exact hA x hx.2 y (ha j x hx.1 y hy) (ha j y hy x hx.1)
  · rw [Finset.mem_inter] at hx
    exact hA x hx.2 y (hp q x hx.1 y hy) (hp q y hy x hx.1)

/-! ## 2. The assignment, one birth -/

/-- **`AsgInM` transferred through a correspondence with a margin.** The items of `Z` assigned to `(C, B)`
lie in `clip S ∪ Vᶜ`, and in `clip S` when the guard lies in `V`: an item meeting `V` lies in `A` (`Reach`),
is matched by `e`, is assigned to the same birth in `Zw`, hence lies in `clip S`. -/
theorem asgInM_transfer {Pw P : Params} {Zw Z : GState L} {A V : Finset (Fin L)} (e : LocIso A Zw Z)
    (hb : P.b Z.st.k = Pw.b Zw.st.k) (hp2 : PW.P2 Z) (hR : Reach V A Z) {C B S : PP.Iv}
    (hCB : C.Sub B) (hBS : B.Sub S) (hw : QULe.AsgInM Pw (clip L S) Zw C B) :
    QULe.AsgInM P (clip L S ∪ Vᶜ) Z C B ∧ (clip L S ⊆ V → QULe.AsgInM P (clip L S) Z C B) := by
  have hA : ∀ j, AsgAtom Z B j → (aSupp Z j ∩ V).Nonempty → aSupp Z j ⊆ clip L S := by
    intro j hj hV
    have hjA : aSupp Z j ⊆ A := hR.atom j hV
    let j0 : ASub A Zw := e.ea.symm ⟨j, hjA⟩
    have e1 : (e.ea j0).1 = j := by simp [j0]
    have hj0 : AsgAtom Zw B j0.1 := (QPGLoc.asgAtom_ea e B j0).1 (by rw [e1]; exact hj)
    rw [← e1, e.aSupp_ea j0]
    exact hw.atom j0.1 hj0
  have hP : ∀ q, AsgPend P Z C q → (pSupp Z q ∩ V).Nonempty → pSupp Z q ⊆ clip L S := by
    intro q hq hV
    have hqA : pSupp Z q ⊆ A := hR.pend q hV
    let q0 : PSub A Zw := e.ep.symm ⟨q, hqA, (hp2.ival q).2⟩
    have e1 : (e.ep q0).1 = q := by simp [q0]
    have hq0 : AsgPend Pw Zw C q0.1 := (QPGLoc.asgPend_ep e hb C q0).1 (by rw [e1]; exact hq)
    rw [← e1, e.pSupp_ep q0]
    exact (hw.pend q0.1 hq0).1
  refine ⟨⟨fun j hj => ?_, fun q hq => ?_⟩, fun hSV => ⟨fun j hj => ?_, fun q hq => ?_⟩⟩
  · by_cases hV : (aSupp Z j ∩ V).Nonempty
    · exact (hA j hj hV).trans Finset.subset_union_left
    · intro y hy
      exact Finset.mem_union_right _
        (Finset.mem_compl.2 fun hyV => hV ⟨y, Finset.mem_inter.2 ⟨hy, hyV⟩⟩)
  · refine ⟨?_, (hp2.ival q).2⟩
    by_cases hV : (pSupp Z q ∩ V).Nonempty
    · exact (hP q hq hV).trans Finset.subset_union_left
    · intro y hy
      exact Finset.mem_union_right _
        (Finset.mem_compl.2 fun hyV => hV ⟨y, Finset.mem_inter.2 ⟨hy, hyV⟩⟩)
  · obtain ⟨s, hs⟩ := (I1RLStep.asgAtom_iff Z B j).1 hj
    have hsV : s ∈ V := hSV (clip_mono hBS (Finset.mem_inter.1 hs).2)
    have hsA : s ∈ aSupp Z j := I1RLStep.aset_sub Z j (Finset.mem_inter.1 hs).1
    exact hA j hj ⟨s, Finset.mem_inter.2 ⟨hsA, hsV⟩⟩
  · obtain ⟨s, hs⟩ := (hp2.ival q).2
    have hsC : s ∈ clip L C := hq.2.2 hs
    have hsV : s ∈ V := hSV (clip_mono (QUGSep.sub_trans' hCB hBS) hsC)
    exact ⟨hP q hq ⟨s, Finset.mem_inter.2 ⟨ori_sub_pSupp Z q hs, hsV⟩⟩, (hp2.ival q).2⟩

/-! ## 3. The assignment clauses of `AsgStR` in metadata form -/

/-- **The assignment clauses of `QULb.AsgStR`, metadata form** (no `op ≠ 0` guard). -/
structure AsgMR (P : Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (V : Finset (Fin L)) :
    Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    QULe.AsgInM P (clip L c.2.2) Z c.1 c.2.1
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QULe.AsgInM P (clip L c.2.2 ∪ Vᶜ) Z c.1 c.2.1

/-- `AsgMR` is carried by a renaming of rosters (`QULe.asgInM_rIso`). -/
theorem AsgMR.rIso {P : Params} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (e : I1QRel.RIso Z Z') (h : AsgMR P Z bs V) : AsgMR P Z' bs V :=
  ⟨fun c hc hB hS => QULe.asgInM_rIso e (h.asg c hc hB hS),
    fun c hc hB => QULe.asgInM_rIso e (h.out c hc hB)⟩

/-- **`QULb.AsgStR` from `AsgMR` and the supports.** -/
theorem AsgMR.toAsgStR {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (h : AsgMR P Z bs V)
    (aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op)
    (pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op) : QULb.AsgStR P Z bs V :=
  ⟨fun c hc hB hS => (h.asg c hc hB hS).toAsgIn, fun c hc hB => (h.out c hc hB).toAsgIn, aop, pop⟩

/-- **`AsgMR` on `Z` from the metadata assignment on `Zw` at every birth, through `LocEq A` with the
reach of `V` in `A`.** -/
theorem asgMR_of_agree {Pw P : Params} {Zw Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {A V : Finset (Fin L)} (h : LocEq A Zw Z) (hb : P.b Z.st.k = Pw.b Zw.st.k) (hp2 : PW.P2 Z)
    (hR : Reach V A Z) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hw : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QULe.AsgInM Pw (clip L c.2.2) Zw c.1 c.2.1) :
    AsgMR P Z bs V := by
  obtain ⟨e, -⟩ := h
  exact ⟨fun c hc hB hS => (asgInM_transfer e hb hp2 hR (ha0 c hc).1 (ha0 c hc).2 (hw c hc hB)).2 hS,
    fun c hc hB => (asgInM_transfer e hb hp2 hR (ha0 c hc).1 (ha0 c hc).2 (hw c hc hB)).1⟩

/-! ## 4. Supports: inside the agreement box from the other state, outside as a hypothesis -/

/-- **The support clauses of a state for its items NOT inside `V`.** -/
structure SuppOut (V : Finset (Fin L)) (Z : GState L) : Prop where
  ord : ∀ i, ¬ oSupp Z i ⊆ V →
    MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  base : ∀ q, ¬ pSupp Z q ⊆ V →
    MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  atom : ∀ j, ¬ aSupp Z j ⊆ V → MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op

section Supp
variable {Zw Z : GState L} {A : Finset (Fin L)}

theorem aop_of_locEq (h : LocEq A Zw Z) (hw : ∀ j, MFI.SupportedOn (aSupp Zw j) (Zw.st.atom j).op)
    (hout : ∀ j, ¬ aSupp Z j ⊆ A → MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op) :
    ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op := by
  obtain ⟨e, hv⟩ := h
  intro j
  by_cases hj : aSupp Z j ⊆ A
  · let j0 : ASub A Zw := e.ea.symm ⟨j, hj⟩
    have e1 : (e.ea j0).1 = j := by simp [j0]
    rw [← e1, e.aSupp_ea j0, hv.atom j0]
    exact hw j0.1
  · exact hout j hj

theorem psup_of_locEq (h : LocEq A Zw Z) (hp2 : PW.P2 Z)
    (hw : ∀ q, MFI.SupportedOn (Zw.st.part.phys (Zw.st.pend.entry q).base) (Zw.st.pend.entry q).op)
    (hout : ∀ q, ¬ pSupp Z q ⊆ A →
      MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op) :
    ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op := by
  obtain ⟨e, hv⟩ := h
  intro q
  by_cases hq : pSupp Z q ⊆ A
  · let q0 : PSub A Zw := e.ep.symm ⟨q, hq, (hp2.ival q).2⟩
    have e1 : (e.ep q0).1 = q := by simp [q0]
    rw [← e1, e.ep_base q0, hv.pend q0]
    exact hw q0.1
  · exact hout q hq

theorem pop_of_psup (hp : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base)
    (Z.st.pend.entry q).op) : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op :=
  fun q => (hp q).mono (base_sub_pSupp Z q)

theorem osup_of_locEq (h : LocEq A Zw Z)
    (hw : ∀ i, MFI.SupportedOn (Zw.st.part.phys (Zw.st.ord.entry i).book) (Zw.st.ord.entry i).op)
    (hout : ∀ i, ¬ oSupp Z i ⊆ A →
      MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op) :
    ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op := by
  obtain ⟨e, hv⟩ := h
  intro i
  by_cases hi : oSupp Z i ⊆ A
  · let i0 : OSub A Zw := e.eo.symm ⟨i, hi⟩
    have e1 : (e.eo i0).1 = i := by simp [i0]
    rw [← e1, e.eo_book i0, hv.ord i0]
    exact hw i0.1
  · exact hout i hi

end Supp

end QULh
