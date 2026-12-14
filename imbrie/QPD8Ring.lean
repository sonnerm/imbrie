import imbrie.QCRouteC
import imbrie.QPFRowRing

/-! # QPD8Ring · truth check of `QCRouteC.RingZoneSep` (D8, task 1)

`QCRouteC.RingZoneSep Z ringG testedG changed`: every pending record of `Z` whose extent
`ext q = phys (base q)` meets a ring guard is disjoint from every tested guard and from the changed sites.
It is a SKELETON statement (extents only; no operator is read).

**Verdict: false as typed** at the intended instantiation (`Z` the post-pass, pre-birth state of the clock of
a ring birth, `ringG` its guard, `testedG` the guards of tested births, `changed` the changed sites), in the
nested configuration and beyond it:

* `not_ringZoneSep_of_meets`: ONE pending record whose extent meets a ring guard and a tested guard (or the
  changed sites) refutes it. No nesting is needed.
* `not_ringZoneSep_of_common`, `not_ringZoneSep_nested`, `not_ringZoneSep_nested_changed`: in the nested
  configuration (a tested guard, or the changed sites, inside a ring guard) one pending record meeting the
  INNER set refutes it; `ringZoneSep_nested_imp`: there `RingZoneSep` says that NO pending record meets the
  inner tested guard at all.
* The link to the run (pass level, any primitives, any refusal predicate): the post-pass state
  `FC.cpassC P Y π lng` contains (i) every pending record of `Y` with the same extent
  (`pend_old_cpassC`); (ii) a pending residual record for EVERY selected ordinary record `i`, with extent
  `phys (Weak.base i)`, whatever the value of the residual (`pend_res_cpassC`); (iii) a one-shell `Q`-word
  for every pending record `q` of `Y` and every accumulated shell term `t` whose booking meets `base q`, with
  extent `phys (base q ∪ tBook t)` (`pend_qword_cpassC`). Hence `not_ringZoneSep_cpassC_old`,
  `not_ringZoneSep_cpassC_sel` (nested configuration and one selected record whose base meets the inner set),
  and `not_ringZoneSep_cpassC_qword` (NO nesting: an old pending record meeting a ring guard and one
  accumulated term reaching a tested guard). `not_ringZoneSep_wPassC_sel`: the same at the pre-birth state
  `FC.wPassC par W x` of the completed run.
* Filtered run (option (e)): `ringZoneSep_setPend_iff`, `ringZoneSep_zeroBad_iff`: the filter changes no
  extent, so `RingZoneSep` of the filtered pre-birth state is `RingZoneSep` of the unfiltered one
  (`not_ringZoneSep_filtered_sel`). The nested case does NOT behave differently on the filtered run.
* Non-vacuity: `toy_not_ringZoneSep` (the hypotheses of the refutation are met by `QPFRowPend.toyZ`),
  `ringZoneSep_nil` (`RingZoneSep` itself is satisfiable).
* Repair form (PROPOSAL, labelled; not a restatement of `RingZoneSep`): `RingZoneSepHull` and
  `ringZoneSep_of_hull`: a ring-guard hull containing every extent that meets the ring guard and disjoint
  from the tested guards and the changed sites gives `RingZoneSep`. In the nested case no such hull exists
  (`not_hull_nested`).

What is NOT shown in Lean: that an actual run reaches the hypotheses (an admissible history with a tested
birth whose guard lies in a later ring guard, plus one selected ordinary record at the ring's clock whose base
meets the tested guard). See `QP_D8_log.md` §1.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QPD8

variable {L : ℕ}

/-- The extent of a pending record, in sites. -/
abbrev ext (Z : GState L) (q : Z.st.pend.idx) : Finset (Fin L) :=
  Z.st.part.phys (Z.st.pend.entry q).base

/-! ## 1. Record level -/

/-- **One pending record whose extent meets a ring guard and a tested guard refutes `RingZoneSep`.** -/
theorem not_ringZoneSep_of_meets {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR GT : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (q : Z.st.pend.idx)
    (hqR : ¬ Disjoint (ext Z q) GR) (hqT : ¬ Disjoint (ext Z q) GT) :
    ¬ QCRouteC.RingZoneSep Z ringG testedG changed := fun h =>
  hqT ((h q ⟨GR, hR, hqR⟩).1 GT hT)

/-- **The same with the changed sites in place of the tested guard.** -/
theorem not_ringZoneSep_of_meets_changed {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR : Finset (Fin L)} (hR : GR ∈ ringG) (q : Z.st.pend.idx)
    (hqR : ¬ Disjoint (ext Z q) GR) (hqC : ¬ Disjoint (ext Z q) changed) :
    ¬ QCRouteC.RingZoneSep Z ringG testedG changed := fun h =>
  hqC (h q ⟨GR, hR, hqR⟩).2

/-- **A common part `A` of a ring guard and a tested guard, met by one pending extent, refutes it.** -/
theorem not_ringZoneSep_of_common {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR GT A : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hAR : A ⊆ GR)
    (hAT : A ⊆ GT) (q : Z.st.pend.idx) (hq : ¬ Disjoint (ext Z q) A) :
    ¬ QCRouteC.RingZoneSep Z ringG testedG changed :=
  not_ringZoneSep_of_meets hR hT q (fun h => hq (h.mono_right hAR)) (fun h => hq (h.mono_right hAT))

/-- **The nested configuration**: a tested guard inside a ring guard, one pending extent meeting the tested
guard. -/
theorem not_ringZoneSep_nested {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR GT : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hsub : GT ⊆ GR)
    (q : Z.st.pend.idx) (hq : ¬ Disjoint (ext Z q) GT) :
    ¬ QCRouteC.RingZoneSep Z ringG testedG changed :=
  not_ringZoneSep_of_common hR hT hsub subset_rfl q hq

/-- **The nested configuration at the changed sites** (a ring guard over the core's block, the deep
regime): one pending extent meeting the changed sites. -/
theorem not_ringZoneSep_nested_changed {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR : Finset (Fin L)} (hR : GR ∈ ringG) (hsub : changed ⊆ GR) (q : Z.st.pend.idx)
    (hq : ¬ Disjoint (ext Z q) changed) :
    ¬ QCRouteC.RingZoneSep Z ringG testedG changed :=
  not_ringZoneSep_of_meets_changed hR q (fun h => hq (h.mono_right hsub)) hq

/-- **What `RingZoneSep` says in the nested configuration**: no pending record meets the inner tested
guard at all. -/
theorem ringZoneSep_nested_imp {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR GT : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hsub : GT ⊆ GR)
    (h : QCRouteC.RingZoneSep Z ringG testedG changed) (q : Z.st.pend.idx) :
    Disjoint (ext Z q) GT := by
  by_contra hq
  exact not_ringZoneSep_nested hR hT hsub q hq h

/-- `RingZoneSep` is satisfiable: with no ring guard it holds. -/
theorem ringZoneSep_nil (Z : GState L) (testedG : List (Finset (Fin L))) (changed : Finset (Fin L)) :
    QCRouteC.RingZoneSep Z [] testedG changed := by
  rintro q ⟨G, hG, -⟩
  exact absurd hG List.not_mem_nil

/-! ## 2. The filter of option (e) changes no extent -/

/-- **Replacing pending operators does not change `RingZoneSep`.** -/
theorem ringZoneSep_setPend_iff (Z : GState L) (A : Z.st.pend.idx → Op L)
    (ringG testedG : List (Finset (Fin L))) (changed : Finset (Fin L)) :
    QCRouteC.RingZoneSep (QPFRowRing.setPend Z A) ringG testedG changed ↔
      QCRouteC.RingZoneSep Z ringG testedG changed := Iff.rfl

/-- **The ghost filter `zeroBad` does not change `RingZoneSep`.** -/
theorem ringZoneSep_zeroBad_iff (P : PX.Params) (bs : List QUO2aRun.Trip) (Z : GState L)
    (ringG testedG : List (Finset (Fin L))) (changed : Finset (Fin L)) :
    QCRouteC.RingZoneSep (QPFRowRing.zeroBad P bs Z) ringG testedG changed ↔
      QCRouteC.RingZoneSep Z ringG testedG changed := Iff.rfl

/-! ## 3. The pending stock of a completed pass -/

section Pass
variable (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)

/-- The pass keeps the partition. -/
theorem part_cpassC : (FC.cpassC P Y π lng).st.part = Y.st.part := rfl

/-- **An old pending record survives the pass with the same extent.** -/
theorem pend_old_cpassC (q : Y.st.pend.idx) :
    ∃ q' : (FC.cpassC P Y π lng).st.pend.idx, ext (FC.cpassC P Y π lng) q' = ext Y q :=
  ⟨Sum.inl (Sum.inl q), rfl⟩

/-- **Every selected ordinary record leaves a pending residual record** with extent `phys (Weak.base i)`,
whatever the value of the residual (zero included). -/
theorem pend_res_cpassC (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) :
    ∃ q' : (FC.cpassC P Y π lng).st.pend.idx,
      ext (FC.cpassC P Y π lng) q' = Y.st.part.phys (Weak.base Y.st i) :=
  ⟨Sum.inl (Sum.inr (Sum.inl ⟨i, hi⟩)), rfl⟩

/-- **A one-shell `Q`-word**: a pending record `q` and an accumulated shell term `t` whose booking meets
`base q` give a pending record with extent `phys (base q ∪ tBook t)`. -/
theorem pend_qword_cpassC (q : Y.st.pend.idx) (t : FC.AccIx P Y.st π lng)
    (ht : (Weak.tBook Y.st t.1.1 t.1.2 ∩ (Y.st.pend.entry q).base).Nonempty) :
    ∃ q' : (FC.cpassC P Y π lng).st.pend.idx,
      ext (FC.cpassC P Y π lng) q' =
        Y.st.part.phys ((Y.st.pend.entry q).base ∪ Weak.tBook Y.st t.1.1 t.1.2) := by
  have hret : FC.RetK P Y.st π lng (Y.st.pend.entry q).base (fun _ : Fin 1 => t) := by
    intro i
    have hf : (Finset.univ.filter fun j : Fin 1 => j < i) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact le_of_eq (Subsingleton.elim i j)
    rw [hf, Finset.biUnion_empty, Finset.union_empty]
    exact ht
  let w : FC.QWord P Y.st π lng := ⟨1, ⟨(q, fun _ => t), le_rfl, hret⟩⟩
  refine ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inr w))), ?_⟩
  show Y.st.part.phys (FC.qExt P Y.st π lng w) = _
  unfold FC.qExt FC.qShellBook
  congr 2
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩

/-- **Refutation at the post-pass state from an old pending record.** -/
theorem not_ringZoneSep_cpassC_old {ringG testedG : List (Finset (Fin L))}
    {changed GR GT A : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hAR : A ⊆ GR)
    (hAT : A ⊆ GT) (q : Y.st.pend.idx) (hq : ¬ Disjoint (ext Y q) A) :
    ¬ QCRouteC.RingZoneSep (FC.cpassC P Y π lng) ringG testedG changed := by
  obtain ⟨q', hq'⟩ := pend_old_cpassC P Y π lng q
  exact not_ringZoneSep_of_common hR hT hAR hAT q' (by rw [hq']; exact hq)

/-- **Refutation at the post-pass state from ONE selected ordinary record** whose base meets a common part of
a ring guard and a tested guard (nested configuration: `A = GT ⊆ GR`). -/
theorem not_ringZoneSep_cpassC_sel {ringG testedG : List (Finset (Fin L))}
    {changed GR GT A : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hAR : A ⊆ GR)
    (hAT : A ⊆ GT) (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st)
    (hb : ¬ Disjoint (Y.st.part.phys (Weak.base Y.st i)) A) :
    ¬ QCRouteC.RingZoneSep (FC.cpassC P Y π lng) ringG testedG changed := by
  obtain ⟨q', hq'⟩ := pend_res_cpassC P Y π lng i hi
  exact not_ringZoneSep_of_common hR hT hAR hAT q' (by rw [hq']; exact hb)

/-- **Refutation with NO nesting**: an old pending record whose extent meets a ring guard, and one
accumulated shell term, booked on a cell of that record's base, whose booking reaches a tested guard. -/
theorem not_ringZoneSep_cpassC_qword {ringG testedG : List (Finset (Fin L))}
    {changed GR GT : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (q : Y.st.pend.idx)
    (t : FC.AccIx P Y.st π lng)
    (ht : (Weak.tBook Y.st t.1.1 t.1.2 ∩ (Y.st.pend.entry q).base).Nonempty)
    (hqR : ¬ Disjoint (ext Y q) GR)
    (htT : ¬ Disjoint (Y.st.part.phys (Weak.tBook Y.st t.1.1 t.1.2)) GT) :
    ¬ QCRouteC.RingZoneSep (FC.cpassC P Y π lng) ringG testedG changed := by
  obtain ⟨q', hq'⟩ := pend_qword_cpassC P Y π lng q t ht
  refine not_ringZoneSep_of_meets hR hT q' ?_ ?_
  · rw [hq', PX.Partition.phys_union]
    exact fun h => hqR (Finset.disjoint_union_left.1 h).1
  · rw [hq', PX.Partition.phys_union]
    exact fun h => htT (Finset.disjoint_union_left.1 h).2

end Pass

/-! ## 4. The pre-birth state of the completed run, filtered or not -/

/-- **At the pre-birth state `FC.wPassC par W x` of the completed run**: one selected ordinary record of
`x`'s state whose base meets a common part of a ring guard and a tested guard refutes `RingZoneSep`. -/
theorem not_ringZoneSep_wPassC_sel (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    {ringG testedG : List (Finset (Fin L))} {changed GR GT A : Finset (Fin L)} (hR : GR ∈ ringG)
    (hT : GT ∈ testedG) (hAR : A ⊆ GR) (hAT : A ⊆ GT) (i : x.Y.st.ord.idx)
    (hi : i ∈ Weak.sel W.P x.Y.st) (hb : ¬ Disjoint (x.Y.st.part.phys (Weak.base x.Y.st i)) A) :
    ¬ QCRouteC.RingZoneSep (FC.wPassC par W x) ringG testedG changed :=
  not_ringZoneSep_cpassC_sel W.P x.Y _ _ hR hT hAR hAT i hi hb

/-- **The same on the filtered (ghost-free) copy**: the pre-birth state of `QPFRowRing.wStepF` with the
filter `zeroBad` at any births `bs`. -/
theorem not_ringZoneSep_filtered_sel (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    (bs : List QUO2aRun.Trip) {ringG testedG : List (Finset (Fin L))} {changed GR GT A : Finset (Fin L)}
    (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hAR : A ⊆ GR) (hAT : A ⊆ GT) (i : x.Y.st.ord.idx)
    (hi : i ∈ Weak.sel W.P x.Y.st) (hb : ¬ Disjoint (x.Y.st.part.phys (Weak.base x.Y.st i)) A) :
    ¬ QCRouteC.RingZoneSep (QPFRowRing.zeroBad W.P bs (FC.wPassC par W x)) ringG testedG changed :=
  fun h => not_ringZoneSep_wPassC_sel par W x hR hT hAR hAT i hi hb
    ((ringZoneSep_zeroBad_iff W.P bs _ ringG testedG changed).1 h)

/-! ## 5. Non-vacuity -/

/-- The extent of the toy record of `QPFRowPend.toyZ` is the whole one-site volume. -/
theorem toy_ext : ext QPFRowPend.toyZ () = Finset.univ := by
  ext i
  simp [ext, QPFRowPend.toyZ, QPFRowPend.part1, PX.Partition.phys, PX.Partition.cell]

/-- **The refutation's hypotheses are met** (toy state: one pending record, ring guard = tested guard =
the volume). -/
theorem toy_not_ringZoneSep :
    ¬ QCRouteC.RingZoneSep QPFRowPend.toyZ [Finset.univ] [Finset.univ] ∅ :=
  not_ringZoneSep_nested (List.mem_singleton_self _) (List.mem_singleton_self _) subset_rfl ()
    (by rw [toy_ext]; simp)

/-! ## 6. Repair form (PROPOSAL, not a restatement) -/

/-- **(Proposal)** A hull for the ring guards: every pending extent that meets a ring guard lies in the hull
`H G` of that guard, and every hull is disjoint from the tested guards and the changed sites. A
separation condition with a margin (the hull is the guard enlarged by the largest extent that meets it). -/
def RingZoneSepHull (Z : GState L) (ringG testedG : List (Finset (Fin L))) (changed : Finset (Fin L))
    (H : Finset (Fin L) → Finset (Fin L)) : Prop :=
  (∀ q : Z.st.pend.idx, ∀ G ∈ ringG, ¬ Disjoint (ext Z q) G → ext Z q ⊆ H G) ∧
    ∀ G ∈ ringG, (∀ G' ∈ testedG, Disjoint (H G) G') ∧ Disjoint (H G) changed

theorem ringZoneSep_of_hull {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed : Finset (Fin L)} {H : Finset (Fin L) → Finset (Fin L)}
    (h : RingZoneSepHull Z ringG testedG changed H) :
    QCRouteC.RingZoneSep Z ringG testedG changed := by
  rintro q ⟨G, hG, hm⟩
  have hsub := h.1 q G hG hm
  exact ⟨fun G' hG' => (h.2 G hG).1 G' hG' |>.mono_left hsub, (h.2 G hG).2.mono_left hsub⟩

/-- **In the nested configuration no hull exists** once one pending extent meets the inner guard. -/
theorem not_hull_nested {Z : GState L} {ringG testedG : List (Finset (Fin L))}
    {changed GR GT : Finset (Fin L)} (hR : GR ∈ ringG) (hT : GT ∈ testedG) (hsub : GT ⊆ GR)
    (q : Z.st.pend.idx) (hq : ¬ Disjoint (ext Z q) GT) (H : Finset (Fin L) → Finset (Fin L)) :
    ¬ RingZoneSepHull Z ringG testedG changed H := fun h =>
  not_ringZoneSep_nested hR hT hsub q hq (ringZoneSep_of_hull h)

/-- The hull form is satisfiable (no ring guard). -/
theorem ringZoneSepHull_nil (Z : GState L) (testedG : List (Finset (Fin L))) (changed : Finset (Fin L)) :
    RingZoneSepHull Z [] testedG changed id :=
  ⟨fun _ _ hG => absurd hG List.not_mem_nil, fun _ hG => absurd hG List.not_mem_nil⟩

end QPD8
