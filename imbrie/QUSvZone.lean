import imbrie.I1OpStep
import imbrie.I1MPass
import imbrie.I1VFrame
import imbrie.QUDRSupp
import imbrie.QULbSep

/-! # QUSvZone · the collar-tolerant (zone-relative) support invariant and the strong step in zone form

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSv`. Log: `imbrie/QU_SV_log.md`.

`QUSur.OpInLoc` ("every atom assigned to a birth acts inside the clip of its guard") is probably false at
ring births of clocks `≥ 1` (S1 of `QU_SUP_log.md`). Then the birth matrix of such a ring birth leaves its
new cell, its rotation and table leave the cell, and every item that the rotation conjugates acquires
support off its booking: the GLOBAL support fields (`SInv`, `TabSupp`, `AtomSupp`, (BL)) fail on the row.
The defect lives near the collar. This file states and carries the zone-relative form:

* `ZInv Z X` (**the zone invariant**): every ordinary record, pending record and atom of `X` acts inside its
  nominal support (physical booking; base for pending records) plus the sites outside the zone `Z`, and
  EXACTLY inside its nominal support when that lies in `Z`; `ZInv.of_exact` (exact supports give it at
  every zone: the start), `ZInv.anti`;
* `conj_gates_suppF` (conjugation by a product of gates, each with SOME support inside `S` or off `S`),
  `GateDich` (the rotation of every new cell is supported on that cell, which lies in `Z'`, or outside
  `Z'`), `conj_Tall_suppZ`, **`zinv_step`** (the strong step maps `ZInv Z` to `ZInv Z'`, `Z' ⊆ Z`, given
  `GateDich` at `Z'` and the corresponding dichotomy of the tables' sums `A_τ`);
* `asgA_some`, `asgQ_some`, `atab_suppG`, `birthOp_suppG`;
* `GuardSepZ` (QULb's `GuardSepR` WITHOUT its global supports `aop`, `pop`: the booking clauses `asg` at
  births whose guard lies in the value box `V`, `out` at every birth, guards of one clock equal or
  disjoint, `B ⊆ S`), `zoneStep V bs` (`V` minus the guards that leave `V`), **`gateDich_of`**,
  **`atabDich_of`**, **`zinv_step_box`**: the step maps `ZInv Z` (post-pass state, `V ⊆ Z`) to
  `ZInv (zoneStep V bs)`, given `GuardSepZ` at `V` and the new cells being the guards. No `opIn`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSv

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1MPass I1VFrame

variable {L : ℕ}

/-! ## 1. The zone invariant -/

/-- **The zone-relative support invariant of a state** (zone `Z`): every ordinary record, pending record
and atom acts inside its nominal support (its physical booking; the physical base for a pending record)
plus the sites OUTSIDE `Z`, and exactly inside its nominal support when that support lies in `Z`. At
`Z = univ` this is the exact invariant (supports of `SInv` and `TabSupp`, i.e. `AtomSupp`). -/
structure ZInv (Z : Finset (Fin L)) (X : State L) : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book ∪ Zᶜ) (X.ord.entry i).op
  ordIn : ∀ i, X.part.phys (X.ord.entry i).book ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op
  pend : ∀ q, MFI.SupportedOn (X.part.phys (X.pend.entry q).base ∪ Zᶜ) (X.pend.entry q).op
  pendIn : ∀ q, X.part.phys (X.pend.entry q).base ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op
  atom : ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book ∪ Zᶜ) (X.atom j).op
  atomIn : ∀ j, X.part.phys (X.atom j).book ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op

/-- **Exact supports give the zone invariant at every zone** (T7's `SInv` and `TabSupp`: e.g. the
support start `GF.StartS` of the local start, `QUSup.startS_fstartY_any`). -/
theorem ZInv.of_exact {X : State L} (h : SInv X) (ht : QUDRSupp.TabSupp X) (Z : Finset (Fin L)) :
    ZInv Z X := by
  have ha := QUDRSupp.atomSupp_of h ht
  exact ⟨fun i => (h.ord i).1.mono subset_union_left, fun i _ => (h.ord i).1,
    fun q => (h.pend q).1.mono subset_union_left, fun q _ => (h.pend q).1,
    fun j => (ha j).mono subset_union_left, fun j _ => ha j⟩

/-- **The zone invariant is weaker for a smaller zone.** -/
theorem ZInv.anti {Z Z' : Finset (Fin L)} {X : State L} (h : ZInv Z X) (hZ : Z' ⊆ Z) : ZInv Z' X := by
  have hc : Zᶜ ⊆ Z'ᶜ := Finset.compl_subset_compl.2 hZ
  exact ⟨fun i => (h.ord i).mono (Finset.union_subset_union subset_rfl hc),
    fun i hi => h.ordIn i (hi.trans hZ),
    fun q => (h.pend q).mono (Finset.union_subset_union subset_rfl hc),
    fun q hq => h.pendIn q (hq.trans hZ),
    fun j => (h.atom j).mono (Finset.union_subset_union subset_rfl hc),
    fun j hj => h.atomIn j (hj.trans hZ)⟩

/-- **At the zone `univ` the zone invariant gives the exact atom supports** (`QUT1Ref.AtomSupp`). -/
theorem ZInv.atomSupp_univ {X : State L} (h : ZInv Finset.univ X) : QUT1Ref.AtomSupp X :=
  fun j => h.atomIn j (Finset.subset_univ _)

/-! ## 2. Conjugation by the rotations of a step, in zone form -/

/-- **Conjugation by a product of gates keeps a support `S`** when every gate has SOME support set lying
inside `S` or disjoint from `S` (`I1MStep.conj_gates_supp` with the sets chosen per gate). -/
theorem conj_gates_suppF (S : Finset (Fin L)) {F : Op L} (hF : MFI.SupportedOn S F) :
    ∀ xs : List (BHComponents.Component L),
      (∀ x ∈ xs, ∃ X : Finset (Fin L), MFI.SupportedOn X (x.2 : Op L) ∧ (X ⊆ S ∨ Disjoint X S)) →
      MFI.SupportedOn S ((BHComponents.gates xs : Op L) * F * star (BHComponents.gates xs : Op L))
  | [], _ => by
    simpa [BHComponents.gates] using hF
  | x :: xs, hs => by
    have ih := conj_gates_suppF S hF xs (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have eq : (BHComponents.gates (x :: xs) : Op L) =
        (x.2 : Op L) * (BHComponents.gates xs : Op L) := by
      simp [BHComponents.gates]
    have e2 : (BHComponents.gates (x :: xs) : Op L) * F * star (BHComponents.gates (x :: xs) : Op L) =
        (x.2 : Op L) * ((BHComponents.gates xs : Op L) * F * star (BHComponents.gates xs : Op L)) *
          star (x.2 : Op L) := by
      rw [eq, star_mul]
      simp only [Matrix.mul_assoc]
    rw [e2]
    obtain ⟨X, hX, hc⟩ := hs x List.mem_cons_self
    rcases hc with hsub | hdis
    · exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' (hX.mono hsub) ih)
        (IntervalAverage.SupportedOn.star' (hX.mono hsub))
    · have hcomm := BoundedMBL.commute_supported_disjoint hX ih hdis
      rw [hcomm.eq, Matrix.mul_assoc, x.2.property.2, Matrix.mul_one]
      exact ih

section Step
variable (P : PX.Params) (D : Diag L) (Zs : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- **The gate dichotomy of a step relative to a zone `Z'`**: the rotation `T_{c'}` of every new cell
is supported on that cell, which lies in `Z'` ("deep" cell), or it is supported outside `Z'`. -/
def GateDich (Z' : Finset (Fin L)) : Prop :=
  ∀ c' : Fin (sPart L R').n,
    (MFI.SupportedOn ((sPart L R').cell c') ((stepData P D Zs R' bs).T c' : Op L) ∧
      (sPart L R').cell c' ⊆ Z') ∨
    MFI.SupportedOn Z'ᶜ ((stepData P D Zs R' bs).T c' : Op L)

/-- **Conjugation by the rotation `T` of the step, zone form**: an operator supported on the sites of
new cells `K` plus the outside of `Z'` stays so. -/
theorem conj_Tall_suppZ {Z' : Finset (Fin L)} (hG : GateDich P D Zs R' bs Z')
    (K : Finset (Fin (sPart L R').n)) {F : Op L}
    (hF : MFI.SupportedOn ((sPart L R').phys K ∪ Z'ᶜ) F) :
    MFI.SupportedOn ((sPart L R').phys K ∪ Z'ᶜ)
      (((stepData P D Zs R' bs).Tall : Op L) * F * star ((stepData P D Zs R' bs).Tall : Op L)) := by
  unfold StrongData.Tall
  refine conj_gates_suppF _ hF _ fun x hx => ?_
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
  rcases hG c' with ⟨hT, hZ⟩ | hT
  · refine ⟨_, hT, ?_⟩
    by_cases hc : c' ∈ K
    · exact Or.inl (((sPart L R').cell_subset_phys hc).trans subset_union_left)
    · refine Or.inr (Finset.disjoint_union_right.2 ⟨I1MPass.disj_cell_phys _ hc, ?_⟩)
      exact Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy') (hZ hy)
  · exact ⟨_, hT, Or.inl subset_union_right⟩

/-- **Conjugation by `T`, exact form inside the zone**: an operator supported on the sites of new cells
`K` lying in `Z'` stays supported there. -/
theorem conj_Tall_suppIn {Z' : Finset (Fin L)} (hG : GateDich P D Zs R' bs Z')
    (K : Finset (Fin (sPart L R').n)) (hK : (sPart L R').phys K ⊆ Z') {F : Op L}
    (hF : MFI.SupportedOn ((sPart L R').phys K) F) :
    MFI.SupportedOn ((sPart L R').phys K)
      (((stepData P D Zs R' bs).Tall : Op L) * F * star ((stepData P D Zs R' bs).Tall : Op L)) := by
  unfold StrongData.Tall
  refine conj_gates_suppF _ hF _ fun x hx => ?_
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
  rcases hG c' with ⟨hT, -⟩ | hT
  · refine ⟨_, hT, ?_⟩
    by_cases hc : c' ∈ K
    · exact Or.inl ((sPart L R').cell_subset_phys hc)
    · exact Or.inr (I1MPass.disj_cell_phys _ hc)
  · exact ⟨_, hT, Or.inr (Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy) (hK hy'))⟩

/-- **The strong step keeps the zone invariant**, the zone shrinking from `Z` to `Z' ⊆ Z`, given the
gate dichotomy at `Z'` and the same dichotomy for the sums `A_τ` of the new tables (on the new cell,
lying in `Z'`, or outside `Z'` for a birth whose new cell leaves `Z'`). Records and pending records are
conjugated by `T` and rebooked; unassigned atoms keep their operator and are rebooked; a new table
`T A_τ T*` is booked on its new cell (as in `I1MStep.sinv_step`, `QUDRSupp.tabSupp_step`). Neither (BL)
nor (BS) nor the coarsening is used. -/
theorem zinv_step {Z Z' : Finset (Fin L)} (h : ZInv Z Zs.st) (hZ : Z' ⊆ Z)
    (hG : GateDich P D Zs R' bs Z')
    (hA : ∀ τ : (stepData P D Zs R' bs).tIdx,
      (MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Zs R' bs).Atab τ) ∧
        (sPart L R').cell (sCell R' bs τ) ⊆ Z') ∨
      (MFI.SupportedOn Z'ᶜ ((stepData P D Zs R' bs).Atab τ) ∧
        ¬ (sPart L R').cell (sCell R' bs τ) ⊆ Z')) :
    ZInv Z' (stepData P D Zs R' bs).out.st := by
  have hc : Zᶜ ⊆ Z'ᶜ := Finset.compl_subset_compl.2 hZ
  have hsub : ∀ K : Finset (Fin Zs.st.part.n),
      Zs.st.part.phys K ⊆ (sPart L R').phys (Zs.st.part.rebook (sPart L R') K) :=
    fun K => Zs.st.part.phys_subset_rebook _ K
  have hTab : ∀ τ : (stepData P D Zs R' bs).tIdx,
      MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ} ∪ Z'ᶜ) ((stepData P D Zs R' bs).Atab τ) := by
    intro τ
    rw [Partition.phys_singleton]
    rcases hA τ with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1.mono subset_union_left
    · exact h1.mono subset_union_right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | q)
    · exact conj_Tall_suppZ P D Zs R' bs hG _
        ((h.ord i).mono (Finset.union_subset_union (hsub _) hc))
    · exact conj_Tall_suppZ P D Zs R' bs hG _
        ((h.pend q.1).mono (Finset.union_subset_union (hsub _) hc))
  · rintro (i | q) hi
    · exact conj_Tall_suppIn P D Zs R' bs hG _ hi
        ((h.ordIn i ((hsub _).trans (hi.trans hZ))).mono (hsub _))
    · exact conj_Tall_suppIn P D Zs R' bs hG _ hi
        ((h.pendIn q.1 ((hsub _).trans (hi.trans hZ))).mono (hsub _))
  · intro q
    exact conj_Tall_suppZ P D Zs R' bs hG _
      ((h.pend q.1).mono (Finset.union_subset_union (hsub _) hc))
  · intro q hq
    exact conj_Tall_suppIn P D Zs R' bs hG _ hq
      ((h.pendIn q.1 ((hsub _).trans (hq.trans hZ))).mono (hsub _))
  · rintro (j | τ)
    · exact (h.atom j.1).mono (Finset.union_subset_union (hsub _) hc)
    · exact conj_Tall_suppZ P D Zs R' bs hG {sCell R' bs τ} (hTab τ)
  · rintro (j | τ) hj
    · exact (h.atomIn j.1 ((hsub _).trans (hj.trans hZ))).mono (hsub _)
    · rcases hA τ with ⟨h1, -⟩ | ⟨-, h2⟩
      · refine conj_Tall_suppIn P D Zs R' bs hG {sCell R' bs τ} hj ?_
        rw [Partition.phys_singleton]
        exact h1
      · exact absurd (by rw [← Partition.phys_singleton]; exact hj) h2

/-! ## 3. The birth matrix and the tables' sums from the assigned items -/

/-- An item counted in `A_τ` (`asgA j = some τ`) is assignable to `τ` (no uniqueness needed). -/
theorem asgA_some {τ : (stepData P D Zs R' bs).tIdx} {j : Zs.st.aIdx}
    (h : (stepData P D Zs R' bs).asgA j = some τ) : AsgAtom Zs (tB τ) j := by
  change (if h : ∃ τ' : TIx L bs, AsgAtom Zs (tB τ') j then some (Classical.choose h) else none) =
    some τ at h
  split_ifs at h with hex
  have h1 := Classical.choose_spec hex
  have h' : Classical.choose hex = τ := Option.some.inj h
  subst h'
  exact h1

/-- A pending record counted in `A_τ` is assignable to `τ`. -/
theorem asgQ_some {τ : (stepData P D Zs R' bs).tIdx} {q : Zs.st.pend.idx}
    (h : (stepData P D Zs R' bs).asgQ q = some τ) : AsgPend P Zs (tC τ) q := by
  change (if h : ∃ τ' : TIx L bs, AsgPend P Zs (tC τ') q then some (Classical.choose h) else none) =
    some τ at h
  split_ifs at h with hex
  have h1 := Classical.choose_spec hex
  have h' : Classical.choose hex = τ := Option.some.inj h
  subst h'
  exact h1

/-- **`A_τ` is supported on any set carrying every item assignable to `τ`.** -/
theorem atab_suppG {τ : (stepData P D Zs R' bs).tIdx} {G : Finset (Fin L)}
    (ha : ∀ j, AsgAtom Zs (tB τ) j → MFI.SupportedOn G (Zs.st.atom j).op)
    (hq : ∀ q, AsgPend P Zs (tC τ) q → MFI.SupportedOn G (Zs.st.pend.entry q).op) :
    MFI.SupportedOn G ((stepData P D Zs R' bs).Atab τ) := by
  unfold StrongData.Atab
  refine QPRLV2.supp_add' (QPRLV2.supp_sum' _ fun j hj =>
    ha j (asgA_some P D Zs R' bs (Finset.mem_filter.1 hj).2)) (QPRLV2.supp_tsum' fun q => ?_)
  split_ifs with hq'
  · exact hq q (asgQ_some P D Zs R' bs hq')
  · exact QPRLV2.supp_zero' _

end Step

/-- **The birth matrix is supported on any set carrying every item assignable to the birth.** -/
theorem birthOp_suppG (P : PX.Params) (Zs : GState L) {C B : PP.Iv} {G : Finset (Fin L)}
    (ha : ∀ j, AsgAtom Zs B j → MFI.SupportedOn G (Zs.st.atom j).op)
    (hq : ∀ q, AsgPend P Zs C q → MFI.SupportedOn G (Zs.st.pend.entry q).op) :
    MFI.SupportedOn G (birthOp P Zs C B) := by
  unfold birthOp
  refine QPRLV2.supp_add' (QPRLV2.supp_sum' _ fun j hj => ha j (Finset.mem_filter.1 hj).2)
    (QPRLV2.supp_tsum' fun q => ?_)
  split_ifs with hq'
  · exact hq q hq'
  · exact QPRLV2.supp_zero' _

/-! ## 4. The booking clauses at a value box and the zone after the step -/

/-- **QULb's `GuardSepR` without its global supports** (`aop`, `pop` dropped; `cellInj` not needed): at
a birth whose guard lies in the value box `V` the assigned items lie in the guard (`asg`); at every birth
they lie in the guard plus the outside of `V` (`out`); the guards of one clock are equal or disjoint;
`B ⊆ S`. These are BOOKING (metadata) clauses: S1 of `QU_SUP_log.md` violates `asg` only at births whose
guard leaves `V`, where it is not asked. -/
structure GuardSepZ (P : PX.Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (V : Finset (Fin L)) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2 ∪ Vᶜ) Z c.1 c.2.1
  sep : ∀ τ τ' : TIx L bs, τ ≠ τ' →
    Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ'))
  BS : ∀ c ∈ bs, c.2.1.Sub c.2.2

/-- `GuardSepZ` from QULb's `GuardSepR` (its `asg`, `out`) and T5's register clause `ClockH` (guards of a
clock disjoint, `B ⊆ S`; on the local run `QUGCdReg.reg_runLD`). -/
theorem GuardSepZ.of_R {P : PX.Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : FH.CC}
    {V : Finset (Fin L)} (gs : QULb.GuardSepR P Z bs x V) {F : PP.Reg} (hR : I1TStep.ClockH F bs) :
    GuardSepZ P Z bs V :=
  ⟨gs.asg, gs.out, fun _ _ hne => I1TStep.disj_S hR hne, hR.BS⟩

/-- **The zone after the step**: the sites of the value box `V` that lie in the guard of no birth
(with `B` meeting `Λ`) whose guard leaves `V`. -/
def zoneStep (V : Finset (Fin L)) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Finset (Fin L) :=
  V.filter fun y => ∀ τ : TIx L bs, y ∈ clip L (I1VCompose.tS τ) → clip L (I1VCompose.tS τ) ⊆ V

theorem mem_zoneStep {V : Finset (Fin L)} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {y : Fin L} :
    y ∈ zoneStep V bs ↔
      y ∈ V ∧ ∀ τ : TIx L bs, y ∈ clip L (I1VCompose.tS τ) → clip L (I1VCompose.tS τ) ⊆ V := by
  unfold zoneStep
  rw [Finset.mem_filter]

theorem zoneStep_sub (V : Finset (Fin L)) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : zoneStep V bs ⊆ V :=
  fun _ hy => (mem_zoneStep.1 hy).1

/-- A guard inside `V` lies in the zone after the step (guards of one clock disjoint). -/
theorem guard_sub_zoneStep {V : Finset (Fin L)} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (sep : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ')))
    (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    clip L (I1VCompose.tS τ) ⊆ zoneStep V bs := by
  intro y hy
  refine mem_zoneStep.2 ⟨hV hy, fun τ' hy' => ?_⟩
  by_cases he : τ = τ'
  · rw [← he]
    exact hV
  · exact absurd hy' (Finset.disjoint_left.1 (sep τ τ' he) hy)

/-- A guard leaving `V` lies outside the zone after the step. -/
theorem guard_sub_compl_zoneStep {V : Finset (Fin L)} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (τ : TIx L bs) (hV : ¬ clip L (I1VCompose.tS τ) ⊆ V) :
    clip L (I1VCompose.tS τ) ⊆ (zoneStep V bs)ᶜ := fun _ hy =>
  Finset.mem_compl.2 fun hz => hV ((mem_zoneStep.1 hz).2 τ hy)

section Box
variable (P : PX.Params) (D : Diag L) (Zs : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- **The assigned items of a birth, from the zone invariant and the booking clauses**: at a birth whose
guard lies in `V ⊆ Z`, inside the guard; at any birth, inside the guard plus the outside of `V`. -/
theorem asg_items {Z V : Finset (Fin L)} (h : ZInv Z Zs.st) (hVZ : V ⊆ Z) {G : Finset (Fin L)}
    {C B : PP.Iv} (hG : QPGLoc.AsgIn P G Zs C B) (hGV : G ⊆ V ∨ Vᶜ ⊆ G) :
    (∀ j, AsgAtom Zs B j → MFI.SupportedOn G (Zs.st.atom j).op) ∧
      (∀ q, AsgPend P Zs C q → MFI.SupportedOn G (Zs.st.pend.entry q).op) := by
  have hZV : Zᶜ ⊆ Vᶜ := Finset.compl_subset_compl.2 hVZ
  refine ⟨fun j hj => ?_, fun q hq => ?_⟩
  · have hb : Zs.st.part.phys (Zs.st.atom j).book ⊆ G :=
      subset_union_left.trans (hG.atom j hj)
    rcases hGV with hGV | hGV
    · exact (h.atomIn j (hb.trans (hGV.trans hVZ))).mono hb
    · exact (h.atom j).mono (Finset.union_subset hb (hZV.trans hGV))
  · by_cases h0 : (Zs.st.pend.entry q).op = 0
    · rw [h0]
      exact QPRLV2.supp_zero' _
    · have hb : Zs.st.part.phys (Zs.st.pend.entry q).base ⊆ G :=
        (I1RLDefs.base_sub_pSupp Zs q).trans (hG.pend q hq h0).1
      rcases hGV with hGV | hGV
      · exact (h.pendIn q (hb.trans (hGV.trans hVZ))).mono hb
      · exact (h.pend q).mono (Finset.union_subset hb (hZV.trans hGV))

/-- **The rotation dichotomy at the zone after the step** (`GateDich (zoneStep V bs)`), from the zone
invariant of the intermediate state at `Z ⊇ V`, the booking clauses `GuardSepZ` at `V`, and the new cell
of every birth being the clip of its guard. A birth whose guard lies in `V` has its rotation on its new
cell (exactly, as (BL)); a birth whose guard leaves `V` (a ring birth at this clock, S1 included) has its
rotation outside the zone after the step. -/
theorem gateDich_of {Z V : Finset (Fin L)} (h : ZInv Z Zs.st) (hVZ : V ⊆ Z)
    (gs : GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ)) :
    GateDich P D Zs R' bs (zoneStep V bs) := by
  intro c'
  rw [T_eq]
  split_ifs with hex
  · set τ := Classical.choose hex with hτ
    have hc' : sCell R' bs τ = c' := Classical.choose_spec hex
    have hm : bs.get τ.1 ∈ bs := List.get_mem _ _
    have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) := clip_mono (gs.BS _ hm)
    by_cases hV : clip L (I1VCompose.tS τ) ⊆ V
    · left
      have hi := asg_items P Zs h hVZ (gs.asg _ hm τ.2 hV) (Or.inl hV)
      have hK := birthOp_suppG P Zs hi.1 hi.2
      rw [← hc', hcell τ]
      exact ⟨sRot_supp P D Zs hBS hK, guard_sub_zoneStep gs.sep τ hV⟩
    · right
      have hi := asg_items P Zs h hVZ (gs.out _ hm τ.2) (Or.inr subset_union_right)
      have hout : clip L (I1VCompose.tS τ) ∪ Vᶜ ⊆ (zoneStep V bs)ᶜ :=
        Finset.union_subset (guard_sub_compl_zoneStep τ hV)
          (Finset.compl_subset_compl.2 (zoneStep_sub V bs))
      have hK := birthOp_suppG P Zs (fun j hj => (hi.1 j hj).mono hout)
        (fun q hq => (hi.2 q hq).mono hout)
      exact sRot_supp P D Zs (hBS.trans (subset_union_left.trans hout)) hK
  · right
    exact IntervalAverage.supportedOn_one _

/-- **The dichotomy of the tables' sums `A_τ` at the zone after the step** (same inputs as
`gateDich_of`). -/
theorem atabDich_of {Z V : Finset (Fin L)} (h : ZInv Z Zs.st) (hVZ : V ⊆ Z)
    (gs : GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (τ : (stepData P D Zs R' bs).tIdx) :
    (MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Zs R' bs).Atab τ) ∧
        (sPart L R').cell (sCell R' bs τ) ⊆ zoneStep V bs) ∨
      (MFI.SupportedOn (zoneStep V bs)ᶜ ((stepData P D Zs R' bs).Atab τ) ∧
        ¬ (sPart L R').cell (sCell R' bs τ) ⊆ zoneStep V bs) := by
  have hm : bs.get τ.1 ∈ bs := List.get_mem _ _
  have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) := clip_mono (gs.BS _ hm)
  rw [hcell τ]
  by_cases hV : clip L (I1VCompose.tS τ) ⊆ V
  · left
    have hi := asg_items P Zs h hVZ (gs.asg _ hm τ.2 hV) (Or.inl hV)
    exact ⟨atab_suppG P D Zs R' bs hi.1 hi.2, guard_sub_zoneStep gs.sep τ hV⟩
  · right
    have hi := asg_items P Zs h hVZ (gs.out _ hm τ.2) (Or.inr subset_union_right)
    have hgc := guard_sub_compl_zoneStep τ hV
    have hout : clip L (I1VCompose.tS τ) ∪ Vᶜ ⊆ (zoneStep V bs)ᶜ :=
      Finset.union_subset hgc (Finset.compl_subset_compl.2 (zoneStep_sub V bs))
    refine ⟨atab_suppG P D Zs R' bs (fun j hj => (hi.1 j hj).mono hout)
      (fun q hq => (hi.2 q hq).mono hout), fun hsub => ?_⟩
    obtain ⟨y, hy⟩ := τ.2
    exact (Finset.mem_compl.1 (hgc (hBS hy))) (hsub (hBS hy))

/-- **The strong step in zone form, at a value box `V`**: if the intermediate state (after the pass)
satisfies `ZInv Z` with `V ⊆ Z`, the booking clauses `GuardSepZ` hold at `V` and the new cell of every
birth is the clip of its guard, then the state after the step satisfies `ZInv (zoneStep V bs)`.
No operator clause `opIn` is asked anywhere. -/
theorem zinv_step_box {Z V : Finset (Fin L)} (h : ZInv Z Zs.st) (hVZ : V ⊆ Z)
    (gs : GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ)) :
    ZInv (zoneStep V bs) (stepData P D Zs R' bs).out.st :=
  zinv_step P D Zs R' bs h ((zoneStep_sub V bs).trans hVZ) (gateDich_of P D Zs R' bs h hVZ gs hcell)
    (atabDich_of P D Zs R' bs h hVZ gs hcell)

end Box

end QUSv
