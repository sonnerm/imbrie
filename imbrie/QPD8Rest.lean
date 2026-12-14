import imbrie.QCRouteC
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.QUCoreRest
import imbrie.QPFRowRing
import imbrie.QUSvZone

/-! # QPD8Rest · truth checks of `LaterTableItems`, `HighPosRad`, `ResidualTwoRun` (D8, tasks 2–3)

**`QCRouteC.LaterTableItems`** (verdict: true on paper on the run filtered at the core's birth, false on the
unfiltered run at a ghost; see `QP_D8_log.md` §2). Lean here:
* `not_laterTableItems`: one pending record assigned to the later table, not blind, of grade `< m`, not
  `moved`, refutes it (the form of the ghost exhibit).
* `laterTableItems_of_supp`: the reduction that separates the `opIn`-type input (each assigned pending
  operator supported on a set `S q`, e.g. its extent by (J2).pend) from the skeleton/value input (`PendFloor`:
  an assigned record whose support set meets the core's block and whose operator is nonzero has grade `≥ m`
  or is `moved`). Zero records are blind (`dd_zero`), so a record killed by the filter never counts.
* `zeroBad_op_of_bad`: on the filtered state every bad record has operator `0`.

**`QUCore.HighPosRad`** (verdict: false as typed on a domain that does not test the gaps of ring births,
paper only; true wherever the high positive read vanishes). Lean here:
* `not_radial_of_jump`, `not_highPosRad_of_jump`: the radial form forces continuity of the read along every
  radial line through a point of `D`; one jump (of any size `c > 0`) along such a line refutes `HighPosRad`
  for EVERY rate `β`.
* `highPosRad_of_const`, `highPos_eq_zero_of_blind`, `highPosRad_of_blind`, `highPosRad_of_offBlock`: the
  sound positive part: if every high positive atom of the row's state is blind on `D` (e.g. `AtomSupp` of the
  row's state, an `opIn`-type fact, and no high positive atom booked on the core's block, a skeleton fact),
  `HighPosRad` holds with any `β ≥ 0`. Non-vacuity of that hypothesis: `highPos_zero_noAtoms` (a state with no
  atom); this covers rows with no high positive atom on the core's block, NOT the general earlier core.
* Zone form (§2b, consumes D2's `QUSv.ZInv`, proves none of it): `blind_of_zone`,
  `dd_eq_zero_of_offBlock_zinv`, `unassigned_blind_zinv` (zone form of `StepOK.atoms` for non-table atoms),
  `highPosRad_of_offBlock_zinv`, `laterTableItems_of_zinv`. In each, `ZInv` at a zone containing the core's
  block replaces the global support (`AtomSupp`, (J2).pend).

**`QCRouteC.ResidualTwoRun`** (verdict: underdetermined as typed; with `d` as its docstring describes it,
false on paper: the energy column is missing). Lean here:
* `R_sub_short`: for short records, `R − R' = (goff − goff') + [Âg − Âg', D] + [Âg', D − D']`: the residual
  reads the WHOLE reference diagonal `D` on `Âg`'s support.
* `residualTwoRun_zero_iff`: at `d = 0` (equal inputs, equal earlier tested frames) the statement is
  `R = R'`; with equal `goff` and `Âg`, `residualTwoRun_zero_iff_comm`: it is `[Âg, D − D'] = 0`. So any
  motion of a reference atom on `Âg`'s support that is not among `d`'s terms refutes it.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPD8
open QPT1Price QPRLT1 ImbrieModel.SLPolar QUO2aRun I1OpStep QUCore

/-! ## 1. `LaterTableItems` -/

section Later
variable {L : ℕ}

/-- A zero operator is blind to every pair of labels. -/
theorem dd_zero (u v : Config L) : dd (0 : Op L) u v = 0 := by
  simp [dd]

/-- **The exhibit form**: one assigned, non-blind pending record of grade `< m`, not `moved`, refutes
`LaterTableItems`. -/
theorem not_laterTableItems (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) (u v : Config L) (m : ℕ)
    (moved : Z.st.pend.idx → Prop) (q : Z.st.pend.idx)
    (hq : (stepDataT P Z R' bs t).asgQ q = some τ)
    (hr : ((Z.st.pend.entry q).op u u).re ≠ ((Z.st.pend.entry q).op v v).re)
    (hg : (Z.st.pend.entry q).grade < m) (hm : ¬ moved q) :
    ¬ QCRouteC.LaterTableItems P Z R' bs t τ u v m moved := fun h =>
  (h q hq hr).elim (fun h' => absurd h' (not_le.2 hg)) hm

/-- **The reduction of `LaterTableItems`.** `hsupp` is the `opIn`-type input (support of each assigned
pending operator on a set `S q`); `hfloor` is the floor (`PendFloor`) for the assigned records whose support
set meets the block `K` off which the two labels agree and whose operator is nonzero. -/
theorem laterTableItems_of_supp (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) {u v : Config L} (m : ℕ)
    (moved : Z.st.pend.idx → Prop) {K : Finset (Fin L)} (huv : ∀ x, x ∉ K → u x = v x)
    (S : Z.st.pend.idx → Finset (Fin L))
    (hsupp : ∀ q, (stepDataT P Z R' bs t).asgQ q = some τ →
      MFI.SupportedOn (S q) (Z.st.pend.entry q).op)
    (hfloor : ∀ q, (stepDataT P Z R' bs t).asgQ q = some τ → ¬ Disjoint (S q) K →
      (Z.st.pend.entry q).op ≠ 0 → m ≤ (Z.st.pend.entry q).grade ∨ moved q) :
    QCRouteC.LaterTableItems P Z R' bs t τ u v m moved := by
  intro q hq hr
  by_cases hd : Disjoint (S q) K
  · exact absurd (QCDesc.blind_of_supported (hsupp q hq)
      fun x hx => huv x (Finset.disjoint_left.1 hd hx)) hr
  · by_cases h0 : (Z.st.pend.entry q).op = 0
    · exact absurd (by rw [h0]; rfl) hr
    · exact hfloor q hq hd h0

/-- **On the filtered state every bad record has operator `0`** (so it is blind and never counts in
`LaterTableItems`). -/
theorem zeroBad_op_of_bad (P : PX.Params) (bs : List Trip) (Z : GState L) (q : Z.st.pend.idx)
    (hq : QPFRowPend.Bad P Z bs q) : ((QPFRowRing.zeroBad P bs Z).st.pend.entry q).op = 0 :=
  QPFRowPend.op_eq_zero_of_isoAt (QPFRowRing.isoAt_zeroBad P bs Z) hq

end Later

/-! ## 2. `HighPosRad` -/

section Radial
variable {κ : Type*}

/-- **A radial two-point bound forces continuity along radial lines**: a jump of size `c > 0` at `u = 1`
along the radial line through `x ∈ D` refutes the bound for every rate `β`. -/
theorem not_radial_of_jump (S : Finset κ) [DecidablePred (· ∈ S)] (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ℝ) (β : κ → ℝ) {x : κ → ℝ} (hx : x ∈ D) {c : ℝ} (hc : 0 < c)
    (hj : ∀ δ > 0, ∃ u : ℝ, 0 < u ∧ |u - 1| < δ ∧ dil S u x ∈ D ∧ c ≤ |F (dil S u x) - F x|) :
    ¬ ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |F (dil S u x) - F x| ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| := by
  intro h
  set K := ∑ c ∈ S, β c * |x c|
  have hK : 0 < |K| + 1 := by positivity
  obtain ⟨u, hu, hu1, hux, hcu⟩ := hj (c / (|K| + 1)) (div_pos hc hK)
  have h1 := h x hx u hu hux
  have h2 : K * |u - 1| ≤ |K| * |u - 1| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
  have h3 : |K| * |u - 1| ≤ |K| * (c / (|K| + 1)) :=
    mul_le_mul_of_nonneg_left hu1.le (abs_nonneg K)
  have h4 : |K| * (c / (|K| + 1)) < c := by
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith [abs_nonneg K]
  linarith

/-- **Witness for the jump hypothesis** of `not_radial_of_jump`: a step function on one coordinate. -/
theorem jump_witness :
    ∀ δ > 0, ∃ u : ℝ, 0 < u ∧ |u - 1| < δ ∧
      dil (Finset.univ : Finset Unit) u (fun _ => (1 : ℝ)) ∈ (Set.univ : Set (Unit → ℝ)) ∧
      (1 : ℝ) ≤ |(fun y : Unit → ℝ => if y () ≤ 1 then (0 : ℝ) else 1)
          (dil (Finset.univ : Finset Unit) u (fun _ => (1 : ℝ))) -
        (fun y : Unit → ℝ => if y () ≤ 1 then (0 : ℝ) else 1) (fun _ => (1 : ℝ))| := by
  intro δ hδ
  refine ⟨1 + δ / 2, by positivity, ?_, Set.mem_univ _, ?_⟩
  · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  · have h1 : ¬ δ / 2 ≤ (0 : ℝ) := not_le.2 (by positivity)
    simp [dil, h1]

/-- **A radial bound from radial constancy.** -/
theorem radial_of_const (S : Finset κ) [DecidablePred (· ∈ S)] (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ℝ) (β : κ → ℝ) (hβ : ∀ c ∈ S, 0 ≤ β c)
    (h : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → F (dil S u x) = F x) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      |F (dil S u x) - F x| ≤ (∑ c ∈ S, β c * |x c|) * |u - 1| := by
  intro x hx u hu hux
  rw [h x hx u hu hux, sub_self, abs_zero]
  exact mul_nonneg (Finset.sum_nonneg fun c hc => mul_nonneg (hβ c hc) (abs_nonneg _))
    (abs_nonneg _)

end Radial

section HP
variable {L : ℕ}

/-- **The high positive read vanishes when every high positive atom is blind.** -/
theorem highPos_eq_zero_of_blind {X : State L} {m : ℕ} {u v : Config L}
    (h : ∀ j, HighPos X m j → dd (X.atom j).op u v = 0) : highPos X m u v = 0 :=
  Finset.sum_eq_zero fun j hj => h j (Finset.mem_filter.1 hj).2

/-- Non-vacuity of the hypothesis above: a state with no atom. -/
theorem highPos_zero_noAtoms {X : State L} (hX : IsEmpty X.aIdx) (m : ℕ) (u v : Config L) :
    highPos X m u v = 0 :=
  highPos_eq_zero_of_blind fun j _ => isEmptyElim j

/-- **Blind by support**: under `AtomSupp` (an `opIn`-type fact) an atom booked off the block `K`, with labels
agreeing off `K`, is blind. -/
theorem dd_eq_zero_of_offBlock {X : State L} (hs : QUT1Ref.AtomSupp X) {K : Finset (Fin L)}
    {u v : Config L} (huv : ∀ x, x ∉ K → u x = v x) (j : X.aIdx)
    (hd : Disjoint (X.part.phys (X.atom j).book) K) : dd (X.atom j).op u v = 0 := by
  have := QCDesc.blind_of_supported (hs j) fun x hx => huv x (Finset.disjoint_left.1 hd hx)
  simp [dd, this]

end HP

section HPR
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

/-- **One radial jump of the high positive read refutes `HighPosRad` for every rate.** -/
theorem not_highPosRad_of_jump (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    {x : coords e → ℝ} (hx : x ∈ D) {c : ℝ} (hc : 0 < c)
    (hj : ∀ δ > 0, ∃ u : ℝ, 0 < u ∧ |u - 1| < δ ∧ dil S u x ∈ D ∧
      c ≤ |highPos (runR F par' γ L e r (Rx (dil S u x)) cn (dil S u x) (jOf F.par e)).Y.st
            (m₁ (dil S u x)) (labL r.2.2.1) (labL r.2.2.2) -
          highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
            (labL r.2.2.2)|) :
    ¬ HighPosRad F par' γ L e r D S Rx cn m₁ β := fun h =>
  not_radial_of_jump S D (fun y => highPos (runR F par' γ L e r (Rx y) cn y (jOf F.par e)).Y.st
    (m₁ y) (labL r.2.2.1) (labL r.2.2.2)) β hx hc hj h

/-- **`HighPosRad` when every high positive atom of the row's state is blind on `D`** (any rate `β ≥ 0`). -/
theorem highPosRad_of_blind (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    (hβ : ∀ c ∈ S, 0 ≤ β c)
    (hb : ∀ x ∈ D, ∀ j, HighPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) j →
      dd ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1)
        (labL r.2.2.2) = 0) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β :=
  radial_of_const S D (fun y => highPos (runR F par' γ L e r (Rx y) cn y (jOf F.par e)).Y.st
    (m₁ y) (labL r.2.2.1) (labL r.2.2.2)) β hβ fun x hx u _ hux => by
      rw [highPos_eq_zero_of_blind (hb _ hux), highPos_eq_zero_of_blind (hb x hx)]

/-- **`HighPosRad` from support** (the `opIn`-type input `AtomSupp` of the row's state on `D`) and the skeleton
fact that no high positive atom is booked on the block `K` off which the two row labels agree. -/
theorem highPosRad_of_offBlock (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    (hβ : ∀ c ∈ S, 0 ≤ β c) {K : Finset (Fin L)}
    (huv : ∀ x, x ∉ K → (labL r.2.2.1 : Config L) x = labL r.2.2.2 x)
    (hs : ∀ x ∈ D, QUT1Ref.AtomSupp (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st)
    (hoff : ∀ x ∈ D, ∀ j, HighPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) j →
      Disjoint ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.part.phys
        ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.atom j).book) K) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β :=
  highPosRad_of_blind D S Rx cn m₁ β hβ fun x hx j hj =>
    dd_eq_zero_of_offBlock (hs x hx) huv j (hoff x hx j hj)

end HPR

/-! ## 2b. The zone form of the support inputs (`QUSv.ZInv`, D2's bundle): what D8 consumes -/

section Zone
variable {L : ℕ}

/-- **Blindness from a zone-relative support**: an operator supported on `B ∪ Zᶜ`, with the block `K` inside
the zone and `B` off `K`, is blind to labels that agree off `K`. -/
theorem blind_of_zone {A : Op L} {B K Zn : Finset (Fin L)} (hA : MFI.SupportedOn (B ∪ Znᶜ) A)
    (hKZ : K ⊆ Zn) (hd : Disjoint B K) {u v : Config L} (huv : ∀ x, x ∉ K → u x = v x) :
    (A u u).re = (A v v).re :=
  QCDesc.blind_of_supported hA fun x hx => huv x fun hxK => by
    rcases Finset.mem_union.1 hx with hB | hZ
    · exact Finset.disjoint_left.1 hd hB hxK
    · exact (Finset.mem_compl.1 hZ) (hKZ hxK)

/-- **`dd_eq_zero_of_offBlock` in zone form** (`ZInv Zn X` with the block inside the zone replaces
`AtomSupp X`). -/
theorem dd_eq_zero_of_offBlock_zinv {X : State L} {Zn K : Finset (Fin L)} (hz : QUSv.ZInv Zn X)
    (hKZ : K ⊆ Zn) {u v : Config L} (huv : ∀ x, x ∉ K → u x = v x) (j : X.aIdx)
    (hd : Disjoint (X.part.phys (X.atom j).book) K) : dd (X.atom j).op u v = 0 := by
  have := blind_of_zone (hz.atom j) hKZ hd huv
  simp [dd, this]

/-- **`QCRouteC.unassigned_blind` in zone form**: at a step, an unassigned non-table atom is blind to labels
that agree off the block of a birth of the step, under `ZInv` at a zone containing that block. (The zone form
of `StepOK.atoms` for non-table atoms; tables keep the clause `hold`.) -/
theorem unassigned_blind_zinv (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) {j : Z.st.aIdx} {Zn : Finset (Fin L)}
    (hz : QUSv.ZInv Zn Z.st) (hKZ : clip L (tB τ) ⊆ Zn)
    (hj : (stepDataT P Z R' bs t).asgA j = none) (hnt : ¬ (Z.st.atom j).IsTable)
    {u v : Config L} (huv : ∀ x, x ∉ clip L (tB τ) → u x = v x) :
    ((Z.st.atom j).op u u).re = ((Z.st.atom j).op v v).re := by
  have hna : ¬ ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j := by
    intro hex
    have hj' : (if h : ∃ τ' : TIx L bs, AsgAtom Z (tB τ') j then some (Classical.choose h)
        else none) = none := hj
    simp only [hex, ↓reduceDIte] at hj'
    exact absurd hj' (Option.some_ne_none _)
  have hdis : Disjoint (Z.st.part.phys (Z.st.atom j).book) (clip L (tB τ)) :=
    I1UBirth.disjoint_phys fun hc => hna ⟨τ, (I1UBirth.asgAtom_iff hnt).2 hc⟩
  exact blind_of_zone (hz.atom j) hKZ hdis huv

/-- **`highPosRad_of_offBlock` in zone form**: `ZInv` of the row's state at a zone containing the block. -/
theorem highPosRad_of_offBlock_zinv {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    (hβ : ∀ c ∈ S, 0 ≤ β c) {K : Finset (Fin L)} (Zn : (coords e → ℝ) → Finset (Fin L))
    (huv : ∀ x, x ∉ K → (labL r.2.2.1 : Config L) x = labL r.2.2.2 x)
    (hz : ∀ x ∈ D, QUSv.ZInv (Zn x) (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st)
    (hKZ : ∀ x ∈ D, K ⊆ Zn x)
    (hoff : ∀ x ∈ D, ∀ j, HighPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) j →
      Disjoint ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.part.phys
        ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.atom j).book) K) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β :=
  highPosRad_of_blind D S Rx cn m₁ β hβ fun x hx j hj =>
    dd_eq_zero_of_offBlock_zinv (hz x hx) (hKZ x hx) huv j (hoff x hx j hj)

/-- **`LaterTableItems` in zone form**: `ZInv` of the step's state at a zone containing the block `K`;
the floor is then asked only of assigned records whose EXTENT meets `K` and whose operator is nonzero. -/
theorem laterTableItems_of_zinv (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) {u v : Config L} (m : ℕ)
    (moved : Z.st.pend.idx → Prop) {K Zn : Finset (Fin L)} (huv : ∀ x, x ∉ K → u x = v x)
    (hz : QUSv.ZInv Zn Z.st) (hKZ : K ⊆ Zn)
    (hfloor : ∀ q, (stepDataT P Z R' bs t).asgQ q = some τ →
      ¬ Disjoint (Z.st.part.phys (Z.st.pend.entry q).base) K →
      (Z.st.pend.entry q).op ≠ 0 → m ≤ (Z.st.pend.entry q).grade ∨ moved q) :
    QCRouteC.LaterTableItems P Z R' bs t τ u v m moved := by
  refine laterTableItems_of_supp P Z R' bs t τ m moved huv
    (fun q => Z.st.part.phys (Z.st.pend.entry q).base ∪ Znᶜ) (fun q _ => hz.pend q) ?_
  intro q hq hd h0
  refine hfloor q hq (fun hd' => hd ?_) h0
  rw [Finset.disjoint_union_left]
  exact ⟨hd', Finset.disjoint_left.2 fun x hx hxK => (Finset.mem_compl.1 hx) (hKZ hxK)⟩

end Zone

/-! ## 3. `ResidualTwoRun` -/

section Res
variable {L : ℕ}

/-- **The residual of a short record reads the whole reference diagonal on its shell's support**:
`R − R' = (goff − goff') + [Âg − Âg', D] + [Âg', D − D']`. -/
theorem R_sub_short (P : PX.Params) {X X' : State L} (π : I1WPass.Prim X) (π' : I1WPass.Prim X')
    (lng : X.ord.idx → Prop) (lng' : X'.ord.idx → Prop) (i : X.ord.idx) (i' : X'.ord.idx)
    (h : ¬ lng i) (h' : ¬ lng' i') :
    FC.R P X π lng i - FC.R P X' π' lng' i' =
      (I1WPass.goff X π i - I1WPass.goff X' π' i') +
        PX.comm (I1WPass.Aghat P X π i - I1WPass.Aghat P X' π' i') X.D +
        PX.comm (I1WPass.Aghat P X' π' i') (X.D - X'.D) := by
  simp only [FC.R, h, h', ↓reduceIte, PX.comm]
  noncomm_ring

/-- **At `d = 0` `ResidualTwoRun` is the equality of the two residuals.** -/
theorem residualTwoRun_zero_iff (P : PX.Params) (Y Y' : GState L) (π : I1WPass.Prim Y.st)
    (π' : I1WPass.Prim Y'.st) (lng : Y.st.ord.idx → Prop) (lng' : Y'.st.ord.idx → Prop)
    (i : Y.st.ord.idx) (i' : Y'.st.ord.idx) (W ε u κ κB : ℝ) :
    QCRouteC.ResidualTwoRun P Y Y' π π' lng lng' i i' W ε u κ κB 0 ↔
      FC.R P Y.st π lng i = FC.R P Y'.st π' lng' i' := by
  unfold QCRouteC.ResidualTwoRun
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero]

/-- **With equal `goff` and equal shells, `ResidualTwoRun` at `d = 0` is `[Âg, D − D'] = 0`**: a motion of
the reference on the shell's support with no motion of the inputs and of the earlier tested frames refutes
it. -/
theorem residualTwoRun_zero_iff_comm (P : PX.Params) (Y Y' : GState L) (π : I1WPass.Prim Y.st)
    (π' : I1WPass.Prim Y'.st) (lng : Y.st.ord.idx → Prop) (lng' : Y'.st.ord.idx → Prop)
    (i : Y.st.ord.idx) (i' : Y'.st.ord.idx) (W ε u κ κB : ℝ) (h : ¬ lng i) (h' : ¬ lng' i')
    (hg : I1WPass.goff Y.st π i = I1WPass.goff Y'.st π' i')
    (hA : I1WPass.Aghat P Y.st π i = I1WPass.Aghat P Y'.st π' i') :
    QCRouteC.ResidualTwoRun P Y Y' π π' lng lng' i i' W ε u κ κB 0 ↔
      PX.comm (I1WPass.Aghat P Y.st π i) (Y.st.D - Y'.st.D) = 0 := by
  rw [residualTwoRun_zero_iff, ← sub_eq_zero, R_sub_short P π π' lng lng' i i' h h', hg, hA,
    sub_self, sub_self, zero_add]
  simp [PX.comm]

end Res

end QPD8
