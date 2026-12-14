import imbrie.QUNearDef
import imbrie.QUP5Step
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.QUO2aRun

/-! # QUNearInj · the frame injection of one strong step, item by item, and the birth matrix as a readout

Round of 2026-12-07 23:00, worker `QUNear` (`UP_BRIEF2.md`). Log: `QU_NEAR_log.md` (N6, N7).

**The injection** (Target B, the weights `c_b`). One step of the run copy at ONE intermediate state `Z`
with two tuples of rotations `t`, `t'` (the frames of the frozen births of that clock). `QUP5Step` has:
unassigned atoms and canonical tables do not move, a table in the run's mode moves by
`2 ‖A_τ‖ ‖ΔTall‖`, a carried ordinary record by `2 ‖g‖ ‖ΔTall‖`. Here the remaining items and the
sizes through the run's norm invariant `PX.J6` (`‖op‖ ≤ weight · Γ^grade`):

* ORDINARY part: `ord_inl_sub_le_J6` (carried ordinary records), `ord_inr_sub_le`,
  `ord_inr_sub_le_J6` (released pending records: they become ordinary records);
* PENDING part: `pend_sub_le`, `pend_sub_le_J6` (the records that stay pending), and
  **`pend_eq_of_fix`**: a staying record that both products of rotations fix does not move (the form
  in which an isolation statement enters: no injection from it at all).
So the injection of a clock into the relative distance of the records is `2 ‖ΔTall‖` (each record moves by
at most `2 ‖ΔTall‖ ×` its own majorant), `‖ΔTall‖ ≤ Σ_births ‖Δt‖` (`QUP5.tall_sub_le`), and into the atoms
only the tables written in the run's mode. No count of items and no nominal rate enters.

**The birth matrix as a readout** (for the remainder form, whose `Λ` reads the eigenvalues of a birth
matrix at an intermediate state): **`birthOp_sub_le`**: along a correspondence of two post-pass states
with the same names in the whole volume, the birth matrix `RS.birthOp` of a birth moves by the shifts of
its assigned atoms up to the sum of the distances of its ASSIGNED atoms and pending records. With
`QUNear.D_sub_le` (the reference) this makes any readout that is Lipschitz in the final reference and in
the birth matrices of the row's births a consumer of the same item-wise ledger. `birthOp_transport`, **`birthOp_sub_eq`**: the
identity behind it (the second birth matrix over the items of the first; the difference as a sum over
corresponding assigned items).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNear

open MBL Matrix PX PX.PW PX.RS I1RLDefs I1QNat I1OpStep QUO2aRun QUP5

variable {L : ℕ}

/-! ## 1. The injection, item by item -/

section Inj
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- A carried ordinary record moves by at most `2 ‖ΔTall‖ ×` its majorant. -/
theorem ord_inl_sub_le_J6 (hJ : PX.J6 P Z.st) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (i : Z.st.ord.idx) :
    ‖((outStR (stepDataT P Z R' bs t) cn).ord.entry (Sum.inl i)).op -
        ((outStR (stepDataT P Z R' bs t') cn).ord.entry (Sum.inl i)).op‖ ≤
      2 * ((Z.st.ord.entry i).weight * P.Γ ^ (Z.st.ord.entry i).grade) *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ := by
  refine (ord_inl_sub_le P Z R' bs t t' cn i).trans ?_
  have h := hJ.ord i
  unfold Params.M at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (norm_nonneg _)

/-- **A released pending record** (an ordinary record of the output) moves by at most
`2 ‖F_q‖ ‖ΔTall‖`. -/
theorem ord_inr_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (q : (stepDataT P Z R' bs t).Rel) :
    ‖((outStR (stepDataT P Z R' bs t) cn).ord.entry (Sum.inr q)).op -
        ((outStR (stepDataT P Z R' bs t') cn).ord.entry (Sum.inr q)).op‖ ≤
      2 * ‖(Z.st.pend.entry q.1).op‖ *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ :=
  norm_conj_sub_le _ (norm_le_one_of_unitary (Subtype.prop _))
    (norm_le_one_of_unitary (Subtype.prop _))

theorem ord_inr_sub_le_J6 (hJ : PX.J6 P Z.st) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (q : (stepDataT P Z R' bs t).Rel) :
    ‖((outStR (stepDataT P Z R' bs t) cn).ord.entry (Sum.inr q)).op -
        ((outStR (stepDataT P Z R' bs t') cn).ord.entry (Sum.inr q)).op‖ ≤
      2 * ((Z.st.pend.entry q.1).weight * P.Γ ^ (Z.st.pend.entry q.1).grade) *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ := by
  refine (ord_inr_sub_le P Z R' bs t t' cn q).trans ?_
  have h := hJ.pend q.1
  unfold Params.M at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (norm_nonneg _)

/-- **A pending record that stays pending** moves by at most `2 ‖F_q‖ ‖ΔTall‖`. -/
theorem pend_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (q : (stepDataT P Z R' bs t).Stay) :
    ‖((outStR (stepDataT P Z R' bs t) cn).pend.entry q).op -
        ((outStR (stepDataT P Z R' bs t') cn).pend.entry q).op‖ ≤
      2 * ‖(Z.st.pend.entry q.1).op‖ *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ :=
  norm_conj_sub_le _ (norm_le_one_of_unitary (Subtype.prop _))
    (norm_le_one_of_unitary (Subtype.prop _))

theorem pend_sub_le_J6 (hJ : PX.J6 P Z.st) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (q : (stepDataT P Z R' bs t).Stay) :
    ‖((outStR (stepDataT P Z R' bs t) cn).pend.entry q).op -
        ((outStR (stepDataT P Z R' bs t') cn).pend.entry q).op‖ ≤
      2 * ((Z.st.pend.entry q.1).weight * P.Γ ^ (Z.st.pend.entry q.1).grade) *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ := by
  refine (pend_sub_le P Z R' bs t t' cn q).trans ?_
  have h := hJ.pend q.1
  unfold Params.M at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (norm_nonneg _)

/-- **Isolation, as it enters the ledger**: a staying pending record fixed by both products of rotations
does not move at all. -/
theorem pend_eq_of_fix (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (q : (stepDataT P Z R' bs t).Stay)
    (h : ((stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q.1).op *
      star ((stepDataT P Z R' bs t).Tall : Op L) = (Z.st.pend.entry q.1).op)
    (h' : ((stepDataT P Z R' bs t').Tall : Op L) * (Z.st.pend.entry q.1).op *
      star ((stepDataT P Z R' bs t').Tall : Op L) = (Z.st.pend.entry q.1).op) :
    ((outStR (stepDataT P Z R' bs t) cn).pend.entry q).op =
      ((outStR (stepDataT P Z R' bs t') cn).pend.entry q).op :=
  h.trans h'.symm

end Inj

/-! ## 2. The birth matrix along the correspondence -/

section Birth
variable {Z Z' : GState L} {P P' : Params}

/-- The pending part of a birth matrix as a sum over a finite set containing the assigned records. -/
theorem pendPart_fin (C : PP.Iv) (S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S) :
    (∑' q, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) =
      ∑ q ∈ S, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0 :=
  tsum_eq_sum fun q hq => ite_neg' fun h => hq (hS q h)

/-- **The birth matrix of the second state, written over the ITEMS OF THE FIRST**: its assigned atoms
and pending records are the partners of those of the first state. -/
theorem birthOp_transport (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S) :
    birthOp P' Z' C B =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z'.st.atom (eaU e j)).op +
        ∑ q ∈ S, if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
  have hA : ∑ j' ∈ univ.filter (fun j' => AsgAtom Z' B j'), (Z'.st.atom j').op =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z'.st.atom (eaU e j)).op :=
    (Finset.sum_equiv (eaU e)
      (fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (asgAtom_eaU e B j).symm)
      (fun _ _ => rfl)).symm
  have hP' : (∑' q', if AsgPend P' Z' C q' then (Z'.st.pend.entry q').op else 0) =
      ∑ q ∈ S, if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
    refine ((epU e hne hne').tsum_eq _).symm.trans ?_
    have hc : ∀ q, (if AsgPend P' Z' C (epU e hne hne' q)
        then (Z'.st.pend.entry (epU e hne hne' q)).op else 0) =
        (if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0) := by
      intro q
      by_cases hq : AsgPend P Z C q
      · rw [ite_pos' hq, ite_pos' ((asgPend_epU hm e hne hne' C q).2 hq)]
      · rw [ite_neg' hq, ite_neg' fun h => hq ((asgPend_epU hm e hne hne' C q).1 h)]
    rw [tsum_congr hc]
    exact tsum_eq_sum fun q hq => ite_neg' fun h => hq (hS q h)
  unfold birthOp
  rw [hA, hP']

/-- **The difference of the birth matrices of two corresponding states, as a sum over corresponding
assigned items** (items not assigned, and zero items, contribute nothing). -/
theorem birthOp_sub_eq (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S) :
    birthOp P' Z' C B - birthOp P Z C B =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ((Z'.st.atom (eaU e j)).op - (Z.st.atom j).op) +
        ∑ q ∈ S, if AsgPend P Z C q
          then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0 := by
  have h2 : birthOp P Z C B =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z.st.atom j).op +
        ∑ q ∈ S, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0 := by
    unfold birthOp
    rw [pendPart_fin C S hS]
  have h3 : ∀ q, (if AsgPend P Z C q
      then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0) =
      (if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0) -
        (if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) := by
    intro q
    by_cases hq : AsgPend P Z C q
    · rw [ite_pos' hq, ite_pos' hq, ite_pos' hq]
    · rw [ite_neg' hq, ite_neg' hq, ite_neg' hq, sub_self]
  rw [birthOp_transport hm e hne hne' C B S hS, h2, Finset.sum_congr rfl fun q _ => h3 q,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  abel

/-- **The birth matrix of a birth moves by the motion of its assigned items**, item by item (`sa`: the
shifts of the atoms; `S`: a finite set containing the pending records assigned to the birth). -/
theorem birthOp_sub_le (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (sa : Z.st.aIdx → Op L) (S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S) :
    ‖birthOp P' Z' C B - birthOp P Z C B -
        ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), sa j‖ ≤
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - sa j‖ +
        ∑ q ∈ S, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ := by
  have e3 : birthOp P' Z' C B - birthOp P Z C B -
        ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), sa j =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ((Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - sa j) +
        ∑ q ∈ S, if AsgPend P Z C q
          then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0 := by
    rw [birthOp_sub_eq hm e hne hne' C B S hS, Finset.sum_sub_distrib (s :=
      univ.filter (fun j => AsgAtom Z B j)) (f := fun j => (Z'.st.atom (eaU e j)).op -
      (Z.st.atom j).op) (g := sa)]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  by_cases hq : AsgPend P Z C q
  · rw [ite_pos' hq]
  · rw [ite_neg' hq, norm_zero]
    exact norm_nonneg _

end Birth

end QUNear
