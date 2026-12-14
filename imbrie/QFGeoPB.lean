import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QUNearDef

/-! # QFGeoPB · the birth matrix chain, series form (S2 repair, rule (T))

QA workflow, geo, round 2, worker `geo-r2-pb`. Log: `imbrie/QF_GEO_PB_log.md`. New file; nothing edited.

Ports of `QUNear.birthOp_transport`, `birthOp_sub_eq`, `birthOp_sub_le` and `QUNv.rot_of_end` from a finite
cover `(S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S)` of the assigned pending records to the
series `∑' q, if AsgPend P Z C q then _ else 0` of the model (`RS.birthOp`), with summability of the pending
norms at the two states (`hs`, `hs'`) where the proof needs them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoPB

open MBL PX PX.PW PX.RS I1RLDefs I1QNat QUNear

variable {L : ℕ}

section Birth
variable {Z Z' : GState L} {P P' : Params}

/-- **`QUNear.birthOp_transport`, series form**: the pending part of `birthOp P' Z' C B` over the records
of the first state. (No summability is needed for the identity itself: it is a reindexing.) -/
theorem birthOp_transport_T (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv) :
    birthOp P' Z' C B =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z'.st.atom (eaU e j)).op +
        ∑' q, if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
  have hA : ∑ j' ∈ univ.filter (fun j' => AsgAtom Z' B j'), (Z'.st.atom j').op =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z'.st.atom (eaU e j)).op :=
    (Finset.sum_equiv (eaU e)
      (fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (asgAtom_eaU e B j).symm)
      (fun _ _ => rfl)).symm
  have hP' : (∑' q', if AsgPend P' Z' C q' then (Z'.st.pend.entry q').op else 0) =
      ∑' q, if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
    refine ((epU e hne hne').tsum_eq _).symm.trans ?_
    refine tsum_congr fun q => ?_
    by_cases hq : AsgPend P Z C q
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' ((asgPend_epU hm e hne hne' C q).2 hq)]
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' fun h => hq ((asgPend_epU hm e hne hne' C q).1 h)]
  unfold birthOp
  rw [hA, hP']

/-- Summability of the assigned pending family of the first state, from the norm summability. -/
theorem summable_asg (P : Params) (Z : GState L) (C : PP.Iv)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖) :
    Summable fun q => if AsgPend P Z C q then (Z.st.pend.entry q).op else 0 :=
  PX.summable_ite_op hs _

/-- Summability of the assigned pending family of the second state, transported to the items of the
first. -/
theorem summable_asg_epU (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C : PP.Iv)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    Summable fun q => if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
  have h1 : Summable fun q => ‖(Z'.st.pend.entry (epU e hne hne' q)).op‖ :=
    ((epU e hne hne').summable_iff (f := fun q' => ‖(Z'.st.pend.entry q').op‖)).2 hs'
  exact PX.summable_ite_op h1 _

/-- **`QUNear.birthOp_sub_eq`, series form**: the difference of the birth matrices, over the assigned
items of the first state. -/
theorem birthOp_sub_eq_T (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    birthOp P' Z' C B - birthOp P Z C B =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ((Z'.st.atom (eaU e j)).op - (Z.st.atom j).op) +
        ∑' q, if AsgPend P Z C q
          then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0 := by
  have h3 : ∀ q, (if AsgPend P Z C q
      then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0) =
      (if AsgPend P Z C q then (Z'.st.pend.entry (epU e hne hne' q)).op else 0) -
        (if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) := by
    intro q
    by_cases hq : AsgPend P Z C q
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq, QUNear.ite_pos' hq]
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq, QUNear.ite_neg' hq, sub_self]
  rw [birthOp_transport_T hm e hne hne' C B, tsum_congr h3,
    (summable_asg_epU (P := P) e hne hne' C hs').tsum_sub (summable_asg P Z C hs),
    Finset.sum_sub_distrib]
  unfold birthOp
  abel

/-- The family of the bound of `birthOp_sub_le_T` is summable. -/
theorem summable_sub_norm (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C : PP.Iv)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    Summable fun q => if AsgPend P Z C q
      then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0 := by
  have h1 : Summable fun q => ‖(Z'.st.pend.entry (epU e hne hne' q)).op‖ :=
    ((epU e hne hne').summable_iff (f := fun q' => ‖(Z'.st.pend.entry q').op‖)).2 hs'
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (h1.add hs)
  · split_ifs <;> positivity
  · split_ifs
    · exact norm_sub_le _ _
    · positivity

/-- **`QUNear.birthOp_sub_le`, series form**: the birth matrix of a birth moves by the motion of its
assigned items; the pending part of the bound is the series over the assigned records. -/
theorem birthOp_sub_le_T (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (sa : Z.st.aIdx → Op L)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    ‖birthOp P' Z' C B - birthOp P Z C B -
        ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), sa j‖ ≤
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - sa j‖ +
        ∑' q, if AsgPend P Z C q
          then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0 := by
  have e3 : birthOp P' Z' C B - birthOp P Z C B -
        ∑ j ∈ univ.filter (fun j => AsgAtom Z B j), sa j =
      ∑ j ∈ univ.filter (fun j => AsgAtom Z B j),
          ((Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - sa j) +
        ∑' q, if AsgPend P Z C q
          then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0 := by
    rw [birthOp_sub_eq_T hm e hne hne' C B hs hs', Finset.sum_sub_distrib (s :=
      univ.filter (fun j => AsgAtom Z B j)) (f := fun j => (Z'.st.atom (eaU e j)).op -
      (Z.st.atom j).op) (g := sa)]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
  have hsn := summable_sub_norm (P := P) e hne hne' C hs hs'
  have hn : Summable fun q => ‖if AsgPend P Z C q
      then (Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op else 0‖ := by
    refine hsn.congr fun q => ?_
    by_cases hq : AsgPend P Z C q
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq]
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq, norm_zero]
  refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq (tsum_congr fun q => ?_))
  by_cases hq : AsgPend P Z C q
  · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq]
  · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq, norm_zero]

end Birth

section Rot
variable {Z Z' : GState L} {P P' : Params}

/-- **`QUNv.rot_of_end`, series form (headline).** The rotation difference of a birth through the per-item
bounds of the same clock, with the pending part a series over the assigned records. -/
theorem rot_of_end_T (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖)
    (heta : Summable fun q => if AsgPend P Z C q then ηp q else 0)
    {u u' : Op L} {cE : ℝ}
    (hcE : 0 ≤ cE) (hend : ‖u' - u‖ ≤ cE * ‖birthOp P' Z' C B - birthOp P Z C B‖) :
    ‖u' - u‖ ≤ cE * (∑ j ∈ univ.filter (fun j => AsgAtom Z B j), ηa j +
      ∑' q, if AsgPend P Z C q then ηp q else 0) := by
  refine hend.trans (mul_le_mul_of_nonneg_left ?_ hcE)
  have h := birthOp_sub_le_T hm e hne hne' C B (fun _ => 0) hs hs'
  rw [Finset.sum_const_zero, sub_zero] at h
  refine h.trans (add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_)
  · rw [sub_zero]
    exact hA j
  · refine Summable.tsum_le_tsum (fun q => ?_) (summable_sub_norm (P := P) e hne hne' C hs hs') heta
    by_cases hq : AsgPend P Z C q
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq]
      exact hP q
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq]

end Rot

end QFGeoPB
