import imbrie.QLPass
import imbrie.I1RLDefs
import imbrie.I1RLStep
import imbrie.I1RLStepIso
import imbrie.I1RPVal

/-! # QLStep · values through one strong step (Lemma RL (iv), stage 3)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §3.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv) for the strong step of the formal run
(`FH.opData P D Z bs x R`, output `I1RLStepIso.Out`); the correspondence of names is Z5's
`I1RLStepIso.stepIso`. The step carries every ordinary and pending record to `T F T*` (`Record.carry`,
`GData.relRec`), `T = Tall` the product over the cells of the new partition of the rotations
`oRot C B = controlled (clip B) (e ↦ D.U (clip B) (slice (clip B) (birthOp C B) e))` of the births, keeps the
unassigned atoms, and creates the tables `F_τ = T A_τ T*` (`StrongData.Ftab`).

* `StepConj hy R R'` (**the two facts about the rotations that the values need**, as a hypothesis structure):
  `conj`: `T′ F T′* = T F T*` for every `F` supported inside `K`; `tab`: the tables inside `K` correspond with
  equal operators.
* **`stepVal_of`**: under `StepConj`, records supported on their bookings (ordinary) and extents (pending), and
  `ValAgree e`: `ValAgree (stepIso R R' hy e)`. Every class of name of the step: unassigned atoms, tables,
  carried ordinary records, released records, pending records that stay. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QLStep

open MBL PX PX.PW PX.RS PX.FH I1RLDefs I1RLStep I1RLStepIso I1RPVal QLPass

variable {L : ℕ}

section Step
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

/-- **What the values of one strong step need from the rotations.** -/
structure StepConj (hy : Hyp P P' Z Z' bs bs' x x' K) (R R' : PP.Reg) : Prop where
  conj : ∀ F : Op L, MFI.SupportedOn K F →
    ((opData P' D' Z' bs' x' R').Tall : Op L) * F * star ((opData P' D' Z' bs' x' R').Tall : Op L) =
      ((opData P D Z bs x R).Tall : Op L) * F * star ((opData P D Z bs x R).Tall : Op L)
  tab : ∀ (τ : OTIdx (L := L) bs) (hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K),
    (opData P' D' Z' bs' x' R').Ftab (tabE hy ⟨τ, hj⟩).1 = (opData P D Z bs x R).Ftab τ

/-- **Lemma RL (iv) for one strong step, given `StepConj`**: every class of name. -/
theorem stepVal_of (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K) (e : LocIso K Z Z')
    (hv : ValAgree e)
    (osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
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
      exact hc.conj _ (supp_mono (osup i) ((Finset.subset_insert _ _).trans hi1))
    · have hr := pSub_of_newR hy.p2 hy.bb r.1 hi
      show ((opData P' D' Z' bs' x' R').Tall : Op L) * (Z'.st.pend.entry (e.ep ⟨r.1, hr⟩).1).op *
          star ((opData P' D' Z' bs' x' R').Tall : Op L) =
        ((opData P D Z bs x R).Tall : Op L) * (Z.st.pend.entry r.1).op *
          star ((opData P D Z bs x R).Tall : Op L)
      rw [hv.pend ⟨r.1, hr⟩]
      exact hc.conj _ (supp_mono (psup r.1) ((base_sub_pSupp Z r.1).trans hr.1))
  pend := by
    intro s
    have hs : pSupp Z s.1.1 ⊆ K := (pSupp_sub_newP x Z s.1.1).trans s.2.1
    show ((opData P' D' Z' bs' x' R').Tall : Op L) * (Z'.st.pend.entry (e.ep ⟨s.1.1, hs, s.2.2⟩).1).op *
        star ((opData P' D' Z' bs' x' R').Tall : Op L) =
      ((opData P D Z bs x R).Tall : Op L) * (Z.st.pend.entry s.1.1).op *
        star ((opData P D Z bs x R).Tall : Op L)
    rw [hv.pend ⟨s.1.1, hs, s.2.2⟩]
    exact hc.conj _ (supp_mono (psup s.1.1) ((base_sub_pSupp Z s.1.1).trans hs))

end Step

end QLStep
