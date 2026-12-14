import imbrie.QAEncoderProtectedPermutation
import imbrie.QAExcessStep
import imbrie.QAPending

/-! # The pending charge after an independent reordering -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW

namespace QAProtected

section
variable {L : ℕ} {Z Z' : GState L} {P P' : PX.Params}
  (hm : I1QNat.SameMeta P P') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty)
  (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
local notation "G" => QUO2aRun.stepDataT P Z R bs tr
local notation "G'" => QUO2aRun.stepDataT P' Z' R bs tr'

include hm in
theorem reindexed_sum (f : Reorder Z') (τ : I1OpStep.TIx L bs) :
    QUP4Step.pendSum (G') τ = ∑' q, if (G).asgQ q = some τ
      then (Z'.st.pend.entry (f.perm (QUNear.epU E hne hne' q))).op else 0 := by
  unfold QUP4Step.pendSum
  refine (((QUNear.epU E hne hne').trans f.perm).tsum_eq _).symm.trans (tsum_congr fun q => ?_)
  have h := (f.asg P' R bs tr' (QUNear.epU E hne hne' q)).trans
    (QUNear.asgQ_eq (P := P) (P' := P') hm E hne hne' R bs tr tr' q)
  by_cases hq : (G).asgQ q = some τ
  · exact (QUNear.ite_pos' (h.trans hq)).trans (QUNear.ite_pos' hq).symm
  · exact (QUNear.ite_neg' fun h' => hq (h.symm.trans h')).trans (QUNear.ite_neg' hq).symm

include hm in
theorem reordered_fibre (f : Reorder Z') (hf : QFEcFrz.AsgFin P Z R bs tr)
    (Ψ : I1OpStep.TIx L bs → QPGauge.Phase (Config L)) (τ : I1OpStep.TIx L bs) :
    QAExcess.pendPrice (P := P) (P' := P') (Z := Z) (Z' := Z') R bs tr tr' Ψ τ ≤
      ∑ q ∈ QFEcFrz.stockC P Z R bs tr τ, ‖QPGauge.cj (Ψ τ).U
        (Z'.st.pend.entry (f.perm (QUNear.epU E hne hne' q))).op - (Z.st.pend.entry q).op‖ := by
  unfold QAExcess.pendPrice
  rw [reindexed_sum hm E hne hne' R bs tr tr' f τ]
  have h : QUP4Step.pendSum (G) τ =
      ∑ q ∈ QFEcFrz.stockC P Z R bs tr τ, (Z.st.pend.entry q).op := by
    refine Eq.trans ?_ (QAExcess.fibre_sum R bs tr hf τ (fun q => (Z.st.pend.entry q).op))
    unfold QUP4Step.pendSum
    refine tsum_congr fun q => ?_
    by_cases h : (G).asgQ q = some τ
    · exact (QUNear.ite_pos' h).trans (QUNear.ite_pos' h).symm
    · exact (QUNear.ite_neg' h).trans (QUNear.ite_neg' h).symm
  rw [h, QAExcess.fibre_sum R bs tr hf τ (fun q =>
    (Z'.st.pend.entry (f.perm (QUNear.epU E hne hne' q))).op), QPGauge.cj_sum, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

end
end QAProtected
