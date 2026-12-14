import imbrie.QALocalAssigned
import imbrie.QALocalPass
import imbrie.QALocalSupport
import imbrie.QATableShift
import imbrie.QUNvBudRun

/-! # A strong step charges pending motion precisely on guards meeting the chosen set -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS

namespace QAProtected.Local
variable {L : ℕ} {Z Z' : GState L} {P P' : PX.Params}
  (hm : I1QNat.SameMeta P P') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty)
  (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)
  {H S U V : Finset (Fin L)} {pay : Finset (Fin L) → Prop}

local notation "G" => QUO2aRun.stepDataT P Z R bs tr
local notation "G'" => QUO2aRun.stepDataT P' Z' R bs tr'
local notation "Z₁" => QUO2aRun.outR G (fun _ => false)

variable (gs : QUSv.GuardSepZ P Z bs V)
  (hc : ∀ τ : I1OpStep.TIx L bs, (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ))
  (hV : H ⊆ V)
  (sub : ∀ B, pay B → B ⊆ V)
  (hit : ∀ B, pay B → B.Nonempty → (B ∩ U).Nonempty)

include gs hc hV sub hit in
theorem strong {D : Op L} {A : ℝ} (h : Covers H (· ⊆ V) S D A E)
    (hd : ∀ τ : I1OpStep.TIx L bs, Disjoint S (clip L (I1OpStep.tB τ)))
    (hx : ∀ τ : I1OpStep.TIx L bs, QAExcess.Ordered G τ (clip L (I1OpStep.tB τ)))
    (hy : ∀ τ : I1OpStep.TIx L bs, QAExcess.Ordered G' τ (clip L (I1OpStep.tB τ)))
    (Ψ : I1OpStep.TIx L bs → QPGauge.Phase (Config L)) :
    Covers H pay S D (A + ∑ τ : I1OpStep.TIx L bs, if (clip L (I1VCompose.tS τ) ∩ U).Nonempty then
      QAExcess.pendPrice (P := P) (Z := Z) (P' := P') (Z' := Z') R bs tr tr' Ψ τ else 0)
      (QUNear.stepIsoU hm E hne hne' R bs tr tr' (fun _ => false)) := by
  obtain ⟨c, η, hl, hc', hsu, hn, ha, hs⟩ := h
  let fee := fun τ : I1OpStep.TIx L bs => if (clip L (I1VCompose.tS τ) ∩ U).Nonempty then
    QAExcess.pendPrice (P := P) (Z := Z) (P' := P') (Z' := Z') R bs tr tr' Ψ τ else 0
  refine ⟨fun x => Sum.elim (fun j => c j.1)
      (fun τ => ∑ j, if (G).asgA j = some τ then c j else 0) x,
    fun x => Sum.elim (fun j => η j.1)
      (fun τ => (∑ j, if (G).asgA j = some τ then η j else 0) + fee τ) x,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | τ)
    · exact hl j.1
    · exact Shift.fibre (G).asgA τ hl
  · exact (Fintype.sum_sum_type _).trans ((sum_asg_op (G).asgA c).trans hc')
  · rintro (j | τ)
    · exact QLPass.supp_mono (hsu j.1) (Finset.union_subset_union
        (I1RLStepIso.aSupp_sub_newA (FH.Reg.cc R) Z j.1) (Finset.Subset.refl _))
    · change MFI.SupportedOn (I1RLDefs.aSupp Z₁ (.inr τ) ∪ Hᶜ)
        (∑ j, if (G).asgA j = some τ then c j else 0)
      exact supported R bs tr gs hc hV c hsu τ
  · rintro (j | τ)
    · exact hn j.1
    · change 0 ≤ (∑ j, if (G).asgA j = some τ then η j else 0) + fee τ
      refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) ?_
      · split <;> first | exact hn _ | exact le_rfl
      · unfold fee QAExcess.pendPrice
        split <;> positivity
  · rintro (j | τ) hp Φ
    · exact ha j.1 ((I1RLStepIso.aSupp_sub_newA (FH.Reg.cc R) Z j.1).trans (sub _ hp)) Φ
    · obtain ⟨hh,hp'⟩ := price_table R bs tr gs hc sub hit τ hp
      change ‖QPGauge.cj Φ.U (QUO2aRun.outAtom G' (fun _ => false) (.inr τ)).op -
        (QUO2aRun.outAtom G (fun _ => false) (.inr τ)).op -
        (∑ j, if (G).asgA j = some τ then c j else 0)‖ ≤
        (∑ j, if (G).asgA j = some τ then η j else 0) + fee τ
      unfold fee
      rw [QUNear.ite_pos' hh, (hx τ).2, (hy τ).2, QPGauge.cj_of_isDiag Φ (QUP3.canonTab_isDiag _ _)]
      have hshift : Shift S (∑ j, if (G).asgA j = some τ then c j else 0) :=
        Shift.fibre (G).asgA τ hl
      have he := QATableShift.of_support hshift.supp (hd τ) hshift.diag hshift.herm
      exact (he.pass (hx τ).1 (hy τ).1 (Ψ τ)).trans
        (atab (P := P) (P' := P') E R bs tr tr' c η (Ψ τ) τ (fun j hj => ha j (hp' j hj) (Ψ τ)))
  · refine (Fintype.sum_sum_type _).trans_le ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    erw [Finset.sum_add_distrib, ← add_assoc, QUNv.sum_asg (G).asgA η]
    exact add_le_add hs le_rfl

end QAProtected.Local
