import imbrie.QAGaugeBirthND
import imbrie.QUGCdStmt

/-! # Isolating the unitary on the selected guard

When the two birth operators are supported on that guard, their
conjugations involve a single common controlled unitary. This allows
partial pinching even when other births are exterior to the affected set.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Q S : Finset (Fin L)} {U : Op L}
    {P : Params} {Z : GState L} {F R : PP.Reg} {bs : List QUO2aRun.Trip}
    {t : Fin bs.length → unitaryGroup (Config L) ℂ}

def ExteriorControl (Q : Finset (Fin L)) (U : Op L) :=
  ∀ D : Op L, D.IsDiag → MFI.SupportedOn Qᶜ D → Commute U D

theorem near_control (hr : I1TStep.ClockH F bs) (hcell : ∀ τ : I1OpStep.TIx L bs,
    (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ))
    (hc : ControlledAt bs t) (P : Params) (Z : GState L) (τ : I1OpStep.TIx L bs) :
    ExteriorControl (clip L (I1OpStep.tB τ))
      (BHComponents.gates (QUGCdStmt.nearL (clip L (I1VCompose.tS τ))
        ((I1OpStep.sPart L R).parts (QUO2aRun.stepDataT P Z R bs t).T)) : Op L) := by
  intro D hd hs
  unfold BHComponents.gates
  rw [I1VFrame.coe_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hy
  obtain ⟨c,rfl⟩ := List.mem_ofFn.1 hp
  let U := (QUO2aRun.stepDataT P Z R bs t).T c
  let K := (I1OpStep.sPart L R).cell c
  change Commute (((if (K ∩ clip L (I1VCompose.tS τ)).Nonempty then (K,U) else (K,1)).2 :
    unitaryGroup (Config L) ℂ) : Op L) D
  split
  next hm =>
    change Commute ((QUO2aRun.stepDataT P Z R bs t).T c : Op L) D
    rw [QPD7.T_eqT P Z R bs t c]
    split
    next h =>
      let σ := Classical.choose h
      have he : I1OpStep.sCell R bs σ = c := Classical.choose_spec h
      have hEq : σ = τ := by
        by_contra hne
        have hm' : (clip L (I1VCompose.tS σ) ∩ clip L (I1VCompose.tS τ)).Nonempty := by
          rw [← hcell,he]
          exact hm
        exact hr.apart σ.1 τ.1 (fun h => hne (Subtype.ext h))
          (I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.2 hm'))
      change Commute (t σ.1 : Op L) D
      rw [hEq]
      exact hc τ D _ hd hs disjoint_compl_left
    · exact Commute.one_left _
  · exact Commute.one_left _

def LocalRotation (Q S : Finset (Fin L)) (T : Op L) :=
  ∃ U : unitaryGroup (Config L) ℂ, ExteriorControl Q (U : Op L) ∧
    ∀ A : Op L, MFI.SupportedOn S A → T * A * star T = (U : Op L) * A * star (U : Op L)

theorem localRotation (hr : I1TStep.ClockH F bs) (hcell : ∀ τ : I1OpStep.TIx L bs,
    (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ))
    (hc : ControlledAt bs t)
    (ht : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) (t τ.1).val)
    (P : Params) (Z : GState L) (τ : I1OpStep.TIx L bs) :
    LocalRotation (clip L (I1OpStep.tB τ)) (clip L (I1VCompose.tS τ)) ((QUO2aRun.stepDataT P Z R bs t).Tall : Op L) := by
  refine ⟨_,near_control hr hcell hc P Z τ,fun A hA => ?_⟩
  let S := clip L (I1VCompose.tS τ)
  let X := I1OpStep.sPart L R
  refine QUGCdStmt.conj_nearL S S hA _ (Partition.parts_supported _ _ (QPD7.T_suppT P Z R bs t ht)) ?_
    (fun _ _ hh => Classical.byContradiction fun hn => hh (Finset.not_disjoint_iff_nonempty_inter.1 hn))
  intro x hx h
  obtain ⟨c,rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨s,hs⟩ := h
  obtain ⟨hs,hs'⟩ := Finset.mem_inter.1 hs
  have h' : s ∈ X.cell (I1OpStep.sCell R bs τ) := by unfold X; rw [hcell]; exact hs'
  have he : c = I1OpStep.sCell R bs τ := (X.cellOf_eq hs).symm.trans (X.cellOf_eq h')
  change X.cell c ⊆ S
  rw [he]
  exact (hcell τ).subset

end QAGauge.Track
