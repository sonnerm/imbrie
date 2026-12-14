import imbrie.QUO2aRun
import imbrie.QUSvZone

/-! # Locations of retained and assigned shifts after a strong step -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUO2aRun

namespace QAProtected.Local
variable {L : ℕ} {Z : GState L} {P : PX.Params}
  (R : PP.Reg) (bs : List Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ)
  {H U V : Finset (Fin L)} {pay : Finset (Fin L) → Prop}

local notation "G" => stepDataT P Z R bs tr
local notation "Z₁" => outR G (fun _ => false)

variable (gs : QUSv.GuardSepZ P Z bs V)
  (hc : ∀ τ : I1OpStep.TIx L bs, (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ))
  (hV : H ⊆ V)
  (sub : ∀ B, pay B → B ⊆ V)
  (hit : ∀ B, pay B → B.Nonempty → (B ∩ U).Nonempty)

theorem asg (j : Z.st.aIdx) (τ : I1OpStep.TIx L bs) (h : (G).asgA j = some τ) : AsgAtom Z (I1OpStep.tB τ) j := by
  change (if h : ∃ σ : I1OpStep.TIx L bs, AsgAtom Z (I1OpStep.tB σ) j then some (Classical.choose h) else none) =
    some τ at h
  split at h
  · rename_i he
    have h' := Classical.choose_spec he
    rw [Option.some.inj h] at h'
    exact h'
  · contradiction

include gs hc in
theorem table_support (τ : I1OpStep.TIx L bs) :
    I1RLDefs.aSupp Z₁ (.inr τ) = clip L (I1VCompose.tS τ) := by
  change (I1OpStep.sPart L R).phys {I1OpStep.sCell R bs τ} ∪ clip L (I1OpStep.tB τ) = _
  rw [Partition.phys_singleton, hc]
  exact Finset.union_eq_left.mpr (clip_mono (gs.BS _ (List.get_mem bs τ.1)))

include gs hc hV in
theorem supported (c : Z.st.aIdx → Op L)
    (h : ∀ j, MFI.SupportedOn (I1RLDefs.aSupp Z j ∪ Hᶜ) (c j)) (τ : (G).tIdx) :
    MFI.SupportedOn (I1RLDefs.aSupp Z₁ (.inr τ) ∪ Hᶜ)
      (∑ j, if (G).asgA j = some τ then c j else 0) := by
  rw [table_support R bs tr gs hc τ]
  refine IntervalAverage.SupportedOn.sum' _ fun j _ => ?_
  split
  · rename_i hj
    have ha := (gs.out _ (List.get_mem bs τ.1) τ.2).atom j (asg R bs tr j τ hj)
    apply QLPass.supp_mono (h j)
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · rcases Finset.mem_union.mp (ha hz) with h1|h1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr fun hm => Finset.mem_compl.mp h1 (hV hm))
    · exact Finset.mem_union_right _ hz
  · exact IntervalAverage.supportedOn_zero _

include gs hc sub hit in
theorem price_table (τ : I1OpStep.TIx L bs) (h : pay (I1RLDefs.aSupp Z₁ (.inr τ))) :
    (clip L (I1VCompose.tS τ) ∩ U).Nonempty ∧
    ∀ j : Z.st.aIdx, (G).asgA j = some τ → I1RLDefs.aSupp Z j ⊆ V := by
  rw [table_support R bs tr gs hc τ] at h
  have hm := List.get_mem bs τ.1
  have hS := sub _ h
  refine ⟨hit _ h (τ.2.mono (clip_mono (gs.BS _ hm))), fun j hj => ?_⟩
  exact ((gs.asg _ hm τ.2 hS).atom j (asg R bs tr j τ hj)).trans hS

end QAProtected.Local
