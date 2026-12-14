import imbrie.FullVolumeFieldReads

/-! # The joined physical generator is measurable on all disorder samples -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume.Family
open FrozenEpoch Interaction FullVolumeInverse ClearDiagonalField
variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}

theorem generator_measurable (f : Family P γ t o L k)
    (r W : ℕ) (g : ℝ) (old : Disorder → Region L)
    (mv : MeasurableBank (fun ω => accepted (f.reference.energy ω) g f.reference.collar
      (old ω) ((f.X ω).short W).offPart)) :
    MeasurableBank (fun ω => inverseBank (f.reference.energy ω) (nearEnergy ω o (f.D ω) r)
      g f.reference.collar r W (old ω) (f.D ω) (f.X ω) (f.xIndex ω)) := by
  let V := fun ω => accepted (f.reference.energy ω) g f.reference.collar (old ω) ((f.X ω).short W).offPart
  have near (s : Config L) : Measurable (fun ω : Disorder => nearEnergy ω o (f.D ω) r s) := by
    have bare : Measurable (fun ω : Disorder => bareEnergy ω o s) := by unfold bareEnergy field bond; fun_prop
    exact bare.add ((f.dResponse.short r).measurable_energy s)
  apply MeasurableBank.of_entries
  · rintro ⟨F,S⟩ s u
    apply bank_measurable (far:=fun ω => farBank (f.D ω) r F) (X:=fun ω => (V ω).term F)
    · exact fun ω => (f.dIndex ω).trans (f.dIndex 0).symm
    · intro j s u
      simp only [farBank,FullVolumeResponse.touching,Interaction.long,select,f.dIndex,id_eq]
      split_ifs
      any_goals exact measurable_const
      exact (f.dResponse.measurable_bank.term j).eval_matrix
    · exact near
    · exact fun s u => (mv.term F).eval_matrix (i:=s) (j:=u)
  · rintro ⟨F,S⟩ T
    exact MeasurableSet.const (S = T)

end ImbrieModel.Multiscale.FullVolume.Family
