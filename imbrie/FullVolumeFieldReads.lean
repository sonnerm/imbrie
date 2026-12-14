import imbrie.FullVolumeFamily
import imbrie.FullVolumeGenerator
import imbrie.FullVolumeInverseReads
import imbrie.LogPowerEpochReads

/-! # Disorder footprints for the localized inverse -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume
open LogPower LogPowerHull LogCubedEpochFootprint Interaction FrozenEpoch FullVolumeInverse
variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ}

namespace Family
variable (f : Family P γ t o L k)

def radius := f.bankRadius+fullInheritedCollar t k+1

theorem dIntervals (ω : Disorder) : (f.D ω).Intervals := by
  obtain ⟨z,hd,_⟩ := f.physical ω
  exact hd ▸ z.diagIntervals

theorem dWidth (ω : Disorder) (T : Region L) (nz : (f.D ω).term T ≠ 0) :
    T.card ≤ fullInheritedCollar t k := by
  obtain ⟨z,hd,_⟩ := f.physical ω
  simpa only [hd,f.dIndex,id_eq] using z.diagWidth T (hd.symm ▸ nz)

/-- Once the disorder agrees near the flip support, every long term
meeting that support has the same matrix at the two endpoints. -/
theorem far_congr {F : Region L} {ω ω' : Disorder} (agree : Agree o f.radius F ω ω')
    (r : ℕ) (T : Region L) :
    (farBank (f.D ω) r F).term T = (farBank (f.D ω') r F).term T := by
  simp only [farBank,FullVolumeResponse.touching,Interaction.long,Interaction.select,f.dIndex,id_eq]
  by_cases dis : Disjoint F T
  · simp [dis]
  by_cases live : (f.D ω).term T ≠ 0 ∨ (f.D ω').term T ≠ 0
  · obtain ⟨i,hF,hT⟩ := Finset.not_disjoint_iff.mp dis
    have inside (v : Disorder) (nz : (f.D v).term T ≠ 0) : Agree o f.bankRadius T ω ω' := by
      intro j hj z lo up
      have ints := f.dIntervals v T nz
      rw [f.dIndex] at ints
      have ij := Finset.card_le_card (ints i hT j hj)
      have ji := Finset.card_le_card (ints j hj i hT)
      rw [Fin.card_Icc] at ij ji
      have cap := f.dWidth v T nz
      apply agree i hF z <;> dsimp only [radius,id_eq] at * <;> omega
    have eq := f.dReads T (live.elim (inside ω) (inside ω'))
    have term : (f.D ω).term T = (f.D ω').term T := by simpa [Interaction.piece,f.dIndex] using eq
    simp [term]
  · push Not at live
    simp [live.1,live.2]

theorem near_gaps_congr {F : Region L} {ω ω' : Disorder} (agree : Agree o f.radius F ω ω')
    (r : ℕ) (s u : Config L) (same : ∀ i ∉ F, s i = u i) :
    frozenEnergy (pad r F) (nearEnergy ω o (f.D ω) r) s -
      frozenEnergy (pad r F) (nearEnergy ω o (f.D ω) r) u =
    frozenEnergy (pad r F) (nearEnergy ω' o (f.D ω') r) s -
      frozenEnergy (pad r F) (nearEnergy ω' o (f.D ω') r) u := by
  let B := pad r F
  have ss : ∀ i ∉ F, splice B s 0 i = splice B u 0 i := fun i hi => by simp [splice,same i hi]
  have bare := bare_gap_congr (agree.mono le_rfl (by dsimp only [radius]; omega)) _ _ ss
  have sh := f.dReads.short r
  have di (v) : ((f.D v).short r).Intervals := intervals_select (f.dIntervals v) _
  have dw (v S) (nz : ((f.D v).short r).term S ≠ 0) : S.card ≤ fullInheritedCollar t k :=
    f.dWidth v S (fun z => nz (by simp [Interaction.short,Interaction.select,z]))
  have diag := sh.energy_gap f.dIndex di dw (agree.mono le_rfl (by dsimp only [radius]; omega)) _ _ ss
  change bareEnergy ω o _+_-(bareEnergy ω o _+_) = bareEnergy ω' o _+_-(bareEnergy ω' o _+_)
  dsimp only [B] at bare diag
  linarith only [bare,diag]

/-- The joined inverse has the same footprint rule as the accepted numerator.
The output support contains the near collar of every contributing word. -/
theorem generator_reads {b : ℕ} (r W : ℕ) (g : ℝ) (old : LocalMarks P o L)
    (rad : f.radius ≤ b) (mask : f.reference.collar+old.radius ≤ b) :
    Reads o b (fun ω => inverseBank (f.reference.energy ω) (nearEnergy ω o (f.D ω) r) g
      f.reference.collar r W (old.mask ω) (f.D ω) (f.X ω) (f.xIndex ω)) := by
  let V := fun ω => accepted (f.reference.energy ω) g f.reference.collar (old.mask ω) ((f.X ω).short W).offPart
  have idx (ω) : (V ω).region = id := f.xIndex ω
  have bread : f.bankRadius ≤ b := by dsimp only [radius] at rad; omega
  have vr : Reads o b V := (trial_reads (g:=g) ((f.xReads.mono bread).short W) f.gapReads rad mask).1
  intro ω ω' S agree
  simp only [Interaction.piece,inverseBank,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : T = S
  · subst T
    simp only
    have sub : F ⊆ pad r F := fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩
    apply bank_term_eq_on (far:=farBank (f.D ω) r F) (far':=farBank (f.D ω') r F) ((f.dIndex ω).trans (f.dIndex ω').symm) _ _ (F:=F)
    · rintro s u ⟨j,out,ne⟩
      have supp := (V ω).supported F
      rw [idx] at supp
      exact HeavyTail.apply_eq_zero_of_commute_z _ j (supp j out (pauli 2)).symm s u ne
    · intro fit
      have src := vr F (agree.mono (sub.trans fit) le_rfl)
      simpa only [Interaction.piece,idx,id_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using src
    · intro fit
      exact f.near_gaps_congr (agree.mono (sub.trans fit) rad) r
    · intro j fit
      change (f.D ω).region j ⊆ S at fit
      rw [f.dIndex] at fit
      have eq := f.dReads j (agree.mono fit bread)
      have term : (f.D ω).term j = (f.D ω').term j := by simpa [piece,f.dIndex] using eq
      simp [farBank,FullVolumeResponse.touching,Interaction.long,Interaction.select,f.dIndex,term]
  · simp [h]

end Family
end ImbrieModel.Multiscale.FullVolume
