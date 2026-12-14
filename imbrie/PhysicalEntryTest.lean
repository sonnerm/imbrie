import imbrie.InitialStep
import imbrie.FreshPaths
import imbrie.Stopping

/-! # Entrywise tests on the actual physical Hamiltonian after repair -/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImbrieModel.Multiscale

private theorem outside_entry {L : ℕ} {R : Finset (Fin L)} {X : Op L}
    (supp : MFI.SupportedOn R X) {s u : Config L} {i : Fin L}
    (out : i ∉ R) (flip : s i ≠ u i) : X s u = 0 := by
  have loc := WeakLink.localize_eq_of_commute X R fun j hj Q => (supp j hj Q).symm
  have entry := congrFun (congrFun loc s) u
  have diff : ¬∀ j ∉ R, s j = u j := fun h => flip (h i out)
  simpa [localize,diff] using entry.symm

/-- Any flipped clear site kills every pending core matrix element. The
sum of absolute entries in the remaining interaction pays only one local
strength, even if a proposal selects a sample-dependent subset of terms. -/
theorem ScaleClass.clear_physical_entries {P γ t} {p : Prices t} {o L k}
    (x : ScaleClass P γ t p o L k) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂law P, ∀ (s u : Config L) (i : Fin L), s i ≠ u i → Clear (x.paid ω) i →
      inEigenbasis (x.U ω) (boxHam γ ω o L) s u = (x.remainder ω).total s u ∧
      (∑ h, ‖(x.remainder ω).term h s u‖) ≤ p.strength k := by
  filter_upwards [x.form,x.reserved,x.residual] with ω form res rem s u i flipped clear
  have ne : s ≠ u := fun eq => flipped (congrFun eq i)
  have core : (x.pending ω).total s u = 0 := by
    rw [Interaction.total,Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro h _
    by_cases zero : (x.pending ω).term h = 0
    · simp [zero]
    obtain ⟨I,active,inside⟩ := res h zero
    obtain ⟨J,paid,within⟩ := x.covered ω I active
    exact outside_entry ((x.pending ω).supported h) (fun hi => clear J paid (within (inside hi))) flipped
  refine ⟨by rw [form,Matrix.add_apply,Matrix.add_apply,diagonal_apply_ne _ ne,core,zero_add,zero_add],?_⟩
  have mass := rem.2.unweighted (mul_nonneg (p.floor_pos.le.trans (p.floor_le _)) ht)
  apply (Finset.sum_le_sum (g := fun h => if i ∈ (x.remainder ω).region h then
      (x.remainder ω).weight 0 h else 0) ?_).trans (mass i)
  intro h _
  by_cases hit : i ∈ (x.remainder ω).region h
  · simpa [hit,Interaction.weight] using entry_le_norm ((x.remainder ω).term h) s u
  · simp [hit,outside_entry ((x.remainder ω).supported h) hit flipped]

/-- In the actual attained first frame every transition flipping just one
clear spin satisfies the scheduled ratio up to degree four, simultaneously
for all spectator labels. It holds also after summing absolute numerators,
so cancellations play no role. -/
theorem first_clear_flip_pass {P : DisorderLaw} {γ t ext : ℝ} {o : ℤ} {L : ℕ}
    (ht : 0 ≤ t) (x : ScaleClass P γ t (firstPrices t ext) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L) :
    ∀ᵐ ω ∂law P, ∀ (i : Fin L) (s : Config L) (d : ℕ), d ≤ 4 → Clear (x.paid ω) i →
      let budget := Real.exp (-(firstPrices t ext).gain*t*d) * |x.energy ω s - x.energy ω (flip s i)|
      ‖inEigenbasis (x.U ω) (boxHam γ ω o L) s (flip s i)‖ ≤ budget ∧
      (∑ h, ‖(x.remainder ω).term h s (flip s i)‖) ≤ budget := by
  filter_upwards [x.clear_physical_entries ht] with ω entries i s d degree clear
  dsimp only
  have flipped : s i ≠ flip s i i := by
    rw [flip_same]
    generalize s i=a
    fin_cases a <;> decide
  obtain ⟨form,bound⟩ := entries s (flip s i) i flipped clear
  rw [paid] at clear
  have pass : ¬SiteResonant (Real.exp (-t/20)) ω (o+(i.val:ℤ)) := by
    intro bad
    obtain ⟨I,hI,hi⟩ := firstCollarComponents_cover_resonant bad
    exact clear I hI hi
  have gap := gap_le_of_not_siteResonant pass s
  rw [energy,firstInstalled_clear_flip_gap γ _ o ω s i clear]
  have strength : (firstPrices t ext).strength 1 ≤
      Real.exp (-(firstPrices t ext).gain*t*d) * Real.exp (-t/20) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num [firstPrices]
    have small : (d:ℝ) ≤ 4 := by exact_mod_cast degree
    nlinarith only [ht,mul_nonneg ht (sub_nonneg.mpr small)]
  have total := bound.trans (strength.trans (mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le))
  refine ⟨?_,total⟩
  rw [form,Interaction.total,Matrix.sum_apply]
  exact (norm_sum_le ..).trans total

end ImbrieModel.Multiscale
