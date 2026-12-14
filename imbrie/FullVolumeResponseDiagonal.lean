import imbrie.FullVolumeResponsePhysical
import imbrie.FullVolumeResponseRemainder
import imbrie.ClearGeneratorField

/-! # Near and far diagonal costs on a clear field fiber -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolume

open FiniteOrder FullVolumeInverse Interaction

variable {L : ℕ}

/-- The near energy changes only by the one bare field and the measured
response of the cutoff diagonal. It can be evaluated at frozen labels. -/
theorem nearEnergy_secant {o : ℤ} {paid : Disorder → Hulls L}
    {D : Disorder → Interaction L (Region L)} {μ e : ℝ}
    (resp : BankResponse o paid D μ e) (μ0 : 0 ≤ μ)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (r : ℕ) (s : Config L)
    (hx : Clear (paid (vary ω (o+i.val) x)) i) (hy : Clear (paid (vary ω (o+i.val) y)) i) :
    |nearEnergy (vary ω (o+i.val) x) o (D (vary ω (o+i.val) x)) r s-
      nearEnergy (vary ω (o+i.val) y) o (D (vary ω (o+i.val) y)) r s| ≤ (1+e)*|x-y| := by
  let f := vary ω (o+i.val)
  have sb : |spinSign (s i)| = 1 := by
    generalize s i = v
    fin_cases v <;> norm_num [spinSign]
  have base : |bareEnergy (f x) o s-bareEnergy (f y) o s| = |x-y| := by
    change |bareEnergy (vary ω (o+i.val) x) o s-bareEnergy (vary ω (o+i.val) y) o s| = _
    rw [bare_field_sub,abs_mul,sb,mul_one]
  have short := ((resp.short r).weaken_weight μ0).energy_secant le_rfl ω i x y s hx hy
  change |(bareEnergy (f x) o s+((D (f x)).short r).energy s)-
    (bareEnergy (f y) o s+((D (f y)).short r).energy s)| ≤ _
  rw [show (bareEnergy (f x) o s+((D (f x)).short r).energy s)-
    (bareEnergy (f y) o s+((D (f y)).short r).energy s) =
    (bareEnergy (f x) o s-bareEnergy (f y) o s)+
    (((D (f x)).short r).energy s-((D (f y)).short r).energy s) by ring]
  exact (abs_add_le ..).trans ((add_le_add base.le short).trans_eq (by ring))

/-- The long touching diagonal has the same exponential weight gain
under resampling as a long source. Restricting to the touched terms adds
no volume factor to the grouped response. -/
theorem farBank_weighted_secant (D E : Interaction L (Region L))
    (idxD : D.region = id) (idxE : E.region = id) (r : ℕ) (F : Region L)
    {μ ν : ℝ} (weak : ν ≤ μ) :
    weightedMass ((farBank D r F).difference (farBank E r F)
      (farBank_regions D E idxD idxE r F)) ν ≤
      Real.exp (-(μ-ν)*r)*responseMass μ D E := by
  have base := BankResponse.long_weight_responseMass D E r weak
  apply le_trans _ base
  have idxD' : (D.long r).region = id := idxD
  have idxE' : (E.long r).region = id := idxE
  unfold weightedMass Interaction.totalMass responseMass
  apply Finset.sum_le_sum
  intro S _
  have coreD : (D.long r).piece S = (D.long r).term S := by simp [Interaction.piece,idxD']
  have coreE : (E.long r).piece S = (E.long r).term S := by simp [Interaction.piece,idxE']
  by_cases hn : Disjoint F S
  · simp only [farBank,FullVolumeResponse.touching,Interaction.select,Interaction.difference,
      Interaction.weight,idxD',idxE',id_eq,hn,not_true_eq_false,ite_false,sub_self,norm_zero,mul_zero]
    positivity
  · simp only [farBank,FullVolumeResponse.touching,Interaction.select,Interaction.difference,
      Interaction.weight,idxD',idxE',id_eq,hn,not_false_eq_true,ite_true,coreD,coreE]
    exact le_rfl

end ImbrieModel.Multiscale.FullVolume
