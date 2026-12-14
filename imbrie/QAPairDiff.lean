import imbrie.QAPairChange
import imbrie.QFEcBox

/-! # One coordinate can only change a single summand of any radius or energy -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {e : CD.Key} {x y : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}

theorem sum_single {ι : Type} (s : Finset ι) (f : ι → ℤ) (hf : Function.Injective f)
    (z : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ i ∈ s, if z = f i then d else 0) ≤ d := by
  by_cases he : ∃ i ∈ s, z = f i
  · obtain ⟨i, hi, rfl⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj =>
      ite_eq_right (fun h => hj (hf h.symm))), ite_eq_left rfl]
  · exact (Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => he ⟨i,hi,h⟩))).trans_le hd

theorem Only.radius (h : Only x y k) (I : Ival) :
    |Birth.Records.radius I (QPRLT1.ofBox e y) - Birth.Records.radius I (QPRLT1.ofBox e x)| ≤
      |x k - y k| := by
  refine (QFEcBox.radius_sub_le _ _ _).trans ?_
  simp only [Finset.sum_add_distrib, h.field, h.tr, h.bond]
  rw [← total x y k]
  exact add_le_add (add_le_add (sum_single _ id Function.injective_id _ (pay_nonneg _ _ _ _))
    (sum_single _ id Function.injective_id _ (pay_nonneg _ _ _ _)))
    (sum_single _ id Function.injective_id _ (pay_nonneg _ _ _ _))

theorem ss (b : Fin 2) : |spinSign b| = 1 := by unfold spinSign; split <;> simp
theorem sl {L : ℕ} (s : Config L) (k : Fin (L+1)) : |leftSpin s k| = 1 := by
  induction k using Fin.cases <;> simp [leftSpin, ss]
theorem sr {L : ℕ} (s : Config L) (k : Fin (L+1)) : |rightSpin s k| = 1 := by
  induction k using Fin.lastCases <;> simp [rightSpin, ss]

theorem Only.energy (h : Only x y k) {L : ℕ} (s : Config L) :
    |bareEnergy (QPRLT1.ofBox e y) 0 s - bareEnergy (QPRLT1.ofBox e x) 0 s| ≤ |x k-y k| := by
  unfold bareEnergy
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  simp only [zero_add, ← sub_mul, abs_mul, ss, sl, sr, mul_one, h.field, h.bond]
  rw [← total x y k]
  refine add_le_add ((sum_single _ (fun i : Fin L => (i.val : ℤ)) ?_ k.1.1
    (pay_nonneg x y k 0)).trans (le_add_of_nonneg_right (pay_nonneg _ _ _ _)))
    (sum_single _ (fun i : Fin (L+1) => (i.val : ℤ) - 1) ?_ k.1.1 (pay_nonneg x y k 2))
  · intro i j hij
    dsimp only at hij
    exact Fin.ext (by omega)
  · intro i j hij
    dsimp only at hij
    exact Fin.ext (by omega)

end QAPair
