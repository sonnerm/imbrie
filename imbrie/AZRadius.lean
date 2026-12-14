import imbrie.AJGood
import imbrie.BirthRecords

noncomputable section
open scoped Classical
namespace ImbrieModel.AZRadius
open Birth.Geometry Birth.Records

theorem radius_le (Q : Ival) (w : Disorder) (unit : AJGood.UnitBox w) :
    radius Q w ≤ Real.sqrt (3*(Q.len:ℝ)+1) := by
  apply Real.sqrt_le_sqrt
  have sq {r : ℝ} (h : |r| ≤ 1) : r^2 ≤ 1 := by
    rw [← sq_abs, sq]; exact (mul_le_mul h h (abs_nonneg r) zero_le_one).trans_eq (one_mul 1)
  have a := Finset.sum_le_sum (s := Q.sites) (fun z _ =>
    add_le_add (sq (unit.2.1 z)) (sq (unit.1 z)))
  have b := Finset.sum_le_sum (s := Finset.Icc (Q.lo-1) Q.hi) (fun z _ => sq (unit.2.2 z))
  have c : Q.sites.card = Q.len := by simp [Ival.sites,Int.card_Icc,Ival.hi,Ival.len]; omega
  have e : (Finset.Icc (Q.lo-1) Q.hi).card = Q.len+1 := by
    simp [Int.card_Icc,Ival.hi,Ival.len]; omega
  simp only [Finset.sum_const,c,e,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at a b
  linarith only [a, b]

end ImbrieModel.AZRadius
