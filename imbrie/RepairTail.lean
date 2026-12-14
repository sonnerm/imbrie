import imbrie.ParallelRepair
import imbrie.ext.relations.ImbrieFromLIOM

/-! # Spatial tails of the common repaired frame -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.ParallelRepair

variable {L : ℕ}

theorem repaired_tail (W : unitaryGroup (Config L) ℂ) (ls : List (Fin L))
    (g : Fin L → unitaryGroup (Config L) ℂ)
    (ctrl : ∀ i ∈ ls, ControlledOn {i} (ball i 1) (g i).val)
    (comm : ∀ i ∈ ls, ∀ j ∈ ls, Commute (g i) (g j))
    {B ν : ℝ} (hB : 0 ≤ B) (hν : 0 < ν)
    (localW : ∀ j p d, observableTail W j (siteOp j (pauli p)) d ≤
      B * Real.exp (-ν*d)) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail ((ls.map g).prod * W) i a r ≤
      (2 + 4*B/(1-Real.exp (-ν))) * Real.exp (2*ν) * Real.exp (-ν*r) := by
  classical
  let S := (ls.map g).prod
  let X := lbit S i a
  have site : MFI.SupportedOn {i} (siteOp i (pauli a)) :=
    fun j hj P => Anderson.siteOp_commute (by simpa using hj) P _
  have invS : S⁻¹ = (ls.reverse.map (fun j => (g j)⁻¹)).prod := by
    simp [S, List.prod_inv_reverse, List.map_reverse, List.map_map, Function.comp_def]
  have supp : MFI.SupportedOn (ball i 2) X := by
    have h := product_supported ls.reverse (fun j => (g j)⁻¹)
      (fun j hj => (ctrl j (by simpa using hj)).star.support)
      (fun j hj k hk => (comm j (by simpa using hj) k (by simpa using hk)).inv_left.inv_right) site
    rw [← invS, show S⁻¹ = star S from rfl] at h
    simpa only [pad, Finset.singleton_biUnion, inEigenbasis, Unitary.coe_star, star_star, X, lbit]
      using h
  have normX : opNorm X ≤ 1 := by
    rw [MFI.opNorm_eq]
    change ‖star S.val * siteOp i (pauli a) * S.val‖ ≤ 1
    rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    exact Anderson.norm_siteOp_pauli_le i a
  have eq : tail (S*W) i a r = observableTail (star W) i X r := by
    simp only [tail, observableTail, inEigenbasis, X, lbit, Submonoid.coe_mul, star_mul,
      Unitary.coe_star, star_star, Matrix.mul_assoc]
  let q := Real.exp (-ν)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  have price : 0 ≤ 4*B/(1-q) := div_nonneg (by positivity) (sub_pos.mpr hq).le
  have pow (d : ℕ) : q^d = Real.exp (-ν*d) := by
    rw [show q = Real.exp (-ν) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  rw [← show S = (ls.map g).prod from rfl, eq]
  by_cases big : 2 ≤ r
  · have fix := WeakLink.localize_eq_of_commute X (ball i 2) fun j hj P => (supp j hj P).symm
    have h := observableTail_le_sum (star W) i big (fun j => (2*B)*q^(depth i j 2))
      (fun j _ p => by
        rw [pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [observableTail_siteOp] using localW j p (depth i j 2)) fix normX
    rw [← Finset.mul_sum] at h
    have sum := sum_depth_pow_le i big hq0.le hq
    have bound := h.trans (mul_le_mul_of_nonneg_left sum (by positivity))
    have qp : q^(r-2) = Real.exp (2*ν) * Real.exp (-ν*r) := by
      rw [pow, ← Real.exp_add, Nat.cast_sub big]
      congr 1; push_cast; ring
    rw [qp] at bound
    refine bound.trans ?_
    calc
      _ = (4*B/(1-q)) * Real.exp (2*ν) * Real.exp (-ν*r) := by ring
      _ ≤ _ := by dsimp [q]; gcongr; linarith
  · have easy : observableTail (star W) i X r ≤ 2 := eq ▸ WeakLink.tail_le_two (S*W) i a r
    refine easy.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have hr : (r : ℝ) ≤ 2 := by exact_mod_cast (le_of_not_ge big)
    have ex : 1 ≤ Real.exp (2*ν + -ν*r) := Real.one_le_exp (by nlinarith)
    calc
      (2:ℝ) ≤ 2 + 4*B/(1-q) := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) ex

end ImbrieModel.ParallelRepair
