import imbrie.ext.relations.ImbrieFromLIOM
import imbrie.ext.properties.light_cone.Basic

noncomputable section
open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.BHInverse

theorem inverse_tail {L : ℕ} (V : unitaryGroup (Config L) ℂ) {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b)
    (h : ∀ i a r, tail (star V) i a r ≤ c * Real.exp (-b*r))
    (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail V i a r ≤ (4*c/(1-Real.exp (-b))) * Real.exp (-b*r) := by
  let q := Real.exp (-b)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have est := observableTail_le_sum (star V) i (R := 0) (r := r) (Nat.zero_le r)
    (fun j => 2*c*q^(depth i j 0)) (by
      intro j hj u
      have hh := h j u (depth i j 0)
      have ee : Real.exp (-b * (depth i j 0 : ℝ)) = q^(depth i j 0) := by
        dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [ee] at hh
      nlinarith) (localize_ball_siteOp i 0 (pauli a))
    (by simpa [MFI.opNorm_eq] using Anderson.norm_siteOp_pauli_le i a)
  have ident : observableTail (star V) i (siteOp i (pauli a)) r = tail V i a r := by
    simp [observableTail,tail,lbit,inEigenbasis]
  rw [ident] at est
  have sum := sum_depth_pow_le i (R := 0) (r := r) (Nat.zero_le r) hq hq1
  simp only [Nat.sub_zero] at sum
  calc
    _ ≤ ∑ j ∈ (ball i r)ᶜ, 2*c*q^(depth i j 0) := est
    _ = (2*c)*(∑ j ∈ (ball i r)ᶜ, q^(depth i j 0)) := by rw [Finset.mul_sum]
    _ ≤ (2*c)*(2*(q^r/(1-q))) := mul_le_mul_of_nonneg_left sum (by positivity)
    _ = _ := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      have e : (r : ℝ) * -b = -b * r := by ring
      rw [e]
      ring

end ImbrieModel.BHInverse
