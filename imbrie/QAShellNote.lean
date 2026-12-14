import imbrie.QAGaugeWindowFresh
import imbrie.QAShellEffect

/-! # Transport from the principal distance to a letter profile -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAShell
variable {L t n : ℕ} {κ : Type} {W W' ε D F : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv ψ : κ → ℝ} {s : Fin L}

def note (W ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (w : ℝ) (t : ℕ) (s : Fin L) :=
  |w| * ε ^ (157 * (t:ℝ)) * effect W ε S φ dv t s

theorem write_note (he : 0 < ε) (w : ℝ) :
    note W ε S φ dv w t s = QAGauge.pay W ε 157 S φ dv w t s := by
  unfold note effect QAGauge.pay
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hx : max (max (t:ℝ) (0:ℕ)) (φ c s) = t + max 0 (φ c s - (t:ℝ)) := by
    rw [Nat.cast_zero,max_eq_left (Nat.cast_nonneg _),add_max,add_zero,add_sub_cancel]
  unfold QPS2.env
  rw [hx,mul_add,Real.rpow_add he]
  ring

theorem transport (he : 0 < ε) (hu : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (hw : 0 ≤ W) (hf : 0 ≤ F) (hD : 0 ≤ D)
    (hpay : W * F * ε ^ (-(157 * D)) ≤ W' / 8)
    (hm : ∀ c ∈ S, ψ c ≤ max (t:ℝ) (φ c s + D)) (w : ℝ) :
    F * note W ε S φ dv w t s ≤
      1/8 * ∑ c ∈ S, QPS2.env W' ε 157 w t 0 (ψ c) * dv c := by
  rw [write_note he,QAGauge.pay,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← mul_assoc,← mul_assoc (1/8 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (hd c)
  let a := max (max (t:ℝ) (0:ℕ)) (φ c s)
  let b := max (max (t:ℝ) (0:ℕ)) (ψ c)
  have ht : b ≤ a + D := by
    have h1 : max (t:ℝ) (0:ℕ) ≤ a + D := (le_max_left ..).trans (le_add_of_nonneg_right hD)
    exact max_le h1 ((hm c hc).trans (max_le ((le_max_left ..).trans h1)
      (add_le_add (le_max_right ..) le_rfl)))
  have hh : ε ^ (157*a) ≤ ε ^ (-(157*D)) * ε ^ (157*b) := by
    rw [← Real.rpow_add he]
    exact Real.rpow_le_rpow_of_exponent_ge he hu (by linarith)
  calc
    _ ≤ F * (W * |w| * (ε ^ (-(157*D)) * ε ^ (157*b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) hf
    _ = W * F * ε ^ (-(157*D)) * (|w| * ε ^ (157*b)) := by ring
    _ ≤ W'/8 * (|w| * ε ^ (157*b)) := mul_le_mul_of_nonneg_right hpay (by positivity)
    _ = _ := by unfold QPS2.env b; ring

end QAShell
