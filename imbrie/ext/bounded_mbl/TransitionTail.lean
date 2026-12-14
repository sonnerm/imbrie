import imbrie.ext.bounded_mbl.DressedTransition
import imbrie.ext.bounded_mbl.InteractionNorm

/-! # Physical commutator cost of the discarded part of a transition -/

open MBL Matrix MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL
namespace Interaction

variable {L : ℕ} {ι : Type*} [Fintype ι]

/-- The XXZ field and outgoing bond at each site. -/
def physical (J Δ : ℝ) (ω : Disorder) (o L : ℕ) : Interaction L (Fin L) where
  region k := ball k 1
  term k := (ω (o+k.val) : ℂ) • siteOp k (pauli 2) + cutBond J Δ k
  supported k := by
    simpa only [localize_add,localize_smul,localize_ball_siteOp,localize_cutBond] using
      MFI.supportedOn_localize (ball k 1) ((ω (o+k.val) : ℂ) • siteOp k (pauli 2) + cutBond J Δ k)

theorem physical_bounded (J Δ : ℝ) (ω : Disorder) (o L : ℕ)
    (fields : ∀ k : Fin L, |ω (o+k.val)| ≤ 1) :
    (physical J Δ ω o L).Bounded 0 (3*(1+2*|J|+|Δ|)) := by
  let H := physical J Δ ω o L
  intro i
  have normTerm (k : Fin L) : ‖H.term k‖ ≤ 1+2*|J|+|Δ| := by
    have field : ‖(ω (o+k.val) : ℂ) • siteOp k (pauli 2)‖ ≤ 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul (fields k) (Anderson.norm_siteOp_pauli_le k 2) (norm_nonneg _) zero_le_one).trans_eq (by ring)
    exact (norm_add_le ..).trans ((add_le_add field (norm_cutBond_le J Δ k)).trans_eq (by ring))
  change (∑ k, if i ∈ ball k 1 then H.weight 0 k else 0) ≤ _
  simp only [weight,zero_mul,Real.exp_zero,one_mul]
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (fun k : Fin L => i ∈ ball k 1) = ball i 1 := by
    ext k; simp [ball,and_comm]
  rw [eq]
  simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat] using
    sum_local_norm_le H.term i 1 (by positivity) normTerm

/-- The cost of a commutator with a supported observable is proportional
to the number of sites in its support, uniformly in the chain length. -/
theorem physical_commutator_le (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (fields : ∀ k : Fin L, |ω (o+k.val)| ≤ 1) {S : Finset (Fin L)} {X : Op L}
    (supp : MFI.SupportedOn S X) :
    let H := boxHam J Δ ω o L
    ‖H*X-X*H‖ ≤ (6*(1+2*|J|+|Δ|))*(S.card*‖X‖) := by
  let K := physical J Δ ω o L
  have hit := touch_sum (physical_bounded J Δ ω o L fields) S
  change (∑ k, if Disjoint S (K.region k) then 0 else K.weight 0 k) ≤ _ at hit
  have hit' : (∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (K.region k) S), ‖K.term k‖) ≤ S.card*(3*(1+2*|J|+|Δ|)) := by
    rw [Finset.sum_filter]
    simpa only [weight,zero_mul,Real.exp_zero,one_mul,disjoint_comm,ite_not] using hit
  have h := norm_commutator_sum_touching K.term K.region K.supported supp
  change ‖(∑ k,K.term k)*X-X*(∑ k,K.term k)‖ ≤ _
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hit' (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg X)).trans_eq ?_)
  ring

/-- Given an expansion of the discarded transition into long pieces,
its norm and its physical commutator both have exponentially small bounds.
The second bound uses half the available exponent for the support size. -/
theorem physical_tail_bounds (E : Interaction L ι) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (fields : ∀ k : Fin L, |ω (o+k.val)| ≤ 1) {μ : ℝ} (hm : 0 < μ) (r : ℕ)
    (long : ∀ x, E.term x ≠ 0 → r ≤ (E.region x).card) :
    let b := ∑ x, E.weight μ x
    let H := boxHam J Δ ω o L
    ‖E.total‖ ≤ Real.exp (-μ*r)*b ∧
      ‖H*E.total-E.total*H‖ ≤ 6*(1+2*|J|+|Δ|)*(Real.exp (-(μ/2)*r)*(b/(μ/2))) := by
  let H := boxHam J Δ ω o L
  have est (v : ℝ) (hv : 0 ≤ v) (x : ι) :
      ‖E.term x‖ ≤ Real.exp (-v*r)*E.weight v x := by
    by_cases zero : E.term x=0
    · simp [weight,zero]
    simpa only [weight,zero_mul,Real.exp_zero,one_mul,sub_zero] using E.long_weight_le hv x (long x zero)
  constructor
  · refine (norm_sum_le ..).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => est μ hm.le x
  change ‖H*E.total-E.total*H‖ ≤ _
  rw [total,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  simp only [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  refine (physical_commutator_le J Δ ω o fields (E.supported x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p := mul_le_mul_of_nonneg_left (est (μ/2) (by positivity) x) (Nat.cast_nonneg (E.region x).card : (0:ℝ) ≤ _)
  refine p.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [show μ-μ/2=μ/2 by ring] using card_weight (show μ/2 < μ by linarith) E x

end Interaction
end BoundedMBL
