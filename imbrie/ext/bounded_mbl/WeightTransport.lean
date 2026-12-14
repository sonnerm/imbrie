import imbrie.ext.bounded_mbl.LocalConjugation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Transport of the total weighted mass of a local observable -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Total absolute weighted mass. For an observable anchored at one site this
is its sitewise mass there, including all terms of its expansion. -/
def totalMass (B : Interaction L κ) (μ : ℝ) := ∑ y, B.weight μ y

private def sizeMoment (B : Interaction L κ) (μ : ℝ) :=
  ∑ y, ((B.region y).card : ℝ)*B.weight μ y

theorem totalMass_nonneg (B : Interaction L κ) (μ : ℝ) : 0 ≤ totalMass B μ :=
  Finset.sum_nonneg fun _ _ => weight_nonneg ..

private theorem moment_nonneg (B : Interaction L κ) (μ : ℝ) : 0 ≤ sizeMoment B μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg ..)

private theorem bracket_mass_le {A : Interaction L ι} (B : Interaction L κ) {μ a : ℝ}
    (hm : 0 ≤ μ) (bound : A.Bounded μ a) :
    totalMass (A.bracket B) μ ≤ 2*a*sizeMoment B μ := by
  rw [totalMass,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑ y, (2*B.weight μ y)*∑ x, if Disjoint (B.region y) (A.region x) then 0 else A.weight μ x := by
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      by_cases dis : Disjoint (B.region y) (A.region x)
      · have eq := (commute_supported_disjoint (A.supported x) (B.supported y) dis.symm).eq
        simp [bracket,weight,dis,eq]
      · simp only [dis,ite_false]
        exact (bracket_weight_le A B hm x y).trans_eq (by ring)
    _ ≤ ∑ y,(2*B.weight μ y)*((B.region y).card*a) := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (touch_sum bound _) (mul_nonneg (by norm_num) (weight_nonneg ..))
    _ = _ := by
      rw [sizeMoment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

private theorem moving_deriv (B : Interaction L κ) (μ a t : ℝ) :
    HasDerivAt (fun z => totalMass B (μ-2*a*z)) (-2*a*sizeMoment B (μ-2*a*t)) t := by
  unfold totalMass sizeMoment
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro y _
  let c : ℝ := (B.region y).card
  have lin := ((hasDerivAt_const t μ).sub ((hasDerivAt_id t).const_mul (2*a))).mul_const c
  convert lin.exp.mul_const ‖B.term y‖ using 1 <;> dsimp [weight,id]
  ring

private def coeff (n : ℕ) (t : ℝ) := t^n/n.factorial

private theorem coeff_deriv (n : ℕ) (t : ℝ) : HasDerivAt (coeff (n+1)) (coeff n t) t := by
  unfold coeff
  convert (hasDerivAt_pow (n+1) t).div_const ((n+1).factorial : ℝ) using 1
  simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

private def partialMass (A : Interaction L ι) (B : Interaction L κ) (μ a : ℝ) (N : ℕ) (t : ℝ) :=
  ∑ n ∈ Finset.range (N+1), coeff n t*totalMass (nested A B n) (μ-2*a*t)

private theorem moving_partial_deriv (A : Interaction L ι) (B : Interaction L κ) {μ a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ μ-2*a*t) (hA : A.Bounded μ a) (N : ℕ) :
    ∃ v, HasDerivAt (partialMass A B μ a N) v t ∧
      v ≤ -(2*a)*coeff N t*sizeMoment (nested A B N) (μ-2*a*t) := by
  induction N with
  | zero =>
    refine ⟨-2*a*sizeMoment (nested A B 0) (μ-2*a*t),?_,?_⟩
    · have eq : partialMass A B μ a 0 = (fun z => totalMass (nested A B 0) (μ-2*a*z)) := by
        funext z; simp [partialMass,coeff]
      rw [eq]; exact moving_deriv (nested A B 0) μ a t
    · simp [coeff]
  | succ n ih =>
    obtain ⟨v,hv,le⟩ := ih
    let w := μ-2*a*t
    have ht' : 0 ≤ coeff n t := by unfold coeff; positivity
    have hwa := hA.weaken (sub_le_self μ (by positivity : 0 ≤ 2*a*t))
    have bound : totalMass (nested A B (n+1)) w ≤ 2*a*sizeMoment (nested A B n) w := by
      have fi : wordFintype (ι := ι) (κ := κ) (n+1) = (inferInstance : Fintype (ι × Word ι κ n)) := Subsingleton.elim .. 
      rw [fi]
      exact bracket_mass_le (nested A B n) hm hwa
    have last := (coeff_deriv n t).mul (moving_deriv (nested A B (n+1)) μ a t)
    have d := hv.add last
    have eq : partialMass A B μ a (n+1) = partialMass A B μ a n +
        coeff (n+1) * (fun z => totalMass (nested A B (n+1)) (μ-2*a*z)) := by
      funext z; exact Finset.sum_range_succ _ (n+1)
    rw [← eq] at d
    refine ⟨_,d,?_⟩
    change v+(coeff n t*totalMass (nested A B (n+1)) w+
        coeff (n+1) t*(-2*a*sizeMoment (nested A B (n+1)) w)) ≤ _
    change v ≤ -(2*a)*coeff n t*sizeMoment (nested A B n) w at le
    change _ ≤ -(2*a)*coeff (n+1) t*sizeMoment (nested A B (n+1)) w
    linarith only [le,mul_le_mul_of_nonneg_left bound ht']

/-- Conjugation spends at most twice the generator strength in spatial
weight for the total mass of an observable. The estimate has unit prefactor,
so it can be composed across arbitrarily many rotations. -/
theorem conjugation_mass_transport (A : Interaction L ι) (B : Interaction L κ) {μ a : ℝ}
    (ha : 0 ≤ a) (room : 2*a ≤ μ) (hA : A.Bounded μ a) :
    let m (n : ℕ) := totalMass (nested A B n) (μ-2*a)/n.factorial
    Summable m ∧ ∑' n, m n ≤ totalMass B μ := by
  let m (n : ℕ) := totalMass (nested A B n) (μ-2*a)/n.factorial
  have sums (k : ℕ) : ∑ n ∈ Finset.range k, m n ≤ totalMass B μ := by
    cases k with
    | zero => simpa using totalMass_nonneg B μ
    | succ N =>
      let F := partialMass A B μ a N
      have dec (t : ℝ) (mem : t ∈ Set.Icc (0:ℝ) 1) : ∃ v, HasDerivAt F v t ∧ v ≤ 0 := by
        obtain ⟨v,d,hv⟩ := moving_partial_deriv A B ha mem.1
          (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr mem.2),room] : 0 ≤ μ-2*a*t) hA N
        refine ⟨v,d,hv.trans ?_⟩
        have hc : 0 ≤ coeff N t := by unfold coeff; positivity [mem.1]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc) (moment_nonneg ..)
      have anti : AntitoneOn F (Set.Icc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc ..)
          (fun t ht => (dec t ht).choose_spec.1.continuousAt.continuousWithinAt)
          (fun t ht => (dec t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(dec t (interior_subset ht)).choose_spec.1.deriv]; exact (dec t (interior_subset ht)).choose_spec.2)
      have p : F 1 ≤ F 0 := anti (by simp) (by simp) zero_le_one
      have init : F 0=totalMass B μ := by
        have fi : wordFintype (ι := ι) (κ := κ) 0 = (inferInstance : Fintype κ) := Subsingleton.elim .. 
        simp only [F,partialMass,coeff,mul_zero,sub_zero]
        rw [Finset.sum_eq_single 0]
        · simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
          rw [fi]; rfl
        · intro j _ ne; simp [zero_pow ne]
        · simp
      rw [init] at p
      simpa only [F,partialMass,coeff,one_pow,mul_one,one_div,← div_eq_inv_mul,m] using p
  have hs := summable_of_sum_range_le (f := m) (fun n => div_nonneg (totalMass_nonneg ..) (by positivity)) sums
  exact ⟨hs,hs.tsum_le_of_sum_range_le sums⟩

end BoundedMBL.Interaction
