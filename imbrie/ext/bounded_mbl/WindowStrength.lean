import imbrie.ext.bounded_mbl.SpectatorShell

/-! # Sitewise strength of a family of collared generators -/

open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

variable {L : ℕ} {ι : Type*} [Fintype ι]

private theorem ball_card_exact (c : Fin L) (r : ℕ) :
    (ball c r).card = min (c.val+r) (L-1)+1-(c.val-r) := by
  let p : Fin L := ⟨c.val-r,by have := c.isLt; omega⟩
  let t : Fin L := ⟨min (c.val+r) (L-1),by have := c.isLt; omega⟩
  have eq : ball c r = Finset.Icc p t := by
    ext j
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_iff_val_le_val,p,t]
    have := j.isLt
    omega
  rw [eq,Fin.card_Icc]

theorem ball_collar_card (c : Fin L) (r d : ℕ) :
    (ball c (r+d)).card ≤ (ball c r).card+2*d := by
  rw [ball_card_exact,ball_card_exact]
  omega

private theorem ball_collar_meets {c i : Fin L} {r d : ℕ} (hi : i ∈ ball c (r+d)) :
    ¬ Disjoint (ball i d) (ball c r) := by
  let j : Fin L := ⟨min (max i.val (c.val-r)) (c.val+r),by have := c.isLt; have := i.isLt; omega⟩
  apply Finset.not_disjoint_iff.mpr
  refine ⟨j,?_,?_⟩ <;> simp [ball,j] at hi ⊢ <;> omega

/-- A common collar of width `d` costs at most `2d` new sites in the weight
and `2d+1` in the overlap count, even for heterogeneous core radii and
arbitrarily many terms per center. -/
theorem bounded_collar {V S : Interaction L ι} (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x = ball (center x) (r x))
    (window : ∀ x, S.region x = ball (center x) (r x+d))
    {μ b K : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b) (hK : 0 ≤ K) (input : V.Bounded μ b)
    (amp : ∀ x, ‖S.term x‖ ≤ K*‖V.term x‖) :
    S.Bounded μ ((K*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)) := by
  let f := K*Real.exp (μ*(2*d))
  have hf : 0 ≤ f := mul_nonneg hK (Real.exp_pos _).le
  have weightLe (x : ι) : S.weight μ x ≤ f*V.weight μ x := by
    have card := ball_collar_card (center x) (r x) d
    rw [← window,← core] at card
    have cast : ((S.region x).card : ℝ) ≤ (V.region x).card+2*d := by exact_mod_cast card
    have expLe := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cast hm)
    rw [mul_add,Real.exp_add] at expLe
    exact (mul_le_mul expLe (amp x) (norm_nonneg _) (by positivity)).trans_eq (by unfold weight f; ring)
  intro i
  have hterm (x : ι) : (if i ∈ S.region x then S.weight μ x else 0) ≤
      f*(if Disjoint (ball i d) (V.region x) then 0 else V.weight μ x) := by
    by_cases inW : i ∈ S.region x
    · have hit : ¬ Disjoint (ball i d) (V.region x) := by
        rw [core]; apply ball_collar_meets; rwa [window] at inW
      simpa only [inW,hit,ite_true,ite_false] using weightLe x
    · simp only [inW,ite_false]
      split_ifs <;> first | simp | exact mul_nonneg hf (weight_nonneg ..)
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((touch_sum input _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le i d) hb)) hf

/-- The spectator comparison can be read once for each core. The sum is a
single anti-Hermitian generator for the entire finite volume. -/
theorem assemble_generators_with_amplitude (V : Interaction L ι) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x = ball (center x) (r x))
    {μ b h : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b) (hh : 0 < h) (input : V.Bounded μ b)
    (D : Op L) (localStep : ∀ x, ∃ S : Op L, MFI.SupportedOn (ball (center x) (r x+d)) S ∧
      star S = -S ∧ ‖S‖ ≤ (2/h)*‖V.term x‖ ∧ S*D-D*S = -V.term x) :
    ∃ A : Interaction L ι, (∀ x, A.region x = ball (center x) (r x+d)) ∧
      star A.total = -A.total ∧ A.total*D-D*A.total = -V.total ∧
      (∀ x, ‖A.term x‖ ≤ (2/h)*‖V.term x‖) ∧
      A.Bounded μ (((2/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)) := by
  choose S hs skew amp cancel using localStep
  let A : Interaction L ι := ⟨fun x => ball (center x) (r x+d),S,hs⟩
  refine ⟨A,fun _ => rfl,?_,?_,amp,bounded_collar center r d core (fun _ => rfl) hm hb (by positivity) input amp⟩
  · change star (∑ x,S x) = -∑ x,S x
    simp only [star_sum,skew,Finset.sum_neg_distrib]
  · change (∑ x,S x)*D-D*(∑ x,S x) = -∑ x,V.term x
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    simp only [cancel,Finset.sum_neg_distrib]

theorem assemble_generators (V : Interaction L ι) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x = ball (center x) (r x))
    {μ b h : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b) (hh : 0 < h) (input : V.Bounded μ b)
    (D : Op L) (localStep : ∀ x, ∃ S : Op L, MFI.SupportedOn (ball (center x) (r x+d)) S ∧
      star S = -S ∧ ‖S‖ ≤ (2/h)*‖V.term x‖ ∧ S*D-D*S = -V.term x) :
    ∃ A : Interaction L ι, (∀ x, A.region x = ball (center x) (r x+d)) ∧
      star A.total = -A.total ∧ A.total*D-D*A.total = -V.total ∧
      A.Bounded μ (((2/h)*Real.exp (μ*(2*d)))*((2*d+1 : ℕ)*b)) := by
  obtain ⟨A,reg,skew,can,_,bound⟩ := assemble_generators_with_amplitude V center r d
    core hm hb hh input D localStep
  exact ⟨A,reg,skew,can,bound⟩

end BoundedMBL.Interaction
