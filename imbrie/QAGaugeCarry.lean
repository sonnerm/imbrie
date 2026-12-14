import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A bound on withdrawals from successive registers

For a fixed site and grade p, each of the first p passes is allowed
its entire register. After this, no new record of grade p is created.
All later withdrawals together are bounded by a single register.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QAGauge.Track

section Time
variable {X : ℕ → Type} {w : ∀ j, X j → ℝ}
  {A : ∀ j, Finset (X j)} {P : ∀ j, X j → Prop} {N p : ℕ} {C : ℝ}

theorem withdrawals
    (hC : 0 ≤ C) (ha : ∀ j < N, ∀ i ∈ A j, P j i)
    (hreg : ∀ j < N, ∀ s : Finset (X j), (∀ i ∈ s, P j i) → ∑ i ∈ s, w j i ≤ C)
    (hback : ∀ j, p ≤ j → j+1 < N → ∀ s : Finset (X (j+1)), (∀ i ∈ s, P (j+1) i) →
      ∃ t : Finset (X j), (∀ i ∈ t, P j i) ∧
        ∑ i ∈ A j, w j i + ∑ i ∈ s, w (j+1) i ≤ ∑ i ∈ t, w j i) :
    ∑ j ∈ Finset.range N, ∑ i ∈ A j, w j i ≤ ((p : ℝ)+1) * C := by
  have aux : ∀ j < N, ∀ s : Finset (X j), (∀ i ∈ s, P j i) →
      (∑ m ∈ Finset.range j, ∑ i ∈ A m, w m i) + ∑ i ∈ s, w j i ≤ (min (p : ℝ) j + 1) * C := by
    intro j
    induction j with
    | zero =>
      intro hj s hs
      simpa only [Finset.range_zero,Finset.sum_empty,zero_add,Nat.cast_zero,min_eq_right (Nat.cast_nonneg p),
        one_mul] using hreg 0 hj s hs
    | succ j ih =>
      intro hj s hs
      rw [Finset.sum_range_succ,add_assoc]
      have hj' : j < N := Nat.lt_of_succ_lt hj
      by_cases hp : p ≤ j
      · obtain ⟨t,ht,hle⟩ := hback j hp hj s hs
        refine (add_le_add le_rfl hle).trans ((ih hj' t ht).trans ?_)
        rw [min_eq_left (Nat.cast_le.2 hp),min_eq_left (Nat.cast_le.2 (hp.trans (Nat.le_succ _)))]
      · have h : j + 1 ≤ p := Nat.lt_of_not_ge hp
        rw [← add_assoc]
        refine (add_le_add (ih hj' (A j) (ha j hj')) (hreg _ hj s hs)).trans ?_
        rw [min_eq_right (Nat.cast_le.2 (Nat.le_of_succ_le h)),min_eq_right (Nat.cast_le.2 h),
          Nat.cast_succ,add_mul (_ + 1) 1,one_mul]
  cases N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hC
  | succ N =>
    rw [Finset.sum_range_succ]
    exact (aux _ (Nat.lt_succ_self N) _ (ha N (Nat.lt_succ_self N))).trans
      (mul_le_mul_of_nonneg_right (add_le_add (min_le_left _ _) le_rfl) hC)

end Time

section Move

theorem merge {X Y K : Type} {w : X → ℝ} {v : Y → ℝ} {P : X → Prop} {Q : Y → Prop}
    (old : K → X) (new : K → Y)
    (hi : Function.Injective old) (hpre : ∀ y, Q y → ∃ k, new k = y)
    (hs : ∀ k, Q (new k) → P (old k)) (hw : ∀ k, v (new k) = w (old k))
    (a : Finset X) (ha : ∀ i ∈ a, P i) (hd : ∀ k, old k ∉ a)
    (s : Finset Y) (h : ∀ y ∈ s, Q y) :
    ∃ t : Finset X, (∀ i ∈ t, P i) ∧
      ∑ i ∈ a, w i + ∑ i ∈ s, v i ≤ ∑ i ∈ t, w i := by
  choose f hf using fun y : s => hpre y.1 (h _ y.2)
  let g : s → X := fun y => old (f y)
  have hg : Function.Injective g := by
    intro y z he
    exact Subtype.ext ((hf y).symm.trans ((congrArg new (hi he)).trans (hf z)))
  have hdisj : Disjoint a (Finset.univ.image g) := by
    refine Finset.disjoint_left.2 ?_
    intro i ha hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.1 hi
    exact hd (f y) ha
  refine ⟨a ∪ Finset.univ.image g,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with hi|hi
    · exact ha i hi
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.1 hi
      exact hs (f y) (by rw [hf]; exact h _ y.2)
  · rw [Finset.sum_union hdisj,Finset.sum_image hg.injOn,← Finset.sum_coe_sort s]
    exact add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun i _ =>
      (congrArg v (hf i)).symm.trans (hw (f i))))

end Move
end QAGauge.Track
