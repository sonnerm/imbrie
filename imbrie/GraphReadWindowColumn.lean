import imbrie.GraphTreeJacobian
import imbrie.GraphPrivatePruning

/-! # The tree Jacobian for degree-dependent read intervals

A single set of pivots works for all included degrees and all nested
snapshots. It is chosen from the flip sequence before resampling fields.
-/

noncomputable section
namespace ImbrieModel.GraphReadWindowColumn
open GraphPivotReservation Matrix

def window (R : ℕ) (a : ℝ) (y z : ℤ) := if |y-z| ≤ (R : ℤ) then a else 0

def kernel (N : ℕ) (R : ℕ → ℕ) (t : ℝ) (y z : ℤ) :=
  ∑ i : Fin N, window (R (i.val+1)) (t^(i.val+1)) y z

private theorem window_sum (S : Finset ℤ) (y : ℤ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ z ∈ S, window R a y z ≤ (2*R+1)*a := by
  classical
  have sub : S.filter (fun z => |y-z| ≤ (R : ℤ)) ⊆ Finset.Icc (y-R) (y+R) := by
    intro z hz
    have h := abs_le.mp (Finset.mem_filter.mp hz).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have card := Finset.card_le_card sub
  rw [Int.card_Icc] at card
  have size : (y+(R : ℤ)+1-(y-R)).toNat = 2*R+1 := by omega
  rw [size] at card
  simpa only [window, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] using
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card :
      ((S.filter (fun z => |y-z| ≤ (R : ℤ))).card : ℝ) ≤ 2*R+1) ha)

theorem kernel_sum (N : ℕ) (R : ℕ → ℕ) {P t : ℝ} (ht : 0 ≤ t) (hP : 0 ≤ P)
    (width : ∀ n ≥ 1, (2*(R n)+1 : ℝ) ≤ P^n) (small : P*t < 1) (S : Finset ℤ) (y : ℤ) :
    ∑ z ∈ S, kernel N R t y z ≤ P*t/(1-P*t) := by
  have hp : 0 ≤ P*t := mul_nonneg hP ht
  have sm := (summable_geometric_of_lt_one hp small).mul_right (P*t)
  unfold kernel
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin N, (P*t)^i.val*(P*t) := Finset.sum_le_sum fun i _ => by
      refine (window_sum S y _ (pow_nonneg ht _)).trans ?_
      exact (mul_le_mul_of_nonneg_right (width _ (by omega)) (pow_nonneg ht _)).trans_eq
        (by rw [← mul_pow, pow_succ])
    _ = ∑ k ∈ Finset.range N, (P*t)^k*(P*t) := Fin.sum_univ_eq_sum_range (fun k => (P*t)^k*(P*t)) N
    _ ≤ ∑' k : ℕ, (P*t)^k*(P*t) := sm.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hp small]; ring

/-- In particular a fifth-power footprint satisfies the required width estimate. -/
theorem polynomial_width (B n : ℕ) (hn : 1 ≤ n) :
    (2*(B*n^5)+1 : ℝ) ≤ (32*(2*B+1))^n := by
  have h : (n:ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le
  have p : (n:ℝ)^5 ≤ (32:ℝ)^n := by
    calc
      _ ≤ ((2:ℝ)^n)^5 := pow_le_pow_left₀ (by positivity) h 5
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have b : (2*B+1 : ℝ) ≤ (2*B+1 : ℝ)^n := by
    simpa using pow_le_pow_right₀ (a := (2*B+1:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) B]) hn
  have q : 1 ≤ (32:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (2*B:ℝ)),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (32:ℝ)^n)]

/-- Bound a tree column using one fixed pair of spin configurations per flip.
The indices of d are installation degrees and path steps; every subset of
rows of the tree may use a different hereditary installation prefix. -/
theorem column {ι : Type*} [Fintype ι] [DecidableEq ι] {n N : ℕ}
    (v : Fin n → ℤ) (z : ℤ) (R : ℕ → ℕ) {t C L : ℝ}
    (col : ∀ z S, ∑ y ∈ S, kernel N R t y z ≤ C) (hL : 0 ≤ L)
    (good : z ∈ onceVisited v \ overloadedWith v (kernel N R t) C 32)
    (J : ι → Finset (Fin n))
    (lam : ∀ i j, Disjoint (J i) (J j) ∨ J i ⊆ J j ∨ J j ⊆ J i)
    (inj : Function.Injective J) (U : ι → Finset (Fin N))
    (hered : ∀ i j, J i ⊂ J j → U i ⊆ U j)
    (d : Fin N → Fin n → ℝ)
    (change : ∀ i j, |d i j| ≤ L * window (R (i.val+1)) (t^(i.val+1)) (v j) z) :
    (∑ w : ι, |(GraphTreeJacobian.treeMatrix J *ᵥ
      fun u => ∑ i ∈ U u, ∑ j ∈ J u, d i j) w|) ≤ 33*L*C := by
  have h := GraphTreeJacobian.treeMatrix_hereditary_colSum_le lam inj Finset.univ Finset.univ
    (fun _ => Finset.subset_univ _) U (fun _ => Finset.subset_univ _) hered d
  have load := surviving_loadWith_le v _ col 32 good
  have visits : ∑ j : Fin n, kernel N R t (v j) z =
      ∑ y ∈ visited v, (mult v y : ℝ)*kernel N R t y z := by
    symm
    simpa [mult, nsmul_eq_mul] using Finset.sum_fiberwise_of_maps_to'
      (s := (Finset.univ : Finset (Fin n))) (t := visited v) (g := v)
      (fun _ hj => Finset.mem_image_of_mem _ hj) (fun y => kernel N R t y z)
  apply h.trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j : Fin n, L*kernel N R t (v j) z := Finset.sum_le_sum fun j _ => by
      rw [kernel, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => change i j
    _ = L * ∑ j : Fin n, kernel N R t (v j) z := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [visits]
      exact (mul_le_mul_of_nonneg_left load hL).trans_eq (by norm_num; ring)

/-- On a short tree, reserve pivots using only the flip sequence, the
degree cutoff and the read widths. No field realization enters the choice. -/
theorem short_pruning (T : GraphPrivatePruning.BCHTree ℤ) (N : ℕ) (R : ℕ → ℕ)
    {P t : ℝ} (ht : 0 < t) (hP : 0 < P) (small : P*t < 1)
    (width : ∀ n ≥ 1, (2*(R n)+1 : ℝ) ≤ P^n)
    (ratio : T.BoundedRatio (15/8)) (short : 7*T.order ≤ 8*(visited T.leaves.get).card) :
    let C := P*t/(1-P*t)
    let v := T.leaves.get
    let good := onceVisited v \ overloadedWith v (kernel N R t) C 32
    let usable (i : ℕ) := if h : i < T.order then decide (v ⟨i,h⟩ ∈ good) else false
    (∃ pr : GraphPrivatePruning.RootPruning usable 0 T,
      (pr.stopped : ℝ) ≤ (1495/2048 : ℝ)*T.order ∧ T.order ≤ 4*pr.intervals.card) ∧
    (∀ z ∈ good, ∑ y ∈ visited v, (mult v y : ℝ)*kernel N R t y z ≤ 33*C) := by
  intro C v good usable
  have hc : 0 < C := div_pos (mul_pos hP ht) (sub_pos.mpr small)
  have row (y : ℤ) (S : Finset ℤ) := kernel_sum N R ht.le hP.le width small S y
  have col (z : ℤ) (S : Finset ℤ) : ∑ y ∈ S, kernel N R t y z ≤ C := by
    simpa only [kernel, window, abs_sub_comm z] using row z S
  refine ⟨GraphPrivatePruning.short_class_pruning_of_reserved T _ (Finset.filter_subset ..)
    (card_overloadedWith_le v _ hc row 32) ratio short, ?_⟩
  intro z hz
  exact (surviving_loadWith_le v _ col 32 hz).trans_eq (by norm_num)

end ImbrieModel.GraphReadWindowColumn
