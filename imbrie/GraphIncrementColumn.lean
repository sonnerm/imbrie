import imbrie.GraphColumnSlope
import imbrie.GraphReadWindowColumn

/-! # (V) in kernel form: the tree column from class words

The increment-response hypothesis of E2, as its consumers use it. Installed
increments are completed class words over gaps of slope at most three. At
each degree `m`, at most `A^m` classes change at one flipped site and read
the pivot field, and none does beyond the read window `R m`. The column of
the tree Jacobian at a surviving pivot is then at most `198 Pt/(1-Pt)` with
`t = 22 A ε^17`, where `P^m` bounds the window size. The window may grow
polynomially and no rate of spatial decay enters.
-/

noncomputable section
namespace ImbrieModel.GraphFloorResponse
open GraphPivotReservation GraphReadWindowColumn Matrix

/-- Change of the classes of one degree across one flip of the path. The
two rows are the configurations before and after the flip. -/
theorem flip_change {ι : Type*} [DecidableEq ι] (S reads : Finset ι) (f g : ι → ℝ → ℝ)
    {ε L A : ℝ} {m : ℕ} {earlier : (ℝ → ℝ) → Prop} (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L)
    (before : ∀ a ∈ S, ClassWord ε earlier m 0 (f a))
    (after : ∀ a ∈ S, ClassWord ε earlier m 0 (g a))
    (count : ((S ∩ reads).card : ℝ) ≤ A^m) (x : ℝ)
    (outside : ∀ a ∈ S, a ∉ reads → deriv (f a) x = 0 ∧ deriv (g a) x = 0) :
    |deriv (fun t => ∑ a ∈ S, (g a t - f a t)) x| ≤ 2*L*(22*A*ε^17)^m := by
  have df (a : ι) (ha : a ∈ S) :=
    (((before a ha).response he small hL gaps).smooth.differentiable (by norm_num) x).hasDerivAt
  have dg (a : ι) (ha : a ∈ S) :=
    (((after a ha).response he small hL gaps).smooth.differentiable (by norm_num) x).hasDerivAt
  have hd : HasDerivAt (fun t => ∑ a ∈ S, (g a t - f a t))
      (∑ a ∈ S, (deriv (g a) x - deriv (f a) x)) x :=
    HasDerivAt.fun_sum fun a ha => (dg a ha).sub (df a ha)
  rw [hd.deriv]
  have b0 : 0 ≤ L*(22*ε^17)^m := by positivity
  have eq : ∑ a ∈ S ∩ reads, |deriv (g a) x - deriv (f a) x| =
      ∑ a ∈ S, |deriv (g a) x - deriv (f a) x| :=
    Finset.sum_subset Finset.inter_subset_left fun a ha miss => by
      obtain ⟨zf, zg⟩ := outside a ha fun hr => miss (Finset.mem_inter.mpr ⟨ha, hr⟩)
      rw [zf, zg, sub_zero, abs_zero]
  calc
    _ ≤ ∑ a ∈ S, |deriv (g a) x - deriv (f a) x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ S ∩ reads, |deriv (g a) x - deriv (f a) x| := eq.symm
    _ ≤ ∑ _a ∈ S ∩ reads, 2*(L*(22*ε^17)^m) := Finset.sum_le_sum fun a ha => by
      have hS := (Finset.mem_inter.mp ha).1
      have h1 := (after a hS).field_le he small hL gaps x
      have h2 := (before a hS).field_le he small hL gaps x
      have h3 := abs_sub (deriv (g a) x) (deriv (f a) x)
      linarith
    _ = ((S ∩ reads).card : ℝ)*(2*(L*(22*ε^17)^m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A^m*(2*(L*(22*ε^17)^m)) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [mul_pow (22*A), mul_pow 22 A, mul_pow 22 (ε^17)]; ring

/-- The threshold of the tree Jacobian. -/
theorem column_lt_two {u : ℝ} (h : u < 1/100) : 198*(u/(1-u)) < 2 := by
  have pos : 0 < 1-u := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ pos]
  linarith

/-- (V) in kernel form. Index `i` is an installation degree minus one and
`j` a step of the flip path `v`. `S i j` lists the classes of that degree
whose value changes at the flip, with rows `f` before and `g` after it, and
`reads i j` those among them that read the pivot field `z`. Every subset of
rows of the laminar tree may use its own hereditary installation prefix `U`.
The pivot is chosen from the flip sequence, the degree cutoff and the window
widths before any field is resampled. -/
theorem increment_column {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] {n N : ℕ}
    (v : Fin n → ℤ) (z : ℤ) (R : ℕ → ℕ) {ε A P : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (hA : 0 ≤ A) (hP : 0 ≤ P) {earlier : (ℝ → ℝ) → Prop}
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 3)
    (S reads : Fin N → Fin n → Finset ι) (f g : Fin N → Fin n → ι → ℝ → ℝ)
    (before : ∀ i j, ∀ a ∈ S i j, ClassWord ε earlier (i.val+1) 0 (f i j a))
    (after : ∀ i j, ∀ a ∈ S i j, ClassWord ε earlier (i.val+1) 0 (g i j a))
    (count : ∀ i j, ((S i j ∩ reads i j).card : ℝ) ≤ A^(i.val+1))
    (window : ∀ i j, (R (i.val+1) : ℤ) < |v j - z| → reads i j = ∅)
    (outside : ∀ i j, ∀ a ∈ S i j, a ∉ reads i j →
      ∀ x, deriv (f i j a) x = 0 ∧ deriv (g i j a) x = 0)
    (width : ∀ m ≥ 1, (2*(R m)+1 : ℝ) ≤ P^m) (room : P*(22*A*ε^17) < 1)
    (good : z ∈ onceVisited v \ overloadedWith v (kernel N R (22*A*ε^17))
      (P*(22*A*ε^17)/(1-P*(22*A*ε^17))) 32)
    (J : κ → Finset (Fin n))
    (lam : ∀ a b, Disjoint (J a) (J b) ∨ J a ⊆ J b ∨ J b ⊆ J a)
    (inj : Function.Injective J) (U : κ → Finset (Fin N))
    (hered : ∀ a b, J a ⊂ J b → U a ⊆ U b) (x : ℝ) :
    (∑ w : κ, |(GraphTreeJacobian.treeMatrix J *ᵥ fun u => ∑ i ∈ U u, ∑ j ∈ J u,
      deriv (fun t => ∑ a ∈ S i j, (g i j a t - f i j a t)) x) w|) ≤
      198*(P*(22*A*ε^17)/(1-P*(22*A*ε^17))) := by
  let t := 22*A*ε^17
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have col (z : ℤ) (T : Finset ℤ) : ∑ y ∈ T, kernel N R t y z ≤ P*t/(1-P*t) := by
    simpa only [kernel, GraphReadWindowColumn.window, abs_sub_comm z] using
      kernel_sum N R ht hP width room T z
  have change (i : Fin N) (j : Fin n) :
      |deriv (fun s => ∑ a ∈ S i j, (g i j a s - f i j a s)) x| ≤
        6 * GraphReadWindowColumn.window (R (i.val+1)) (t^(i.val+1)) (v j) z := by
    unfold GraphReadWindowColumn.window
    split_ifs with near
    · exact (flip_change (S i j) (reads i j) (f i j) (g i j) he small (by norm_num) gaps
        (before i j) (after i j) (count i j) x (fun a ha miss => outside i j a ha miss x)).trans_eq
          (by change _ = 6*(22*A*ε^17)^(i.val+1); ring)
    · have empty := window i j (not_le.mp near)
      have zero := flip_change (A := 0) (S i j) (reads i j) (f i j) (g i j) he small
        (by norm_num : (0:ℝ) ≤ 3) gaps (before i j) (after i j) (by rw [empty]; simp) x
        (fun a ha miss => outside i j a ha miss x)
      simpa using zero
  have h := column (ι := κ) v z R col (by norm_num : (0:ℝ) ≤ 6) good J lam inj U hered
    (fun i j => deriv (fun s => ∑ a ∈ S i j, (g i j a s - f i j a s)) x) change
  exact h.trans_eq (by dsimp only [t]; ring)

/-- The column hypothesis `hcol` of `law_column_budget_rectangle` from class
words. `Rem` is the nonlinear part of the tree-subtracted gaps in the pivot
fields, and `k` the pivot at site `z`. Along the line through `x` in that
coordinate, `Rem` is a constant plus the tree matrix applied to the changes
of the installed classes across the flips of each interval. -/
theorem jacobian_column {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] {n N : ℕ}
    (v : Fin n → ℤ) (z : ℤ) (R : ℕ → ℕ) {ε A P : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (hA : 0 ≤ A) (hP : 0 ≤ P) {earlier : (ℝ → ℝ) → Prop}
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 3)
    (S reads : Fin N → Fin n → Finset ι) (f g : Fin N → Fin n → ι → ℝ → ℝ)
    (before : ∀ i j, ∀ a ∈ S i j, ClassWord ε earlier (i.val+1) 0 (f i j a))
    (after : ∀ i j, ∀ a ∈ S i j, ClassWord ε earlier (i.val+1) 0 (g i j a))
    (count : ∀ i j, ((S i j ∩ reads i j).card : ℝ) ≤ A^(i.val+1))
    (window : ∀ i j, (R (i.val+1) : ℤ) < |v j - z| → reads i j = ∅)
    (outside : ∀ i j, ∀ a ∈ S i j, a ∉ reads i j →
      ∀ x, deriv (f i j a) x = 0 ∧ deriv (g i j a) x = 0)
    (width : ∀ m ≥ 1, (2*(R m)+1 : ℝ) ≤ P^m) (room : P*(22*A*ε^17) < 1)
    (good : z ∈ onceVisited v \ overloadedWith v (kernel N R (22*A*ε^17))
      (P*(22*A*ε^17)/(1-P*(22*A*ε^17))) 32)
    (J : κ → Finset (Fin n))
    (lam : ∀ a b, Disjoint (J a) (J b) ∨ J a ⊆ J b ∨ J b ⊆ J a)
    (inj : Function.Injective J) (U : κ → Finset (Fin N))
    (hered : ∀ a b, J a ⊂ J b → U a ⊆ U b)
    (Rem : (κ → ℝ) → κ → ℝ) (Rem' : (κ → ℝ) →L[ℝ] (κ → ℝ)) (x : κ → ℝ) (k : κ)
    (hR : HasFDerivAt Rem Rem' x) (c : κ → ℝ)
    (repr : ∀ t w, Rem (Function.update x k t) w = c w +
      (GraphTreeJacobian.treeMatrix J *ᵥ fun u => ∑ i ∈ U u, ∑ j ∈ J u,
        ∑ a ∈ S i j, (g i j a t - f i j a t)) w) :
    (∑ w : κ, |Rem' (Pi.single k 1) w|) ≤ 198*(P*(22*A*ε^17)/(1-P*(22*A*ε^17))) := by
  let F (i : Fin N) (j : Fin n) (t : ℝ) := ∑ a ∈ S i j, (g i j a t - f i j a t)
  have dF (i : Fin N) (j : Fin n) : HasDerivAt (F i j) (deriv (F i j) (x k)) (x k) := by
    have each (a : ι) (ha : a ∈ S i j) : DifferentiableAt ℝ (fun t => g i j a t - f i j a t) (x k) :=
      (((after i j a ha).response he small (by norm_num : (0:ℝ) ≤ 3) gaps).smooth.differentiable
        (by norm_num) _).sub
      (((before i j a ha).response he small (by norm_num : (0:ℝ) ≤ 3) gaps).smooth.differentiable
        (by norm_num) _)
    exact (DifferentiableAt.fun_sum each).hasDerivAt
  have line : HasDerivAt (fun t => Rem (Function.update x k t)) (Rem' (Pi.single k 1)) (x k) := by
    have hR' : HasFDerivAt Rem Rem' (Function.update x k (x k)) := by
      rwa [Function.update_eq_self]
    exact hR'.comp_hasDerivAt (x k) (hasDerivAt_update x k (x k))
  have comp (w : κ) : Rem' (Pi.single k 1) w =
      (GraphTreeJacobian.treeMatrix J *ᵥ fun u => ∑ i ∈ U u, ∑ j ∈ J u,
        deriv (F i j) (x k)) w := by
    have h1 : HasDerivAt (fun t => Rem (Function.update x k t) w) (Rem' (Pi.single k 1) w) (x k) :=
      (hasDerivAt_pi.mp line) w
    have h2 : HasDerivAt (fun t => c w + ∑ u, GraphTreeJacobian.treeMatrix J w u *
        ∑ i ∈ U u, ∑ j ∈ J u, F i j t)
        (∑ u, GraphTreeJacobian.treeMatrix J w u * ∑ i ∈ U u, ∑ j ∈ J u, deriv (F i j) (x k))
        (x k) :=
      (HasDerivAt.fun_sum fun u _ => (HasDerivAt.fun_sum fun i _ =>
        HasDerivAt.fun_sum fun j _ => dF i j).const_mul _).const_add (c w)
    have same : (fun t => Rem (Function.update x k t) w) = fun t => c w +
        ∑ u, GraphTreeJacobian.treeMatrix J w u * ∑ i ∈ U u, ∑ j ∈ J u, F i j t := by
      funext t
      rw [repr]
      rfl
    rw [same] at h1
    exact h1.unique h2
  simp only [comp]
  exact increment_column v z R he small hA hP gaps S reads f g before after count window outside
    width room good J lam inj U hered (x k)

/-- The gaps of every snapshot of a family satisfying `column_gap_slope`
can serve as divisors in `increment_column`. -/
theorem snapshot_gaps {ε C : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hC : 0 ≤ C)
    (room : 22*C*ε^17 ≤ 1/7)
    {ι P : Type*} [DecidableEq ι] (E : ℕ → P → GapExpansion ι)
    (reads : ℕ → P → ℤ → ℕ → Finset ι)
    (bare : ∀ k p, ContDiff ℝ 1 (E k p).bare ∧ ∀ x, |deriv (E k p).bare x| ≤ 2)
    (words : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      ClassWord ε (fun D => ∃ j < k, ∃ q, D = (E j q).gap) n 0 ((E k p).energy s y n a))
    (outside : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      a ∉ reads k p y n → ∀ x, deriv ((E k p).energy s y n a) x = 0)
    (count : ∀ k p n,
      ∑ y ∈ (E k p).sites, (((E k p).terms y n ∩ reads k p y n).card : ℝ) ≤ C^n) :
    ∀ D, (∃ k q, D = (E k q).gap) → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 3 := by
  rintro _ ⟨k, q, rfl⟩
  have h := column_gap_slope he small hC room E reads bare words outside count k q
  exact ⟨h.1, h.2.1⟩

end ImbrieModel.GraphFloorResponse
