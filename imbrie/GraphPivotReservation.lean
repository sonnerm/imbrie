import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Reservation of once-visited pivots against exponentially weighted excess load

For a sequence `v : Fin n → ℤ` of `n` bare spin flips:
- at most `2 * (n - |visited v|)` flip positions sit on multiply-visited sites;
- for any positive spatial decay rate `μ` and integer factor `K > 0`, setting
  aside once-visited sites whose exponentially weighted excess load exceeds
  `K * (1 + e^{-μ}) / (1 - e^{-μ})` removes at most `(n - |visited v|) / K`
  pivots, and caps the full multiplicity load at `(K + 1) * (1 + e^{-μ}) / (1 - e^{-μ})`
  on every surviving pivot (Fable §§15.3, 49.2; A Lemma 39.1).
-/

noncomputable section
open scoped BigOperators

namespace ImbrieModel.GraphPivotReservation

variable {n : ℕ}

/-- Distinct integer sites visited by the `n` flip steps. -/
def visited (v : Fin n → ℤ) : Finset ℤ := Finset.univ.image v

/-- Visit multiplicity of site `y`. -/
def mult (v : Fin n → ℤ) (y : ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => v j = y).card

/-- Sites visited exactly once on the whole path. -/
def onceVisited (v : Fin n → ℤ) : Finset ℤ :=
  (visited v).filter fun y => mult v y = 1

/-- Excess visits above one at site `y`. -/
def excessAt (v : Fin n → ℤ) (y : ℤ) : ℕ := mult v y - 1

theorem sum_mult_visited (v : Fin n → ℤ) :
    ∑ y ∈ visited v, mult v y = n := by
  simpa only [mult, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := visited v)
      (f := v) (fun _ h => Finset.mem_image_of_mem _ h)).symm

theorem mult_pos_of_mem_visited {v : Fin n → ℤ} {y : ℤ} (hy : y ∈ visited v) :
    1 ≤ mult v y := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩

/-- Total excess over all visited sites equals `n - |visited v|`. -/
theorem sum_excessAt_eq (v : Fin n → ℤ) :
    ∑ y ∈ visited v, excessAt v y = n - (visited v).card := by
  have hadd : (∑ y ∈ visited v, excessAt v y) + (visited v).card = n := by
    calc
      (∑ y ∈ visited v, excessAt v y) + (visited v).card =
          ∑ y ∈ visited v, ((mult v y - 1) + 1) := by
        simp [excessAt, Finset.sum_add_distrib]
      _ = ∑ y ∈ visited v, mult v y := by
        apply Finset.sum_congr rfl
        intro y hy
        have := mult_pos_of_mem_visited hy
        omega
      _ = n := sum_mult_visited v
  omega

/-- Number of flip positions that lie on multiply-visited sites is at most `2(n - |V|)`. -/
theorem repeated_flips_le (v : Fin n → ℤ) :
    n - (onceVisited v).card ≤ 2 * (n - (visited v).card) := by
  have once_sum : (onceVisited v).card = ∑ y ∈ onceVisited v, mult v y := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2.symm
  have split := Finset.sum_sdiff (show onceVisited v ⊆ visited v from Finset.filter_subset _ _)
    (f := mult v)
  have rest_le : ∑ y ∈ visited v \ onceVisited v, mult v y ≤
      ∑ y ∈ visited v, 2 * excessAt v y := by
    calc
      ∑ y ∈ visited v \ onceVisited v, mult v y ≤
          ∑ y ∈ visited v \ onceVisited v, 2 * excessAt v y := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hvis, hnot⟩ := Finset.mem_sdiff.mp hy
        have hpos := mult_pos_of_mem_visited hvis
        have hne : mult v y ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨hvis, h1⟩)
        unfold excessAt
        omega
      _ ≤ ∑ y ∈ visited v, 2 * excessAt v y :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
  rw [sum_mult_visited, ← once_sum] at split
  rw [← Finset.mul_sum, sum_excessAt_eq] at rest_le
  omega

/-- Two-sided geometric constant `(1 + e^{-μ}) / (1 - e^{-μ})`. -/
def geomFactor (μ : ℝ) : ℝ :=
  (1 + Real.exp (-μ)) / (1 - Real.exp (-μ))

theorem geomFactor_pos {μ : ℝ} (hμ : 0 < μ) : 0 < geomFactor μ := by
  have hexp : Real.exp (-μ) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hμ)
  exact div_pos (by positivity) (sub_pos.mpr hexp)

/-- Summing `e^{-μ |y - z|}` over any finite set of integers `S` is bounded by `geomFactor μ`. -/
theorem sum_exp_int_dist_le (S : Finset ℤ) (y : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    ∑ z ∈ S, Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) ≤ geomFactor μ := by
  let q := Real.exp (-μ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hμ)
  have pow_eq (k : ℕ) : Real.exp (-μ * (k : ℝ)) = q ^ k := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let S_le := S.filter fun z => z ≤ y
  let S_gt := S.filter fun z => y < z
  have part : ∑ z ∈ S, Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) =
      (∑ z ∈ S_le, Real.exp (-μ * (|(y - z : ℤ)| : ℝ))) +
        ∑ z ∈ S_gt, Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext z
      simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => le_or_gt z y |>.imp (fun hle => ⟨h, hle⟩) (fun hgt => ⟨h, hgt⟩),
        fun h => h.elim And.left And.left⟩
    · exact Finset.disjoint_filter.mpr fun _ _ hle hgt => not_lt_of_ge hle hgt
  let f_le (z : ℤ) : ℕ := (y - z).toNat
  have inj_le : Set.InjOn f_le S_le := by
    intro a ha b hb eq
    have ha' : 0 ≤ y - a := sub_nonneg.mpr (Finset.mem_filter.mp ha).2
    have hb' : 0 ≤ y - b := sub_nonneg.mpr (Finset.mem_filter.mp hb).2
    have : y - a = y - b := by
      have := congrArg (fun k : ℕ => (k : ℤ)) eq
      dsimp [f_le] at this
      rwa [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] at this
    omega
  have sum_le_part : ∑ z ∈ S_le, Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) ≤ 1 / (1 - q) := by
    have term_eq (z : ℤ) (hz : z ∈ S_le) :
        Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) = q ^ f_le z := by
      have hnn : 0 ≤ y - z := sub_nonneg.mpr (Finset.mem_filter.mp hz).2
      have hk : ((f_le z : ℕ) : ℝ) = (|(y - z : ℤ)| : ℝ) := by
        have h1 : ((f_le z : ℕ) : ℤ) = |y - z| := by
          rw [abs_of_nonneg hnn]
          exact Int.toNat_of_nonneg hnn
        exact_mod_cast h1
      rw [← hk, pow_eq]
    rw [Finset.sum_congr rfl term_eq, ← Finset.sum_image inj_le]
    exact (Summable.sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)
      (summable_geometric_of_lt_one hq0 hq1)).trans_eq
      ((tsum_geometric_of_lt_one hq0 hq1).trans (one_div _).symm)
  let f_gt (z : ℤ) : ℕ := (z - y - 1).toNat
  have inj_gt : Set.InjOn f_gt S_gt := by
    intro a ha b hb eq
    have ha' : 0 ≤ a - y - 1 := by have := (Finset.mem_filter.mp ha).2; omega
    have hb' : 0 ≤ b - y - 1 := by have := (Finset.mem_filter.mp hb).2; omega
    have : a - y - 1 = b - y - 1 := by
      have := congrArg (fun k : ℕ => (k : ℤ)) eq
      dsimp [f_gt] at this
      rwa [Int.toNat_of_nonneg ha', Int.toNat_of_nonneg hb'] at this
    omega
  have sum_gt_part : ∑ z ∈ S_gt, Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) ≤ q / (1 - q) := by
    have term_eq (z : ℤ) (hz : z ∈ S_gt) :
        Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) = q * q ^ f_gt z := by
      have hgt := (Finset.mem_filter.mp hz).2
      have hnn : 0 ≤ z - y - 1 := by omega
      have hk : ((f_gt z + 1 : ℕ) : ℝ) = (|(y - z : ℤ)| : ℝ) := by
        have h1 : ((f_gt z + 1 : ℕ) : ℤ) = |y - z| := by
          rw [abs_of_neg (by omega : y - z < 0)]
          push_cast
          have := Int.toNat_of_nonneg hnn
          dsimp [f_gt]
          omega
        exact_mod_cast h1
      rw [← hk, pow_eq, pow_succ']
    rw [Finset.sum_congr rfl term_eq, ← Finset.mul_sum, ← Finset.sum_image inj_gt]
    have htsum := (Summable.sum_le_tsum (S_gt.image f_gt) (fun k _ => pow_nonneg hq0 k)
      (summable_geometric_of_lt_one hq0 hq1)).trans_eq (tsum_geometric_of_lt_one hq0 hq1)
    exact (mul_le_mul_of_nonneg_left htsum hq0).trans_eq (div_eq_mul_inv q (1 - q)).symm
  rw [part]
  refine (add_le_add sum_le_part sum_gt_part).trans_eq ?_
  unfold geomFactor
  dsimp [q]
  ring

/-- Load of repeated visits for a prescribed spatial response kernel. -/
def excessWith (v : Fin n → ℤ) (W : ℤ → ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ y ∈ visited v, (excessAt v y : ℝ) * W y z

def overloadedWith (v : Fin n → ℤ) (W : ℤ → ℤ → ℝ) (C : ℝ) (K : ℕ) : Finset ℤ :=
  (onceVisited v).filter fun z => (K : ℝ)*C < excessWith v W z

/-- The pivot count uses a uniform row sum of the kernel. -/
theorem card_overloadedWith_le (v : Fin n → ℤ) (W : ℤ → ℤ → ℝ) {C : ℝ} (hpos : 0 < C)
    (row : ∀ y S, ∑ z ∈ S, W y z ≤ C) (K : ℕ) :
    K * (overloadedWith v W C K).card ≤ n - (visited v).card := by
  let H := overloadedWith v W C K
  have lower : ((K * H.card : ℕ) : ℝ) * C ≤ ∑ z ∈ H, excessWith v W z := by
    calc
      ((K * H.card : ℕ) : ℝ) * C =
          ∑ _z ∈ H, (K : ℝ) * C := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ∑ z ∈ H, excessWith v W z :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.le
  have upper : ∑ z ∈ H, excessWith v W z ≤ ((n - (visited v).card : ℕ) : ℝ) * C := by
    unfold excessWith
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ visited v, ∑ z ∈ H, (excessAt v y : ℝ) * W y z =
          ∑ y ∈ visited v, (excessAt v y : ℝ) *
            ∑ z ∈ H, W y z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum]
      _ ≤ ∑ y ∈ visited v, (excessAt v y : ℝ) * C := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (row y H) (Nat.cast_nonneg _)
      _ = ((n - (visited v).card : ℕ) : ℝ) * C := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_excessAt_eq]
  have hreal : ((K * H.card : ℕ) : ℝ) ≤ ((n - (visited v).card : ℕ) : ℝ) :=
    le_of_mul_le_mul_right (lower.trans upper) hpos
  exact_mod_cast hreal

/-- The column sum bounds the contribution from distinct sites at a surviving pivot. -/
theorem surviving_loadWith_le (v : Fin n → ℤ) (W : ℤ → ℤ → ℝ) {C : ℝ}
    (col : ∀ z S, ∑ y ∈ S, W y z ≤ C) (K : ℕ)
    {z : ℤ} (hz : z ∈ onceVisited v \ overloadedWith v W C K) :
    ∑ y ∈ visited v, (mult v y : ℝ) * W y z ≤
      (K + 1 : ℝ) * C := by
  obtain ⟨honce, hnot⟩ := Finset.mem_sdiff.mp hz
  have hexcess : excessWith v W z ≤ (K : ℝ) * C :=
    not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨honce, hlt⟩)
  have split : ∑ y ∈ visited v, (mult v y : ℝ) * W y z =
      (∑ y ∈ visited v, W y z) + excessWith v W z := by
    unfold excessWith
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    have hpos := mult_pos_of_mem_visited hy
    have hm : (mult v y : ℝ) = 1 + (excessAt v y : ℝ) := by
      unfold excessAt
      exact_mod_cast (Nat.add_sub_of_le hpos).symm
    rw [hm, add_mul, one_mul]
  have hsum : ∑ y ∈ visited v, W y z ≤ C := by
    exact col z (visited v)
  rw [split]
  linarith

/-- Exponentially weighted excess load seen from integer site `z`. -/
def excessLoad (v : Fin n → ℤ) (μ : ℝ) (z : ℤ) : ℝ :=
  ∑ y ∈ visited v, (excessAt v y : ℝ) * Real.exp (-μ * (|(y - z : ℤ)| : ℝ))

/-- Once-visited sites set aside because their weighted excess load exceeds `K * geomFactor μ`. -/
def overloadedPivots (v : Fin n → ℤ) (μ : ℝ) (K : ℕ) : Finset ℤ :=
  (onceVisited v).filter fun z => (K : ℝ) * geomFactor μ < excessLoad v μ z

theorem card_overloadedPivots_le (v : Fin n → ℤ) {μ : ℝ} (hμ : 0 < μ) (K : ℕ) :
    K * (overloadedPivots v μ K).card ≤ n - (visited v).card :=
  card_overloadedWith_le v _ (geomFactor_pos hμ) (fun y S => sum_exp_int_dist_le S y hμ) K

theorem surviving_mult_load_le (v : Fin n → ℤ) {μ : ℝ} (hμ : 0 < μ) (K : ℕ)
    {z : ℤ} (hz : z ∈ onceVisited v \ overloadedPivots v μ K) :
    ∑ y ∈ visited v, (mult v y : ℝ) * Real.exp (-μ * (|(y - z : ℤ)| : ℝ)) ≤
      (K + 1 : ℝ) * geomFactor μ := by
  apply surviving_loadWith_le v _ ?_ K hz
  intro j S
  simpa only [Int.cast_sub, abs_sub_comm (j : ℝ)] using sum_exp_int_dist_le S j hμ

end ImbrieModel.GraphPivotReservation
