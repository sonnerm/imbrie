import imbrie.ext.weak_link.ProbE1

/-! # Limited level attraction and the probability of missing a weak link -/

noncomputable section
open MeasureTheory Filter Real
open scoped ENNReal Topology
namespace WeakLink

/-- Limited level attraction for the physical weak-link interval Hamiltonians,
with the same quantifiers and outer-measure convention as `BoundedMBL.LLA`. -/
def LLA (ν C : ℝ) : Prop :=
  ∀ (o n : ℕ) (δ : ℝ), 0 < δ →
    law {ω | ¬ IntervalSep ω o n δ} ≤ ENNReal.ofReal (δ ^ ν * C ^ n)

/-- At a spacing of `exp (-a*n)`, the probability bound is geometric in the width. -/
theorem LLA.law_gap_exp {ν C : ℝ} (h : LLA ν C) (o n : ℕ) (a : ℝ) :
    law {ω | ¬ IntervalSep ω o n (exp (-a * n))} ≤
      ENNReal.ofReal ((exp (-a * ν) * C) ^ n) := by
  refine (h o n _ (exp_pos _)).trans_eq ?_
  rw [mul_pow, ← exp_nat_mul, ← exp_mul]
  rw [show -a * (n : ℝ) * ν = (n : ℝ) * (-a * ν) by ring]

theorem unif_lt_abs_eq {t : ℝ} (ht : 0 ≤ t) :
    unif {v : ℝ | t < |v|} = ENNReal.ofReal (1 - t) := by
  have hset : {v : ℝ | t < |v|} ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Ico (-1) (-t) ∪ Set.Ioc t 1 := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_abs, Set.mem_Icc, Set.mem_union,
      Set.mem_Ico, Set.mem_Ioc]
    grind
  have hd : Disjoint (Set.Ico (-1 : ℝ) (-t)) (Set.Ioc t 1) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => by linarith [hx.2, hy.1]
  rw [unif, Measure.smul_apply, Measure.restrict_apply (measurableSet_lt_abs t), hset,
    measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    show -t - -1 = 1 - t by ring, ← two_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Exact probability that none of the `m` independent bonds meets the cut threshold. -/
theorem law_window_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (o m : ℕ) :
    law {ω | ∀ j, o ≤ j → j < o+m → t < |bondVar ω j|} =
      ENNReal.ofReal ((1-t)^m) := by
  let S := (Finset.Ico o (o+m)).map bondIdx
  have hs : {ω | ∀ j, o ≤ j → j < o+m → t < |bondVar ω j|} =
      Set.pi (S : Set (ℕ × Fin 7)) (fun _ => {v : ℝ | t < |v|}) := by
    ext ω
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi)
      exact h j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    · intro h j hj hj'
      exact h (bondIdx j) (Finset.mem_map.mpr ⟨j,Finset.mem_Ico.mpr ⟨hj,hj'⟩,rfl⟩)
  rw [hs, law, Measure.infinitePi_pi (μ := fun _ : ℕ × Fin 7 => unif)
    (fun _ _ => measurableSet_lt_abs t)]
  simp [unif_lt_abs_eq ht, S, ENNReal.ofReal_pow (sub_nonneg.mpr ht')]

/-- Any cut threshold tending to zero misses all internal bonds of an interval
with probability eventually larger than `q^n`, for each fixed `0 < q < 1`. -/
theorem eventually_lt_law_no_cut {t : ℕ → ℝ} (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hlim : Tendsto t atTop (𝓝 0)) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (o : ℕ) :
    ∀ᶠ n in atTop, ENNReal.ofReal (q^n) <
      law {ω | ∀ j, o ≤ j → j < o+(n-1) → t n < |bondVar ω j|} := by
  filter_upwards [ht, hlim.eventually_lt_const (sub_pos.mpr hq'), eventually_ge_atTop 1] with n ht₀ hn hn'
  have hbase : q < 1-t n := by linarith
  rw [law_window_eq ht₀ (by linarith)]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  calc
    q^n < (1-t n)^n := pow_lt_pow_left₀ hbase hq.le (by omega)
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le ..)

/-- Inverting the weak-link coupling at an exponentially small energy. -/
theorem coupling_le_exp_neg_iff (l : ℝ) {m : ℝ} (hm : 1 < m) :
    coupling l ≤ exp (-m) ↔ |l| ≤ (log m) ^ (-(1/4 : ℝ)) := by
  have hlog := log_pos hm
  by_cases hl : l = 0
  · simp [hl, coupling, Real.rpow_nonneg hlog.le, (exp_pos _).le]
  have hp : |l| ^ (-4 : ℝ) = (l⁻¹)^4 := by
    rw [Real.rpow_neg (abs_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← inv_pow, ← abs_inv, ← abs_pow, abs_of_nonneg (by positivity)]
  simp only [coupling, hl, ↓reduceIte]
  rw [exp_le_exp, neg_le_neg_iff, ← log_le_iff_le_exp (by linarith),
    show -(1/4 : ℝ) = (-4 : ℝ)⁻¹ by norm_num,
    le_rpow_inv_iff_of_neg (abs_pos.mpr hl) hlog (by norm_num), hp]

/-- Probability of missing every cut of strength at most `exp (-m)`. -/
theorem law_no_weak_bond (o n : ℕ) {m : ℝ} (hm : exp 1 ≤ m) :
    law {ω | ∀ j, o ≤ j → j < o+(n-1) → exp (-m) < coupling (bondVar ω j)} =
      ENNReal.ofReal ((1 - (log m) ^ (-(1/4 : ℝ))) ^ (n-1)) := by
  have hm' : 1 < m := (one_lt_exp_iff.mpr one_pos).trans_le hm
  have hlog : 1 ≤ log m := (le_log_iff_exp_le (by linarith)).mpr hm
  simp_rw [← not_le (a := coupling _) (b := exp (-m)), coupling_le_exp_neg_iff _ hm', not_le]
  exact law_window_eq (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)) o (n-1)

/-- Even with an exponentially small gap scale, the chance of finding no bond
weak enough for a whole-interval split exceeds every fixed geometric rate. -/
theorem eventually_lt_law_no_weak_bond (o : ℕ) {b q : ℝ} (hb : 0 < b)
    (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (q^n) <
      law {ω | ∀ j, o ≤ j → j < o+(n-1) → exp (-(b*n)) < coupling (bondVar ω j)} := by
  have hbn : Tendsto (fun n : ℕ => b * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  let t (n : ℕ) := (log (b*n)) ^ (-(1/4 : ℝ))
  have hlim : Tendsto t atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).comp (tendsto_log_atTop.comp hbn)
  have ht : ∀ᶠ n in atTop, 0 ≤ t n := (hbn.eventually_gt_atTop 1).mono
    fun n hn => Real.rpow_nonneg (log_pos hn).le _
  filter_upwards [eventually_lt_law_no_cut ht hlim hq hq' o, hbn.eventually_gt_atTop 1]
    with n hn hn'
  simp_rw [← not_le (a := coupling _) (b := exp _), coupling_le_exp_neg_iff _ hn', not_le]
  exact hn

/-- Failure probability for a split that requires both a weak link and a physical
interval gap. The union bound does not require independence between these two tests. -/
theorem LLA.law_split_failure_le {ν C : ℝ} (h : LLA ν C) (o n : ℕ)
    (a : ℝ) {m : ℝ} (hm : exp 1 ≤ m) :
    law ({ω | ¬ IntervalSep ω o n (exp (-a*n))} ∪
      {ω | ∀ j, o ≤ j → j < o+(n-1) → exp (-m) < coupling (bondVar ω j)}) ≤
      ENNReal.ofReal ((exp (-a*ν)*C)^n) +
      ENNReal.ofReal ((1 - (log m)^(-(1/4 : ℝ)))^(n-1)) := by
  exact (measure_union_le ..).trans
    (add_le_add (h.law_gap_exp o n a) (law_no_weak_bond o n hm).le)

end WeakLink
