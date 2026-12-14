import imbrie.ConnectorGradedCount

/-! # Live labels of the connector-graded run: a count with a small base

`ConnectorGradedCount.lean` proves that at most `liveBase^d` live labels of
degree `d` have a given anchor, with `liveBase = 2·exp(35·10^14)`. This file
proves the same statements, for the same predicates `Live`, `LiveAtom` and the
same counted sets (`liveRooted`, `liveAtoms`, `liveReading`,
`liveAtomReading`, `liveShellIdx`; nothing is redefined), with

  `sharpBase = exp 62`,   `Real.log sharpBase = 62`  (`log_sharpBase`).

**Where the old constant came from.** The one-rotation inequality `live_step`
has a free parameter `s > 0`: a new key of degree `n` pays `e^{s}` per unit
of degree of its shells and `exp(fee·n)` with
`fee = 14·polyK k·e^{−s·cut k}/(1 − e^{−s})`. The old file took
`s = (4/5)^k`, for which the fee at the first rotations is of the order of
`polyK ≈ 10^6`; it also bounded `e^{−s·cut k}` by `11!/(s·cut k)^11`. Here
`s = 20·(2/3)^k` (`sl`): then `s·cut k ≥ 20·(5/4)^k ≥ 5(k+4)`, the fees sum
to less than `0.1` (`fee_majorant`), and the exponent is `∑ s = 60` plus
about `1.3`. Second, the sum over the seed degree is done as a geometric
series (`step_sharp`), which removes the factor two in front of `s` of
`class_count_step`.

**What dominates now.** `∑_k s_k = 60`, forced by
`s_k ≳ log(14·polyK k)/cut k` at `k = 0, 1, 2, 3` (`16.3, 10.4, 6.4, 4.2`
when optimized rotation by rotation; total `≈ 44`). `polyK k` is the
placement polynomial of a shell with two connectors; at rotations `0` and
`1` there is no atom at all, so the true number there is `1`, not `polyK`.
This is not exploited here.

**Statements.**
* `live_card_sharp`, `liveAtom_card_sharp`: at most `sharpBase^d` live labels
  (atoms) of degree `d` with a given anchor; uniform in `L`, `N`, `k`, site.
* `live_reading_card_poly`, `liveAtom_reading_card_poly`: at most
  `(6d+1)·sharpBase^d` through a given site; `live_reading_card_sharp`,
  `liveAtom_reading_card_sharp`: the form `(7·sharpBase)^d`.
* `live_shell_card_sharp`: at most `shellPoly (m+1)·sharpBase^m` live shell
  indices of connector degree `m` at any principal (`shellPoly` unchanged).
* `nonzero_card_sharp`: the semantic form for one sample.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.ConnectorGraded.CountSharp
open ImbrieModel.GraphMultisetCount ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphPhysicalClasses
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-! ## One rotation with a geometric sum over the seed degree -/

theorem inv_one_sub_exp_neg_le {s : ℝ} (s0 : 0 < s) :
    0 < 1 - Real.exp (-s) ∧ (1 - Real.exp (-s))⁻¹ ≤ 1 + 1/s := by
  have h1 : Real.exp (-s) ≤ (1+s)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp s])
  have e : s/(1+s) = 1 - (1+s)⁻¹ := by
    field_simp
    ring
  have h2 : s/(1+s) ≤ 1 - Real.exp (-s) := by linarith
  have h3 : 0 < s/(1+s) := by positivity
  refine ⟨h3.trans_le h2, (inv_anti₀ h3 h2).trans_eq ?_⟩
  field_simp
  ring

private theorem geom_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ (1-r)⁻¹ :=
  ((summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
    (tsum_geometric_of_lt_one r0 r1)

/-- One rotation of a count. Compared with `class_count_step` the exponent has
`s` instead of `2s`, and `(1+1/s)/(2ℓ)` instead of `log 2/ℓ`. -/
theorem step_sharp (C C' : ℕ → ℝ) {a s ρ : ℝ} {ℓ : ℕ} (a1 : 1 ≤ a) (s0 : 0 < s) (ρ0 : 0 ≤ ρ)
    (hℓ : 1 ≤ ℓ) (old : ∀ n, C n ≤ a^n)
    (new : ∀ n, C' n ≤ C n + if 2*ℓ ≤ n then
      ∑ b ∈ range n, C b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) else 0) :
    ∀ n, C' n ≤ (a*Real.exp (s + ρ + (1+1/s)/(2*ℓ)))^n := by
  intro n
  have a0 : 0 < a := by linarith
  have ℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  set δ := (1+1/s)/(2*(ℓ:ℝ)) with hδ
  have δ0 : 0 ≤ δ := by positivity
  have target : (a*Real.exp (s + ρ + δ))^n =
      a^n * (Real.exp (s*n) * Real.exp (ρ*n) * Real.exp (δ*n)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have E1 : 1 ≤ Real.exp (s*n) * Real.exp (ρ*n) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by positivity)
  have D1 : 1 ≤ Real.exp (δ*n) := Real.one_le_exp (by positivity)
  have an0 : 0 ≤ a^n := pow_nonneg a0.le n
  rw [target]
  refine (new n).trans ?_
  split_ifs with large
  · obtain ⟨den0, den⟩ := inv_one_sub_exp_neg_le s0
    have q0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have q1 : Real.exp (-s) < 1 := by linarith
    have term (b : ℕ) (hb : b ∈ range n) :
        C b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) ≤
          a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * Real.exp (-s)^b := by
      have le : b ≤ n := (mem_range.mp hb).le
      have es : Real.exp (s*((n-b : ℕ) : ℝ)) = Real.exp (s*n) * Real.exp (-s)^b := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub le]
        ring
      rw [es]
      calc
        _ ≤ a^b * (a^(n-b) * (Real.exp (s*n) * Real.exp (-s)^b) * Real.exp (ρ*n)) :=
          mul_le_mul_of_nonneg_right (old b) (by positivity)
        _ = _ := by
          rw [show a^n = a^b*a^(n-b) by rw [← pow_add, Nat.add_sub_cancel' le]]
          ring
    have total : ∑ b ∈ range n,
        C b * (a^(n-b) * Real.exp (s*((n-b : ℕ) : ℝ)) * Real.exp (ρ*n)) ≤
          a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * (1 + 1/s) := by
      refine (sum_le_sum term).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((geom_le q0 q1 n).trans den) (by positivity)
    have hn : (2:ℝ)*ℓ ≤ n := by exact_mod_cast large
    have arg : 1 + 1/s ≤ δ*n := by
      rw [hδ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    have two : 2 + 1/s ≤ Real.exp (δ*n) := by
      have := Real.add_one_le_exp (1 + 1/s)
      have := Real.exp_le_exp.mpr arg
      linarith
    have EE : 0 ≤ a^n * (Real.exp (s*n) * Real.exp (ρ*n)) := by positivity
    calc
      _ ≤ a^n + a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * (1 + 1/s) := add_le_add (old n) total
      _ ≤ a^n * (Real.exp (s*n) * Real.exp (ρ*n)) +
          a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * (1 + 1/s) := by
        have := mul_le_mul_of_nonneg_left E1 an0
        linarith
      _ = a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * (2 + 1/s) := by ring
      _ ≤ a^n * (Real.exp (s*n) * Real.exp (ρ*n)) * Real.exp (δ*n) :=
        mul_le_mul_of_nonneg_left two EE
      _ = _ := by ring
  · rw [add_zero]
    refine (old n).trans ?_
    have := mul_le_mul E1 D1 zero_le_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this an0]

/-! ## The per-rotation parameters -/

/-- The exponential weight of rotation `k`. -/
def sl (k : ℕ) : ℝ := 20*(2/3:ℝ)^k

/-- The fee of `live_step` at `s = sl k`. -/
def fee (k : ℕ) : ℝ := 2*7*polyK k*(Real.exp (-sl k*cut k)/(1-Real.exp (-sl k)))

/-- The exponent lost at rotation `k`. -/
def loss (k : ℕ) : ℝ := sl k + fee k + (1+1/sl k)/(2*(cut k : ℝ))

/-- The base after `k` rotations. -/
def base (k : ℕ) : ℝ := 2 * Real.exp (∑ j ∈ range k, loss j)

theorem sl_pos (k : ℕ) : 0 < sl k := by unfold sl; positivity

theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  have := (inv_one_sub_exp_neg_le (sl_pos k)).1
  have := polyK_nonneg k
  unfold fee
  positivity

theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by
  have := sl_pos k
  have := fee_nonneg k
  have : (0:ℝ) < cut k := by exact_mod_cast cut_pos k
  unfold loss
  positivity

private theorem cut_real (k : ℕ) : (15/8:ℝ)^k ≤ cut k := by
  have h := Nat.le_ceil ((15/8:ℚ)^k)
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at cast
  exact cast

private theorem inv_cut (k : ℕ) : 1/(cut k : ℝ) ≤ (8/15:ℝ)^k := by
  rw [one_div, show (8/15:ℝ)^k = ((15/8:ℝ)^k)⁻¹ by rw [← inv_pow]; norm_num]
  exact inv_anti₀ (by positivity) (cut_real k)

private theorem inv_sl (k : ℕ) : 1/sl k = (1/20)*(3/2:ℝ)^k := by
  unfold sl
  rw [one_div, mul_inv, ← inv_pow]
  norm_num

theorem exp_five : (128:ℝ) ≤ Real.exp 5 := by
  have h : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  calc
    (128:ℝ) ≤ 2.7^5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 5

/-- The numeral in front of the geometric majorant of `fee`. -/
def feeC : ℝ := 2*7*230496*2/128^4

/-- The fees are geometrically small: `fee k ≤ 0.0241·(3/4)^k`. -/
theorem fee_majorant (k : ℕ) : fee k ≤ feeC*(3/4:ℝ)^k := by
  have hs := sl_pos k
  obtain ⟨den0, den⟩ := inv_one_sub_exp_neg_le hs
  have one : (1:ℝ) ≤ (3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have den' : (1-Real.exp (-sl k))⁻¹ ≤ 2*(3/2:ℝ)^k := by
    rw [inv_sl] at den
    linarith
  have arg : 5*((k+4 : ℕ) : ℝ) ≤ sl k*cut k := by
    have bern := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4) k
    have e : (1 + 1/4:ℝ)^k = (2/3:ℝ)^k*(15/8:ℝ)^k := by
      rw [← mul_pow]
      norm_num
    have c := mul_le_mul_of_nonneg_left (cut_real k) (by positivity : (0:ℝ) ≤ (2/3:ℝ)^k)
    unfold sl
    push_cast
    nlinarith
  have expBound : Real.exp (-(sl k*cut k)) ≤ (1/128:ℝ)^(k+4) := by
    have mono : Real.exp (-(sl k*cut k)) ≤ Real.exp (((k+4 : ℕ) : ℝ) * (-5)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine mono.trans ?_
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) exp_five
  have poly := polyK_le k
  have p0 := polyK_nonneg k
  have e0 : 0 ≤ Real.exp (-(sl k*cut k)) := (Real.exp_pos _).le
  have d0 : 0 ≤ (1-Real.exp (-sl k))⁻¹ := inv_nonneg.mpr den0.le
  calc
    fee k = 2*7*(polyK k*(Real.exp (-(sl k*cut k))*(1-Real.exp (-sl k))⁻¹)) := by
      unfold fee
      rw [neg_mul, div_eq_mul_inv]
      ring
    _ ≤ 2*7*((230496*(64:ℝ)^k)*((1/128:ℝ)^(k+4)*(2*(3/2:ℝ)^k))) := by
      gcongr
    _ = feeC*((64:ℝ)^k*(1/128:ℝ)^k*(3/2:ℝ)^k) := by
      unfold feeC
      rw [pow_add]
      ring
    _ = _ := by
      rw [← mul_pow, ← mul_pow]
      norm_num

private theorem geom_partial {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (k : ℕ) :
    ∑ j ∈ range k, r^j ≤ 1/(1-r) := by
  rw [one_div]
  exact geom_le r0 r1 k

/-- The partial sums of the per-rotation exponent stay below `61.3`. -/
theorem loss_total (k : ℕ) : ∑ j ∈ range k, loss j ≤ 613/10 := by
  have each (j : ℕ) : loss j ≤
      20*(2/3:ℝ)^j + feeC*(3/4:ℝ)^j + ((1/2)*(8/15:ℝ)^j + (1/40)*(4/5:ℝ)^j) := by
    have f := fee_majorant j
    have c0 : (0:ℝ) < cut j := by exact_mod_cast cut_pos j
    have ic := inv_cut j
    have e : (3/2:ℝ)^j*(8/15:ℝ)^j = (4/5:ℝ)^j := by
      rw [← mul_pow]
      norm_num
    have p32 : (0:ℝ) < (3/2:ℝ)^j := by positivity
    have d : (1+1/sl j)/(2*(cut j : ℝ)) ≤ (1/2)*(8/15:ℝ)^j + (1/40)*(4/5:ℝ)^j := by
      rw [inv_sl, ← e]
      calc
        (1 + 1/20*(3/2:ℝ)^j)/(2*(cut j : ℝ)) =
            (1 + 1/20*(3/2:ℝ)^j)/2*(1/(cut j : ℝ)) := by
          field_simp
        _ ≤ (1 + 1/20*(3/2:ℝ)^j)/2*(8/15:ℝ)^j :=
          mul_le_mul_of_nonneg_left ic (by positivity)
        _ = _ := by ring
    have : loss j = sl j + fee j + (1+1/sl j)/(2*(cut j : ℝ)) := rfl
    have : sl j = 20*(2/3:ℝ)^j := rfl
    linarith
  have g₁ := geom_partial (r := 2/3) (by norm_num) (by norm_num) k
  have g₂ := geom_partial (r := 3/4) (by norm_num) (by norm_num) k
  have g₃ := geom_partial (r := 8/15) (by norm_num) (by norm_num) k
  have g₄ := geom_partial (r := 4/5) (by norm_num) (by norm_num) k
  have fC : (0:ℝ) ≤ feeC := by unfold feeC; norm_num
  calc
    _ ≤ ∑ j ∈ range k,
        (20*(2/3:ℝ)^j + feeC*(3/4:ℝ)^j + ((1/2)*(8/15:ℝ)^j + (1/40)*(4/5:ℝ)^j)) :=
      sum_le_sum fun j _ => each j
    _ = 20*∑ j ∈ range k, (2/3:ℝ)^j + feeC*∑ j ∈ range k, (3/4:ℝ)^j +
        ((1/2)*∑ j ∈ range k, (8/15:ℝ)^j + (1/40)*∑ j ∈ range k, (4/5:ℝ)^j) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ 20*(1/(1-2/3)) + feeC*(1/(1-3/4)) + ((1/2)*(1/(1-8/15)) + (1/40)*(1/(1-4/5))) := by
      gcongr
    _ ≤ 613/10 := by unfold feeC; norm_num

theorem base_succ (k : ℕ) : base (k+1) = base k * Real.exp (loss k) := by
  unfold base
  rw [sum_range_succ, Real.exp_add]
  ring

theorem two_le_base (k : ℕ) : 2 ≤ base k := by
  have := Real.one_le_exp (sum_nonneg (fun j (_ : j ∈ range k) => loss_nonneg j))
  unfold base
  linarith

theorem base_mono (k : ℕ) : base k ≤ base (k+1) := by
  rw [base_succ]
  have := Real.one_le_exp (loss_nonneg k)
  nlinarith [two_le_base k]

/-- The count with the rotation-dependent base. -/
theorem live_rate (L N k : ℕ) :
    (∀ m z, ((liveRooted L N k m z).card : ℝ) ≤ (base k)^m) ∧
    (∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ (base k)^m) := by
  induction k with
  | zero =>
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have sub : liveRooted L N 0 m z ⊆ {z} :=
        fun _ hi => mem_singleton.mpr (mem_liveRooted.mp hi).2.1
      have one : (liveRooted L N 0 m z).card ≤ 1 :=
        (card_le_card sub).trans_eq (card_singleton z)
      exact (Nat.cast_le_one.mpr one).trans (one_le_pow₀ (by linarith [two_le_base 0]))
    · have empty : liveAtoms L N 0 m z = ∅ :=
        eq_empty_of_forall_notMem fun Y => Empty.elim (Y : Empty)
      rw [empty, card_empty, Nat.cast_zero]
      exact pow_nonneg (by linarith [two_le_base 0]) m
  | succ k ih =>
    obtain ⟨ihL, ihA⟩ := ih
    have rate := two_le_base k
    have b0 : 0 ≤ base k := by linarith
    refine ⟨fun m z => ?_, fun m z => ?_⟩
    · have h := step_sharp (fun m => ((liveRooted L N k m z).card : ℝ))
        (fun m => ((liveRooted L N (k+1) m z).card : ℝ))
        (a := base k) (s := sl k) (ρ := fee k) (by linarith) (sl_pos k) (fee_nonneg k)
        (cut_pos k) (fun n => ihL n z)
        (live_step L N k rate (sl_pos k) ihL ihA z) m
      rw [base_succ]
      exact h
    · have up : (base k)^m ≤ (base (k+1))^m := pow_le_pow_left₀ b0 (base_mono k) m
      rcases atoms_step L N k m z with h | h
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihA m z).trans up)
      · exact ((Nat.cast_le (α := ℝ)).mpr h).trans ((ihL m z).trans up)

/-! ## The base -/

/-- **The count base.** -/
def sharpBase : ℝ := Real.exp 62

theorem log_sharpBase : Real.log sharpBase = 62 := Real.log_exp 62

/-- The logarithm of the base is at most `62`. -/
theorem log_sharpBase_le : Real.log sharpBase ≤ 62 := log_sharpBase.le

theorem one_le_sharpBase : 1 ≤ sharpBase := Real.one_le_exp (by norm_num)

theorem base_le (k : ℕ) : base k ≤ sharpBase := by
  have two : (2:ℝ) ≤ Real.exp (7/10) := by
    have h : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    calc
      (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h
  have e : sharpBase = Real.exp (7/10) * Real.exp (613/10) := by
    unfold sharpBase
    rw [← Real.exp_add]
    norm_num
  rw [e]
  unfold base
  exact mul_le_mul two (Real.exp_le_exp.mpr (loss_total k)) (Real.exp_pos _).le
    (Real.exp_pos _).le

/-- **Live labels.** At every rotation `k`, in every box `L` and for every
arity cutoff `N`, at most `sharpBase^d` live labels of degree `d` have a given
anchor. -/
theorem live_card_sharp (L N k d : ℕ) (z : Fin L) :
    ((liveRooted L N k d z).card : ℝ) ≤ sharpBase^d :=
  ((live_rate L N k).1 d z).trans
    (pow_le_pow_left₀ (by linarith [two_le_base k]) (base_le k) d)

/-- **Live atoms.** At most `sharpBase^d` live atoms of degree `d` have a given
anchor. -/
theorem liveAtom_card_sharp (L N k d : ℕ) (z : Fin L) :
    ((liveAtoms L N k d z).card : ℝ) ≤ sharpBase^d :=
  ((live_rate L N k).2 d z).trans
    (pow_le_pow_left₀ (by linarith [two_le_base k]) (base_le k) d)

/-- The semantic form, for one sample: labels of degree `d` anchored at `z`
whose row is not identically zero. -/
theorem nonzero_card_sharp (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k d : ℕ) (z : Fin L) :
    (((univ.filter fun i : (cfamily L N k).Label => (cfamily L N k).degree i = d ∧
      Count.anchor L N k i = z ∧ ∃ t, (csnapshot γ ω o L N k).rows i t ≠ 0).card : ℕ) : ℝ) ≤
      sharpBase^d := by
  refine le_trans ?_ (live_card_sharp L N k d z)
  exact_mod_cast card_le_card fun i hi => by
    obtain ⟨deg, an, t, ne⟩ := (mem_filter.mp hi).2
    exact mem_liveRooted.mpr ⟨deg, an, live_of_nonzero γ ω o L N k i t ne⟩

/-! ## Labels through a site -/

private theorem near_count {ι : Type*} [DecidableEq ι] (y r : ℕ) (S : Fin L → Finset ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z, ((S z).card : ℝ) ≤ b) :
    ((((nearSites L y r).biUnion S).card : ℕ) : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ z ∈ nearSites L y r, ((S z).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := nearSites L y r) (t := S))
    _ ≤ ∑ _z ∈ nearSites L y r, b := sum_le_sum fun z _ => h z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearSites_card (L := L) y r) hb

private theorem width (d : ℕ) : (6*(d:ℝ)+1) ≤ (7:ℝ)^d := by
  have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 6) d
  norm_num at this
  linarith

private theorem reading_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (R : Fin L → Finset ι)
    (x d : ℕ) (sub : S ⊆ (nearSites L x (3*d)).biUnion R)
    (h : ∀ z, ((R z).card : ℝ) ≤ sharpBase^d) : (S.card : ℝ) ≤ (6*d+1)*sharpBase^d := by
  have p0 : 0 ≤ sharpBase^d := pow_nonneg (zero_le_one.trans one_le_sharpBase) d
  calc
    (S.card : ℝ) ≤ (((nearSites L x (3*d)).biUnion R).card : ℕ) := by
      exact_mod_cast card_le_card sub
    _ ≤ (2*((3*d : ℕ) : ℝ)+1)*sharpBase^d := near_count x (3*d) R p0 h
    _ = _ := by
      push_cast
      ring

private theorem poly_to_pow (c : ℝ) (d : ℕ) (h : c ≤ (6*d+1)*sharpBase^d) :
    c ≤ (7*sharpBase)^d := by
  have p0 : 0 ≤ sharpBase^d := pow_nonneg (zero_le_one.trans one_le_sharpBase) d
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (width d) p0)

/-- Live labels of degree `d` whose declared interval contains a given site:
at most `(6d+1)·sharpBase^d`. -/
theorem live_reading_card_poly (L N k d x : ℕ) :
    ((liveReading L N k d x).card : ℝ) ≤ (6*d+1)*sharpBase^d := by
  refine reading_bound _ (liveRooted L N k d) x d (fun i hi => ?_) (live_card_sharp L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hi).2
  have an := Count.anchor_mem k i
  have sp := live_span L N k i lv
  exact mem_biUnion.mpr ⟨Count.anchor L N k i, mem_nearSites.mpr (by omega),
    mem_liveRooted.mpr ⟨deg, rfl, lv⟩⟩

/-- Live atoms of degree `d` whose declared interval contains a given site:
at most `(6d+1)·sharpBase^d`. -/
theorem liveAtom_reading_card_poly (L N k d x : ℕ) :
    ((liveAtomReading L N k d x).card : ℝ) ≤ (6*d+1)*sharpBase^d := by
  refine reading_bound _ (liveAtoms L N k d) x d (fun Y hY => ?_) (liveAtom_card_sharp L N k d)
  obtain ⟨deg, lv, h1, h2⟩ := (mem_filter.mp hY).2
  have an := atomAnchor_mem k Y
  have sp := liveAtom_span L N k Y lv
  exact mem_biUnion.mpr ⟨atomAnchor L N k Y, mem_nearSites.mpr (by omega),
    mem_liveAtoms.mpr ⟨deg, rfl, lv⟩⟩

/-- The shape of `live_reading_card_le`: at most `(7·sharpBase)^d`. -/
theorem live_reading_card_sharp (L N k d x : ℕ) :
    ((liveReading L N k d x).card : ℝ) ≤ (7*sharpBase)^d :=
  poly_to_pow _ d (live_reading_card_poly L N k d x)

/-- The shape of `liveAtom_reading_card_le`: at most `(7·sharpBase)^d`. -/
theorem liveAtom_reading_card_sharp (L N k d x : ℕ) :
    ((liveAtomReading L N k d x).card : ℝ) ≤ (7*sharpBase)^d :=
  poly_to_pow _ d (liveAtom_reading_card_poly L N k d x)

/-! ## Shells of one principal

`idx_card` and its lemmas are private in `ConnectorGradedCount.lean`; they are
restated here without change. -/

private theorem mem_conSet_none (k y : ℕ) : (none : Con (cfamily L N k)) ∈ conSet L N k y 0 :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun _ h => by cases h⟩

private theorem mem_conSet_some {k y : ℕ} {A : (cfamily L N k).atoms.Label}
    (lA : LiveAtom L N k A) (h1 : (cfamily L N k).atomLeft A ≤ y)
    (h2 : y ≤ (cfamily L N k).atomRight A) :
    (some A : Con (cfamily L N k)) ∈ conSet L N k y ((cfamily L N k).atoms.degree A) :=
  mem_filter.mpr ⟨mem_univ _, rfl, fun B h => by
    cases Option.some.inj h
    exact ⟨lA, h1, h2⟩⟩

private theorem conSet_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m) (y m : ℕ) :
    ((conSet L N k y m).card : ℝ) ≤ (6*m+2)*a^m := by
  have sub : conSet L N k y m ⊆
      insert none (((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image some) := by
    rintro (_ | A) hc
    · exact mem_insert_self _ _
    · obtain ⟨deg, live⟩ := (mem_filter.mp hc).2
      obtain ⟨lA, h1, h2⟩ := live A rfl
      have an := atomAnchor_mem k A
      have sp := liveAtom_span L N k A lA
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      refine mem_insert_of_mem (mem_image_of_mem _ (mem_biUnion.mpr
        ⟨atomAnchor L N k A, mem_nearSites.mpr (by omega), mem_liveAtoms.mpr ⟨deg', rfl, lA⟩⟩))
  have c1 := (card_le_card sub).trans (card_insert_le _ _)
  have c2 : ((((nearSites L y (3*m)).biUnion (liveAtoms L N k m)).image
      (some : _ → Con (cfamily L N k))).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m :=
    (Nat.cast_le.mpr card_image_le).trans
      (near_count y (3*m) _ (by positivity) (oldA m))
  have one : (1:ℝ) ≤ a^m := one_le_pow₀ a1
  have c3 : ((conSet L N k y m).card : ℝ) ≤ (2*(3*m : ℕ)+1)*a^m + 1 := by
    have : ((conSet L N k y m).card : ℝ) ≤ ((((nearSites L y (3*m)).biUnion
        (liveAtoms L N k m)).image (some : _ → Con (cfamily L N k))).card + 1 : ℕ) := by
      exact_mod_cast c1
    push_cast at this ⊢
    push_cast at c2
    linarith
  push_cast at c3
  nlinarith

private def enc {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    ShellIdx C m n → Fin 6 × ℕ × ℕ × C × C
  | .inl _ => (0, l, 0, c0, c0)
  | .inr (.inl (x, Y)) => (1, x.val, 0, Y, c0)
  | .inr (.inr (.inl (k, Y))) => (2, l, k.val, c0, Y)
  | .inr (.inr (.inr (.inl (x, k, Y)))) => (3, x.val, k.val, Y, c0)
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) => (4, x.val, k.val, Y, Y')
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) => (5, x.val, k.val, Y, Y')

private theorem enc_injective {C : Type} {m n : ℕ} (l : ℕ) (c0 : C) :
    Function.Injective (enc (m := m) (n := n) l c0) := by
  intro σ σ' h
  rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩ <;>
    rcases σ' with _ | ⟨x', Z⟩ | ⟨κ', Z⟩ | ⟨x', κ', Z⟩ | ⟨x', κ', Z, Z'⟩ | ⟨x', κ', Z, Z'⟩ <;>
    simp [enc, Fin.val_inj] at h ⊢ <;> exact h

private theorem sp_cases {F : CFamily L} {la : F.atoms.Label → Prop} {x y : ℕ} {Y : Con F}
    (h : Sp F la x y Y) : ∃ A, Y = some A ∧ la A ∧ F.atomLeft A ≤ x ∧ y ≤ F.atomRight A := by
  rcases Y with _ | A
  · exact h.elim
  · exact ⟨A, rfl, h⟩

/-- A label has at most `shellPoly M · a^m` live shell indices of connector
degree `m < M`, if live atoms are counted by `a`. -/
private theorem idx_card {k : ℕ} {a : ℝ} (a1 : 1 ≤ a)
    (oldA : ∀ m z, ((liveAtoms L N k m z).card : ℝ) ≤ a^m)
    {l r nn : ℕ} (hlr : l ≤ r) {m M : ℕ} (hM : m < M)
    (S : Finset (ShellIdx (Con (cfamily L N k)) l nn))
    (hS : ∀ σ ∈ S, LiveIdx (cfamily L N k) (LiveAtom L N k) l r σ ∧
      σ.conDeg (conDeg (cfamily L N k)) = m) :
    (S.card : ℝ) ≤ shellPoly M * a^m := by
  let pairs : Finset (Con (cfamily L N k) × Con (cfamily L N k)) :=
    (range (m+1)).biUnion fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)
  let target : Finset (Fin 6 × ℕ × ℕ × Con (cfamily L N k) × Con (cfamily L N k)) :=
    univ ×ˢ Icc (l - 3*M) l ×ˢ range (3*M+1) ×ˢ pairs
  have put : ∀ (kind : Fin 6) (x κ : ℕ) (Y Y' : Con (cfamily L N k)) (m1 : ℕ),
      l ≤ x + 3*M → x ≤ l →
      κ ≤ 3*M → m1 ≤ m → Y ∈ conSet L N k l m1 → Y' ∈ conSet L N k r (m - m1) →
      (kind, x, κ, Y, Y') ∈ target := by
    intro kind x κ Y Y' m1 h1 h2 h3 h4 h5 h6
    simp only [target, pairs, mem_product, mem_univ, mem_Icc, mem_range, mem_biUnion, true_and]
    exact ⟨⟨by omega, h2⟩, by omega, m1, by omega, h5, h6⟩
  have sp := liveAtom_span L N k
  have maps : ∀ σ ∈ S, enc l (none : Con (cfamily L N k)) σ ∈ target := by
    intro σ hσ
    obtain ⟨live, deg⟩ := hS σ hσ
    rcases σ with _ | ⟨x, Y⟩ | ⟨κ, Y⟩ | ⟨x, κ, Y⟩ | ⟨x, κ, Y, Y'⟩ | ⟨x, κ, Y, Y'⟩
    · have deg' : 0 = m := deg
      refine put 0 l 0 none none 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [← deg']
      exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 1 x.val 0 (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) h2
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      refine put 2 l κ.val none (some A) 0 (by omega) le_rfl (by omega) (by omega)
        (mem_conSet_none k l) ?_
      rw [Nat.sub_zero, ← deg']
      exact mem_conSet_some lA h1 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live
      have deg' : (cfamily L N k).atoms.degree A = m := deg
      have s := sp A lA
      have := x.isLt
      refine put 3 x.val κ.val (some A) none m (by omega) (by omega) (by omega) le_rfl ?_ ?_
      · rw [← deg']
        exact mem_conSet_some lA (by omega) (by omega)
      · rw [Nat.sub_self]
        exact mem_conSet_none k r
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 4 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega)
        (by omega) (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
    · obtain ⟨A, rfl, lA, h1, h2⟩ := sp_cases live.1
      obtain ⟨B, rfl, lB, h3, h4⟩ := sp_cases live.2
      have deg' : (cfamily L N k).atoms.degree A + (cfamily L N k).atoms.degree B = m := deg
      have s := sp A lA
      have s' := sp B lB
      have := x.isLt
      have e : m - (cfamily L N k).atoms.degree A = (cfamily L N k).atoms.degree B := by omega
      refine put 5 x.val κ.val (some A) (some B) ((cfamily L N k).atoms.degree A) (by omega)
        (by omega) (by omega) (by omega) (mem_conSet_some lA (by omega) h2) ?_
      rw [e]
      exact mem_conSet_some lB h3 (by omega)
  have inj := card_le_card_of_injOn (enc l (none : Con (cfamily L N k))) maps
    (fun _ _ _ _ eq => enc_injective l none eq)
  have a0 : 0 ≤ a := by linarith
  have M1 : (m:ℝ) + 1 ≤ M := by exact_mod_cast hM
  have pairsCard : (pairs.card : ℝ) ≤ M*(6*M+2)^2*a^m := by
    have each (m1 : ℕ) (h1 : m1 ∈ range (m+1)) :
        (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) ≤ (6*M+2)^2*a^m := by
      have le : m1 ≤ m := Nat.lt_succ_iff.mp (mem_range.mp h1)
      have b1 := conSet_card a1 oldA l m1
      have b2 := conSet_card a1 oldA r (m - m1)
      have e1 : (6*(m1:ℝ)+2) ≤ 6*M+2 := by
        have : (m1:ℝ) ≤ m := by exact_mod_cast le
        linarith
      have e2 : (6*((m - m1 : ℕ):ℝ)+2) ≤ 6*M+2 := by
        have : ((m - m1 : ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m m1
        linarith
      rw [card_product, Nat.cast_mul]
      calc
        _ ≤ ((6*M+2)*a^m1) * ((6*M+2)*a^(m - m1)) :=
          mul_le_mul (b1.trans (mul_le_mul_of_nonneg_right e1 (pow_nonneg a0 _)))
            (b2.trans (mul_le_mul_of_nonneg_right e2 (pow_nonneg a0 _)))
            (Nat.cast_nonneg _) (by positivity)
        _ = (6*M+2)^2*(a^m1*a^(m - m1)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' le]
    calc
      (pairs.card : ℝ) ≤ ∑ m1 ∈ range (m+1),
          (((conSet L N k l m1 ×ˢ conSet L N k r (m - m1)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range (m+1))
          (t := fun m1 => conSet L N k l m1 ×ˢ conSet L N k r (m - m1)))
      _ ≤ ∑ _m1 ∈ range (m+1), (6*M+2)^2*a^m := sum_le_sum each
      _ = ((m:ℝ)+1)*((6*M+2)^2*a^m) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ M*((6*M+2)^2*a^m) := mul_le_mul_of_nonneg_right M1 (by positivity)
      _ = _ := by ring
  have iccCard : ((Icc (l - 3*M) l).card : ℝ) ≤ 3*M+1 := by
    have : (Icc (l - 3*M) l).card ≤ 3*M+1 := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast this
  have targetCard : (target.card : ℝ) =
      6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := by
    simp only [target, card_product, card_univ, Fintype.card_fin, card_range]
    push_cast
    ring
  calc
    (S.card : ℝ) ≤ target.card := by exact_mod_cast inj
    _ = 6 * ((Icc (l - 3*M) l).card * ((3*M+1) * pairs.card)) := targetCard
    _ ≤ 6 * ((3*M+1) * ((3*M+1) * (M*(6*M+2)^2*a^m))) := by
      gcongr
    _ = shellPoly M * a^m := by unfold shellPoly; ring

/-- **Live shells of one principal.** Any label `i` of rotation `k` has at
most `shellPoly (m+1)·sharpBase^m` live shell indices of connector degree
`m`; the bound does not depend on `i` or its degree. -/
theorem live_shell_card_sharp (L N k : ℕ) (i : (cfamily L N k).Label) (m : ℕ) :
    ((liveShellIdx L N k i m).card : ℝ) ≤ shellPoly (m+1) * sharpBase^m := by
  have o := Count.anchor_mem k i
  exact idx_card one_le_sharpBase (fun m z => liveAtom_card_sharp L N k m z) (o.1.trans o.2)
    (Nat.lt_succ_self m) _ (fun σ hσ => (mem_filter.mp hσ).2)

/-! ## A lower bound at rotation one

At rotation `1` every label is a new key: the bare flip at `z` as seed and a
multiset of base shells of bare flips. For degree `2` (one shell, at a site
`y`) the key is live when `|y − z| ≤ 3`. These keys are constructed here; so
the counted sets are not empty and the base of any bound `C^d` is at least
`√7`. Not formalized (enumeration by a script, from the definition of `Live`
at rotation `1`: multisets `M` of `d − 1` sites with
`max({z} ∪ M) − min({z} ∪ M) ≤ 3d − 3`): for an interior site and
`N ≥ d − 1` the number of live labels of degree `d = 2, 3, 4, 5` anchored at
a site is `7, 70, 715, 7280`, and it grows like `(256/27)^d ≈ 9.48^d`. -/

private theorem pair_key (hN : 0 < N) (z y : Fin L) (h1 : z.val ≤ y.val + 3)
    (h2 : y.val ≤ z.val + 3) :
    ∃ x : (cfamily L N 1).Label, x ∈ liveRooted L N 1 2 z ∧
      (cfamily L N 1).flip x = (Pi.single z 1 + (Pi.single y 1 + 0) : Config L) := by
  have acc : accepted (cfamily L N 0).toFamily (cut 1) (y : (cfamily L N 0).Label) := by
    refine ⟨?_, ?_⟩
    · change 1 < cut 1
      rw [first_cuts.2.1]
      norm_num
    · change (Pi.single y 1 : Config L) ≠ 0
      intro h
      have := congrFun h y
      simp at this
  let pr : Principal (cfamily L N 0) (cut 1) := ⟨y, acc⟩
  let q : (shells (cfamily L N 0) (cut 1)).Label := ⟨pr, .inl ()⟩
  let w : Word (shells (cfamily L N 0) (cut 1)).Label (cfamily L N 0).Label 1 := (q, z)
  let c : (layer (shells (cfamily L N 0) (cut 1)) (cfamily L N 0).toFamily
      ((⟨0, hN⟩ : Fin N).val+1)).Label := ⟨key 1 w, mem_image_of_mem _ (mem_univ w)⟩
  have only : ∀ q' ∈ c.val.2, q' = q := fun q' hq' =>
    List.mem_singleton.mp (Multiset.mem_coe.mp hq')
  refine ⟨Sum.inr ⟨⟨0, hN⟩, c⟩, mem_liveRooted.mpr ⟨rfl, rfl, ⟨trivial, ?_, ?_⟩⟩, rfl⟩
  · intro q' hq'
    rw [only q' hq']
    exact ⟨trivial, trivial⟩
  · have hr : keyRight (cfamily L N 0) (shells (cfamily L N 0) (cut 1))
        (shellRight (cfamily L N 0) (cut 1)) 1 c ≤
        max (min (z.val + 1) (L - 1)) (min (y.val + 1) (L - 1)) := by
      apply max'_le
      intro v hv
      rcases mem_insert.mp hv with h | h
      · rw [h]
        exact le_max_left _ _
      · obtain ⟨q', hq', rfl⟩ := mem_image.mp h
        rw [only q' (Multiset.mem_toFinset.mp hq')]
        exact le_max_right _ _
    have hl : min (z.val - 1) (y.val - 1) ≤
        keyLeft (cfamily L N 0) (shells (cfamily L N 0) (cut 1))
          (shellLeft (cfamily L N 0) (cut 1)) 1 c := by
      apply le_min'
      intro v hv
      rcases mem_insert.mp hv with h | h
      · rw [h]
        exact min_le_left _ _
      · obtain ⟨q', hq', rfl⟩ := mem_image.mp h
        rw [only q' (Multiset.mem_toFinset.mp hq')]
        exact min_le_right _ _
    change keyRight (cfamily L N 0) (shells (cfamily L N 0) (cut 1))
        (shellRight (cfamily L N 0) (cut 1)) 1 c + 1 ≤
      keyLeft (cfamily L N 0) (shells (cfamily L N 0) (cut 1))
        (shellLeft (cfamily L N 0) (cut 1)) 1 c + 3 * 2
    omega

/-- **Lower bound.** At rotation `1` the live labels of degree `2` anchored at
`z` are at least as many as the sites within distance three of `z`. -/
theorem rotation_one_lower (L N : ℕ) (hN : 0 < N) (z : Fin L) :
    (nearSites L z.val 3).card ≤ (liveRooted L N 1 2 z).card := by
  choose f hf using fun (y : {y : Fin L // z.val ≤ y.val + 3 ∧ y.val ≤ z.val + 3}) =>
    pair_key (N := N) hN z y.val y.property.1 y.property.2
  rw [← card_attach]
  refine card_le_card_of_injOn (fun y => f ⟨y.val, mem_nearSites.mp y.property⟩)
    (fun y _ => (hf _).1) ?_
  intro y _ y' _ eq
  have e := (hf ⟨y.val, mem_nearSites.mp y.property⟩).2.symm.trans
    ((congrArg (cfamily L N 1).flip eq).trans (hf ⟨y'.val, mem_nearSites.mp y'.property⟩).2)
  have e' := add_left_cancel e
  rw [add_zero, add_zero] at e'
  apply Subtype.ext
  by_contra ne
  have := congrFun e' y.val
  rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
  exact absurd this (by decide)

/-- Away from the boundary there are seven sites within distance three. -/
theorem nearSites_interior (L : ℕ) (z : Fin L) (h1 : 3 ≤ z.val) (h2 : z.val + 3 < L) :
    (nearSites L z.val 3).card = 7 := by
  apply le_antisymm (nearSites_card z.val 3)
  have inj := card_le_card_of_injOn (s := (univ : Finset (Fin 7))) (t := nearSites L z.val 3)
    (fun i => (⟨z.val - 3 + i.val, by have := i.isLt; omega⟩ : Fin L))
    (fun i _ => mem_nearSites.mpr (by
      have := i.isLt
      change z.val ≤ z.val - 3 + i.val + 3 ∧ z.val - 3 + i.val ≤ z.val + 3
      omega))
    (fun i _ j _ eq => Fin.ext (by
      have := congrArg Fin.val eq
      change z.val - 3 + i.val = z.val - 3 + j.val at this
      omega))
  simpa using inj

/-- **Non-vacuity of the count, and what an honest base must exceed.** For an
interior site and `N ≥ 1`, between `7` and `sharpBase^2` live labels of degree
`2` are anchored at the site at rotation `1`. -/
theorem rotation_one_degree_two (L N : ℕ) (hN : 0 < N) (z : Fin L) (h1 : 3 ≤ z.val)
    (h2 : z.val + 3 < L) :
    7 ≤ (liveRooted L N 1 2 z).card ∧ ((liveRooted L N 1 2 z).card : ℝ) ≤ sharpBase^2 :=
  ⟨(nearSites_interior L z h1 h2).symm.le.trans (rotation_one_lower L N hN z),
    live_card_sharp L N 1 2 z⟩

end ImbrieModel.GraphRotation.ConnectorGraded.CountSharp
