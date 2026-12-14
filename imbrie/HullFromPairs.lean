import imbrie.ScaleClass

/-! # From two-site connectivity to the anchored hull law

A finite footprint of diameter `d` has at most `d+1` sites. When its collar
reaches an anchor, the left endpoint has at most `5(d+1)` placements. The
endpoint law pays this counting factor and the sum over diameters.
-/

noncomputable section
open MBL MeasureTheory BoundedMBL.Multiscale
open scoped ENNReal Classical
namespace ImbrieModel.Multiscale

private def profile (n : ℕ) : ℝ := 1 + Real.log (1 + (n : ℝ)) ^ 2

private theorem profile_compare {m d : ℕ} (le : m ≤ d+1) : profile m ≤ 3 * profile d := by
  let y := Real.log (1+(d:ℝ))
  have m0 : 0 ≤ Real.log (1+(m:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have size : (m:ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast le
  have logle := Real.log_le_log (by positivity : 0 < 1+(m:ℝ))
    (show 1+(m:ℝ) ≤ 2*(1+(d:ℝ)) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at logle
  have l2 : Real.log 2 ≤ 1 := by convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) using 1; norm_num
  have ls : Real.log (1+(m:ℝ)) ≤ 1+y := by dsimp [y]; linarith
  have sq := pow_le_pow_left₀ m0 ls 2
  change 1+Real.log (1+(m:ℝ))^2 ≤ 3*(1+y^2)
  nlinarith only [sq,sq_nonneg (y-1)]

private theorem placement_price {A : ℝ} (hA : 0 < A) {m d : ℕ} (le : m ≤ d+1) :
    (1 + (d:ℝ)) * Real.exp (-A * profile d) ≤
      Real.exp (9/(2*A)) * Real.exp (-(A/6) * profile m) / (1+(d:ℝ))^2 := by
  let x := 1 + (d:ℝ)
  have x0 : 0 < x := by dsimp [x]; positivity
  have young : 3 * Real.log x ≤ A/2*(Real.log x)^2 + 9/(2*A) := by
    have hn : 0 < 2*A := by positivity
    have e : 3*Real.log x - A/2*(Real.log x)^2 ≤ 9/(2*A) := by
      apply (le_div_iff₀ hn).mpr
      nlinarith only [sq_nonneg (A*Real.log x-3)]
    linarith
  have hl := mul_le_mul_of_nonneg_left (profile_compare le) (show 0 ≤ A/6 by positivity)
  change x * Real.exp _ ≤ _ / x^2
  rw [le_div_iff₀ (sq_pos_of_pos x0)]
  calc
    x * Real.exp (-A*profile d) * x^2 = Real.exp (3*Real.log x - A*profile d) := by
      rw [sub_eq_add_neg, Real.exp_add, show 3*Real.log x = (3:ℕ)*Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log x0, neg_mul]
      ring
    _ ≤ Real.exp (9/(2*A) + -(A/6)*profile m) := by
      apply Real.exp_le_exp.mpr
      change _ ≤ _ at hl
      change A/6*profile m ≤ A/6*(3*(1+(Real.log x)^2)) at hl
      change 3*Real.log x-A*(1+(Real.log x)^2) ≤ _
      linarith only [young, hl, hA]
    _ = _ := Real.exp_add ..

/-- The inverse-square counting tail has a bound independent of volume. -/
private theorem inverse_square_sum (L : ℕ) :
    ∑ d ∈ Finset.range L, (1/(1+(d:ℝ))^2) ≤ 2 := by
  have strong (n : ℕ) : ∑ d ∈ Finset.range n, (1/(1+(d:ℝ))^2) ≤ 2-2/(1+(n:ℝ)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      apply (add_le_add_left ih _).trans
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      field_simp
      nlinarith
  have hn : 0 ≤ 2/(1+(L:ℝ)) := by positivity
  exact (strong L).trans (by linarith)

private def placement (i d : ℕ) := Finset.Icc (i-(2*d+1)) (i+(2*d+1))

private theorem placement_count (i d : ℕ) : (placement i d).card ≤ 5*(d+1) := by
  rw [placement, Nat.card_Icc]
  omega

/-- A common-footprint estimate at two fixed sites, including coincident sites
for singleton footprints, implies the scale class's anchored size estimate.
It applies even when footprints overlap or have holes. -/
theorem nearHull_law_of_pairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (B : Ω → Hulls L) {A F : ℝ} (hA : 0 < A) (hF : 0 ≤ F)
    (pairs : ∀ x y : Fin L, x ≤ y →
      μ {ω | ∃ I ∈ B ω, x ∈ I ∧ y ∈ I} ≤ ENNReal.ofReal
        (F * Real.exp (-A * (1+Real.log (1+((y.val-x.val:ℕ):ℝ))^2)))) (i : Fin L) (m : ℕ) :
    μ {ω | ∃ I ∈ B ω, NearHull i I ∧ m ≤ I.card} ≤ ENNReal.ofReal
      ((10 * F * Real.exp (9/(2*A))) * Real.exp (-(A/6) * (1+Real.log (1+(m:ℝ))^2))) := by
  let test (a d : ℕ) : Set Ω := if fits : a+d < L then
    {ω | ∃ I ∈ B ω, (⟨a, by omega⟩ : Fin L) ∈ I ∧ (⟨a+d, fits⟩ : Fin L) ∈ I} else ∅
  let E (d : ℕ) : Set Ω := if m ≤ d+1 then ⋃ a ∈ placement i.val d, test a d else ∅
  have cover : {ω | ∃ I ∈ B ω, NearHull i I ∧ m ≤ I.card} ⊆ ⋃ d ∈ Finset.range L, E d := by
    rintro ω ⟨I, hi, ⟨j, hj, near⟩, hm⟩
    have ne : I.Nonempty := ⟨j,hj⟩
    let a := I.min' ne
    let b := I.max' ne
    have lo : a.val ≤ j.val := Finset.min'_le _ _ hj
    have hi' : j.val ≤ b.val := Finset.le_max' _ _ hj
    have ab : a.val ≤ b.val := lo.trans hi'
    let d := b.val-a.val
    have ends : a.val+d = b.val := by dsimp [d]; omega
    have card : I.card ≤ d+1 := by
      have sub : I ⊆ Finset.Icc a b := fun z hz => Finset.mem_Icc.mpr
        ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
      have bound := Finset.card_le_card sub
      rw [Fin.card_Icc] at bound
      dsimp [d]; omega
    have fits : a.val+d < L := ends ▸ b.isLt
    refine Set.mem_iUnion₂.mpr ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
    change ω ∈ (if m ≤ d+1 then _ else ∅)
    rw [ite_eq_left (hm.trans card)]
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
    refine Set.mem_iUnion₂.mpr ⟨a.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    change ω ∈ (if h : a.val+d<L then _ else ∅)
    rw [dite_eq_left fits]
    exact ⟨I, hi, Finset.min'_mem I ne, (show (⟨a.val+d,fits⟩ : Fin L) = b from Fin.ext ends) ▸ Finset.max'_mem I ne⟩
  let K := 5*F * Real.exp (9/(2*A)) * Real.exp (-(A/6)*profile m)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have per (d : ℕ) : μ (E d) ≤ ENNReal.ofReal (K * (1/(1+(d:ℝ))^2)) := by
    by_cases large : m ≤ d+1
    · simp only [E, ite_eq_left large]
      have pair (a : ℕ) : μ (test a d) ≤ ENNReal.ofReal (F*Real.exp (-A*profile d)) := by
        by_cases fits : a+d < L
        · simp only [test, dite_eq_left fits]
          simpa only [Nat.add_sub_cancel_left,profile] using
            (pairs ⟨a,by omega⟩ ⟨a+d,fits⟩ (by change a ≤ a+d; omega))
        · simp [test,fits]
      refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum (fun a _ => pair a)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have bound : ((placement i.val d).card : ℝ) ≤ 5*(1+(d:ℝ)) := by
        simpa [add_comm] using (show ((placement i.val d).card : ℝ) ≤ 5*((d:ℝ)+1) by
          exact_mod_cast placement_count i.val d)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (5*(1+(d:ℝ))) * (F*Real.exp (-A*profile d)) :=
          mul_le_mul_of_nonneg_right bound (by positivity)
        _ = 5*F*((1+(d:ℝ))*Real.exp (-A*profile d)) := by ring
        _ ≤ 5*F*(Real.exp (9/(2*A))*Real.exp (-(A/6)*profile m)/(1+(d:ℝ))^2) :=
          mul_le_mul_of_nonneg_left (placement_price hA large) (by positivity)
        _ = _ := by dsimp [K]; ring
    · simp [E, large]
  refine (measure_mono cover).trans ((measure_biUnion_finset_le ..).trans
    ((Finset.sum_le_sum (fun d _ => per d)).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ K*2 := mul_le_mul_of_nonneg_left (inverse_square_sum L) hK
    _ = _ := by dsimp [K,profile]; ring

/-- A lower bound on the two-site exponent fixes the prefactor uniformly as
the coupling varies. The target exponent may be any rate up to one sixth
of the input exponent. -/
theorem hullPrice_of_pair_connectivity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (B : Ω → Hulls L) {A A₀ F t : ℝ} (p : Prices t) (h₀ : 0 < A₀) (lower : A₀ ≤ A)
    (hF : 0 ≤ F) (factor : 10*F*Real.exp (9/(2*A₀)) ≤ p.hullFactor)
    (rate : p.hullRate*t ≤ A/6)
    (pairs : ∀ x y : Fin L, x ≤ y → μ {ω | ∃ I ∈ B ω, x ∈ I ∧ y ∈ I} ≤ ENNReal.ofReal
      (F * Real.exp (-A * (1+Real.log (1+((y.val-x.val:ℕ):ℝ))^2)))) (i : Fin L) (m : ℕ) :
    μ {ω | ∃ I ∈ B ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m := by
  refine (nearHull_law_of_pairs μ B (h₀.trans_le lower) hF pairs i m).trans (ENNReal.ofReal_le_ofReal ?_)
  have divle : 9/(2*A) ≤ 9/(2*A₀) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left lower (by norm_num))
  have coeff := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr divle)
    (show 0 ≤ 10*F by positivity)).trans factor
  apply mul_le_mul coeff _ (Real.exp_pos _).le (by exact le_trans (by positivity) coeff)
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ profile m := by unfold profile; positivity
  have h := mul_le_mul_of_nonneg_right rate hp
  change -(A/6)*profile m ≤ -p.hullRate*t*profile m
  linarith

/-- The log-squared exponent in equation (4.33), expressed in the scale
class's distance convention. -/
def pairExponent (q c : ℝ) := (-Real.log q) * min 1 c / 33

private theorem source_profile (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (min 1 c / 33) * profile d ≤ 1 + c * Real.log (max ((d:ℝ)/4) 1)^2 := by
  let x := max ((d:ℝ)/4) 1
  have hx : 1 ≤ x := le_max_right _ _
  have dx : (d:ℝ)/4 ≤ x := le_max_left _ _
  have xpos := zero_lt_one.trans_le hx
  have upper := Real.log_le_log (by positivity : 0 < 1+(d:ℝ)) (show 1+(d:ℝ) ≤ 5*x by linarith)
  rw [Real.log_mul (by norm_num) xpos.ne'] at upper
  have five := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
  have nn : 0 ≤ Real.log (1+(d:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have sq := pow_le_pow_left₀ nn (show Real.log (1+(d:ℝ)) ≤ 4+Real.log x by linarith) 2
  have pr : profile d ≤ 33*(1+(Real.log x)^2) := by
    unfold profile
    nlinarith only [sq,sq_nonneg (Real.log x-4),sq_nonneg (Real.log x)]
  have mul := mul_le_mul_of_nonneg_left pr (show 0 ≤ min 1 c / 33 by positivity)
  have tail := mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg (Real.log x))
  change min 1 c / 33 * profile d ≤ 1+c*(Real.log x)^2
  linarith only [mul, tail, min_le_left 1 c]

/-- Use the exact distance cutoff and power in Imbrie's equation (4.33).
An additional scale-dependent range indicator in the paper may be discarded. -/
theorem hullPrice_of_eq433 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (B : Ω → Hulls L) {q c A₀ t : ℝ} (p : Prices t)
    (hq : 0 < q) (small : q < 1) (hc : 0 < c) (h₀ : 0 < A₀) (lower : A₀ ≤ pairExponent q c)
    (factor : 10*Real.exp (9/(2*A₀)) ≤ p.hullFactor) (rate : p.hullRate*t ≤ pairExponent q c/6)
    (pairs : ∀ x y : Fin L, x ≤ y → μ {ω | ∃ I ∈ B ω, x ∈ I ∧ y ∈ I} ≤ ENNReal.ofReal
      (q ^ (1+c*Real.log (max (((y.val-x.val:ℕ):ℝ)/4) 1)^2))) (i : Fin L) (m : ℕ) :
    μ {ω | ∃ I ∈ B ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m := by
  apply hullPrice_of_pair_connectivity μ B (F := 1) p h₀ lower zero_le_one (by simpa using factor) rate _ i m
  intro x y xy
  refine (pairs x y xy).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.rpow_def_of_pos hq, one_mul]
  apply Real.exp_le_exp.mpr
  have hn : Real.log q ≤ 0 := (Real.log_neg hq small).le
  have bound := mul_le_mul_of_nonpos_left (source_profile (y.val-x.val) hc.le) hn
  change _ ≤ -pairExponent q c * profile (y.val-x.val)
  dsimp only [pairExponent]
  linarith only [bound]

end ImbrieModel.Multiscale
