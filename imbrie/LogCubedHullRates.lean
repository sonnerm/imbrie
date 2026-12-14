import imbrie.FirstPaddedHull

/-! # Uniform hull tails for dilute local events at large radii -/

noncomputable section
open Filter MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal Classical

namespace ImbrieModel.Multiscale.LogCubedHullRates
open FiniteScaleHull

/-- The logarithmic cost of allowing a witness to read a window of radius `r`. -/
def footprintCost (r : ℕ) : ℝ := 72 * (1 + Real.log (4*(r:ℝ)+1)^2)

private theorem profile_le {B u : ℝ} (hB : 1 ≤ B) (hu : 0 ≤ u) (d : ℕ)
    (hd : 1+(d:ℝ) ≤ B*(1+u)) :
    1+Real.log (1+(d:ℝ))^2 ≤ 9*(1+Real.log B^2)*(1+u) := by
  have n : 0 ≤ Real.log (1+(d:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg d))
  have Bp : 0 < B := zero_lt_one.trans_le hB
  have up : 0 < 1+u := by positivity
  have logle := Real.log_le_log (show 0 < 1+(d:ℝ) by positivity) hd
  rw [Real.log_mul Bp.ne' up.ne'] at logle
  have a := pow_le_pow_left₀ n logle 2
  have un : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith only [hu])
  have root := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr up)
  rw [Real.log_sqrt up.le] at root
  have l := pow_le_pow_left₀ un (show Real.log (1+u) ≤ 2*Real.sqrt (1+u) by linarith only [root]) 2
  have b : Real.log (1+u)^2 ≤ 4*(1+u) := by
    nlinarith only [l, Real.sq_sqrt up.le]
  nlinarith only [a,b,sq_nonneg (Real.log B - Real.log (1+u)),
    sq_nonneg (Real.log B), mul_nonneg (sq_nonneg (Real.log B)) hu, hu]

/-- Price any family with one local certificate per site. The radius only
costs a squared logarithm of the window size in the required event exponent.
The argument combines the one-site price with the spatial packing bound. -/
theorem law_local (P : DisorderLaw) (o : ℤ) {L : ℕ} (M : Disorder → Region L)
    (r : ℕ) (test : ℕ → Set (Fin 3 × Fin (2*r+1) → ℝ))
    (meas : ∀ j, MeasurableSet (test j)) {z : ℝ} (cold : footprintCost r ≤ z)
    (price : ∀ j, law P (chunk o j r ⁻¹' test j) ≤ ENNReal.ofReal (Real.exp (-z)))
    (cover : ∀ ω j, j ∈ M ω → chunk o j.val r ω ∈ test j.val)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (M ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  let B : ℝ := (4*r+1:ℕ)
  let q := Real.exp (-z/(2*B))
  let p := Real.exp (-z)
  have B1 : 1 ≤ B := by dsimp [B]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) r]
  have Bp : 0 < B := zero_lt_one.trans_le B1
  have zLarge : 72*(1+Real.log B^2) ≤ z := by
    simpa only [footprintCost,B,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using cold
  have z1 : 1 ≤ z := by nlinarith only [zLarge, sq_nonneg (Real.log B)]
  have zp : 0 < z := zero_lt_one.trans_le z1
  have qp : 0 < q := Real.exp_pos _
  have qp1 : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zp.le) (by positivity))
  have raise : q^(4*r+1) = Real.exp (-z/2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    change B*(-z/(2*B)) = -z/2
    field_simp
  have pr : p/q^(4*r+1) = Real.exp (-z/2) := by
    rw [raise, show p = Real.exp (-z) from rfl, ← Real.exp_sub]
    congr 1
    ring
  have room : ENNReal.ofReal q*(1+ENNReal.ofReal p/(ENNReal.ofReal q)^(4*r+1)) ≤
      ENNReal.ofReal (Real.exp (-z/(4*B))) := by
    rw [← ENNReal.ofReal_pow qp.le, ← ENNReal.ofReal_div_of_pos (pow_pos qp _), pr,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul qp.le]
    apply ENNReal.ofReal_le_ofReal
    have log4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    have logB : Real.log B ≤ 1+Real.log B^2 := by
      nlinarith only [sq_nonneg (Real.log B-1/2)]
    have aux : Real.log (4*B) ≤ z/2 := by
      rw [Real.log_mul (by norm_num) Bp.ne']
      nlinarith only [log4,logB,zLarge,sq_nonneg (Real.log B)]
    have small : Real.exp (-z/2) ≤ z/(4*B) := by
      apply (le_div_iff₀ (by positivity : 0 < 4*B)).mpr
      rw [← Real.exp_log (show 0 < 4*B by positivity), ← Real.exp_add]
      exact (Real.exp_le_one_iff.mpr (by linarith only [aux])).trans z1
    calc
      _ ≤ q * Real.exp (Real.exp (-z/2)) := by
        rw [add_comm 1]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.exp (-z/2))) qp.le
      _ ≤ _ := by
        rw [show q = Real.exp (-z/(2*B)) from rfl, ← Real.exp_add, Real.exp_le_exp]
        calc
          -z/(2*B) + Real.exp (-z/2) ≤ -z/(2*B) + z/(4*B) := add_le_add le_rfl small
          _ = -z/(4*B) := by ring
  have reduce := nearHull_law_of_pairs (law P) (fun ω => contiguousComponents (M ω))
    (A := 1) (F := 1) (by norm_num) zero_le_one
  refine (reduce ?_ i m).trans_eq (by simp)
  intro x y xy
  let d := y.val-x.val
  have dn : (y.val+1-x.val) = d+1 := by dsimp [d]; omega
  let u := (1+(d:ℝ))/B
  have upos : 0 ≤ u := by dsimp [u]; positivity
  let E := {ω | ∃ I ∈ contiguousComponents (M ω), x ∈ I ∧ y ∈ I}
  have first : law P E ≤ ENNReal.ofReal p := by
    apply (measure_mono ?_).trans (price x.val)
    rintro ω ⟨I,hI,hx,_⟩
    exact cover ω x ((mem_contiguousComponents.mp hI).1.2.1 hx)
  have spread : law P E ≤ ENNReal.ofReal (Real.exp (-z/4*u)) := by
    have est := component_pair P o M (fun _ : Unit => r) (fun j _ => test j)
      (fun j _ => meas j) (fun _ => ENNReal.ofReal p) (fun j _ => price j)
      (fun ω j hj => ⟨(),cover ω j hj⟩) (ENNReal.ofReal q)
      (ENNReal.ofReal_ne_zero_iff.mpr qp) ((ENNReal.ofReal_le_ofReal qp1).trans_eq ENNReal.ofReal_one) x y
    simp only [Finset.univ_unique,Finset.sum_singleton] at est
    refine est.trans ((pow_le_pow_left' room _).trans_eq ?_)
    rw [dn,← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
    congr 2
    push_cast
    dsimp [u]
    ring
  have prof := profile_le B1 upos d (by dsimp [u]; field_simp; nlinarith only [B1])
  have charged := mul_le_mul_of_nonneg_right zLarge (show 0 ≤ (1+u)/8 by positivity)
  have pairExp : 1+Real.log (1+(d:ℝ))^2 ≤ z/8*(1+u) := by nlinarith only [prof,charged]
  have combined : law P E ≤ ENNReal.ofReal (Real.exp (-(z/8*(1+u)))) := by
    by_cases h : u ≤ 1
    · refine first.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      nlinarith only [mul_le_mul_of_nonneg_left h zp.le,zp]
    · refine spread.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) zp.le]
  simpa only [one_mul, neg_one_mul] using
    combined.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg pairExp)))

/-- Apply the same bound to components of a padded mask. The probability
budget includes the number of original anchors within the padding. -/
theorem law_padded (P : DisorderLaw) (o : ℤ) {L r d : ℕ} (M : Disorder → Region L)
    (test : Set (Fin 3 × Fin (2*r+1) → ℝ)) (meas : MeasurableSet test)
    {z : ℝ} (cold : footprintCost (r+d) ≤ z) (p : ℝ≥0∞)
    (price : ∀ (o : ℤ) j, law P (chunk o j r ⁻¹' test) ≤ p)
    (budget : (2*d+1:ℕ)*p ≤ ENNReal.ofReal (Real.exp (-z)))
    (cover : ∀ ω j, j ∈ M ω → chunk o j.val r ω ∈ test)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (pad d (M ω)), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) :=
  law_local P o _ (r+d) (fun _ => FirstPaddedHull.shifted r d test)
    (fun _ => FirstPaddedHull.shifted_measurable meas) cold
    (fun j => (FirstPaddedHull.shifted_price P r d test p price o j).trans budget)
    (fun ω j h => FirstPaddedHull.pad_cover o M d test cover ω j h) i m


/-- A polynomial bound on the disorder radius allows the footprint price to
be paid from a fixed exponential in the coupling logarithm. -/
theorem footprint_le_of_polynomial {C ρ t : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (n : ℕ)
    (cold : max 1 (max (144*(1+2*Real.log (4*C+1)^2)/ρ)
      ((4608*(n:ℝ)^2/ρ)^2)) ≤ t)
    {r : ℕ} (size : (r:ℝ) ≤ C*t^n) : footprintCost r ≤ ρ*t := by
  have ht : 1 ≤ t := (le_max_left ..).trans cold
  have tp : 0 < t := zero_lt_one.trans_le ht
  have hn : (1:ℝ) ≤ t^n := one_le_pow₀ ht
  have lower : 1 ≤ 4*C+1 := by linarith only [hC]
  have cp : 0 < 4*C+1 := zero_lt_one.trans_le lower
  have h := mul_le_mul_of_nonneg_left size (by norm_num : (0:ℝ) ≤ 4)
  have w : 4*(r:ℝ)+1 ≤ (4*C+1)*t^n := by nlinarith only [h,hn]
  have l := Real.log_le_log (show 0 < 4*(r:ℝ)+1 by positivity) w
  rw [Real.log_mul cp.ne' (pow_ne_zero _ tp.ne'), Real.log_pow] at l
  have ln : 0 ≤ Real.log (4*(r:ℝ)+1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have logs := pow_le_pow_left₀ ln l 2
  let x := Real.sqrt t
  let y := Real.sqrt x
  have xp : 0 < x := Real.sqrt_pos.mpr tp
  have yp : 0 < y := Real.sqrt_pos.mpr xp
  have ys : y^2 = x := Real.sq_sqrt xp.le
  have xs : x^2 = t := Real.sq_sqrt tp.le
  have ly := Real.log_le_sub_one_of_pos yp
  have ly_eq : Real.log y = Real.log t/4 := by
    dsimp [y,x]
    rw [Real.log_sqrt (Real.sqrt_nonneg t), Real.log_sqrt tp.le]
    ring
  rw [ly_eq] at ly
  have lt : 0 ≤ Real.log t := Real.log_nonneg ht
  have ss := pow_le_pow_left₀ lt (show Real.log t ≤ 4*y by linarith only [ly]) 2
  have log_sq : (Real.log t)^2 ≤ 16*x := by nlinarith only [ss,ys]
  have s := mul_le_mul_of_nonneg_left log_sq (sq_nonneg (n:ℝ))
  have lc := sq_nonneg (Real.log (4*C+1)-(n:ℝ)*Real.log t)
  have total : footprintCost r ≤ 72*(1+2*Real.log (4*C+1)^2+32*(n:ℝ)^2*x) := by
    unfold footprintCost
    nlinarith only [logs,lc,s]
  have c₁ := (le_max_left (144*(1+2*Real.log (4*C+1)^2)/ρ) _).trans
    ((le_max_right _ _).trans cold)
  have c₂ := (le_max_right (144*(1+2*Real.log (4*C+1)^2)/ρ) _).trans
    ((le_max_right _ _).trans cold)
  have left := (div_le_iff₀ hρ).mp c₁
  have right : 4608*(n:ℝ)^2/ρ ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4608*(n:ℝ)^2/ρ)
      xp.le (by decide : 2 ≠ 0)).mp
    rwa [xs]
  have right' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp right) xp.le
  exact total.trans (by nlinarith only [left,right',show x^2*ρ = t*ρ by rw [xs]])


/-- The physical initial resonance mask may be enlarged by a radius whose
square-logarithmic footprint cost fits below `t/80`. -/
theorem law_oldMask (P : DisorderLaw) (o : ℤ) {t : ℝ} {L : ℕ} (R : ℕ)
    (cold : footprintCost (R+1) ≤ t/80)
    (density : 40*Real.log (max 1 (4*(P.densityBound:ℝ))) ≤ t)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (oldMask (Real.exp (-t/20)) o L R ω),
      NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  apply law_local P o _ (R+1) (fun _ => oldTest (Real.exp (-t/20)) R)
    (fun _ => measurable_oldTest ..) cold _ (fun ω j hj => oldMask_covered _ R o ω j hj) i m
  intro j
  refine (oldTest_price P _ _ o j).trans ?_
  let C := max 1 (4*(P.densityBound:ℝ))
  have Cp : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have Pd : 4*(P.densityBound:ℝ) ≤ C := le_max_right ..
  let B := 4*((R+1:ℕ):ℝ)+1
  have Rn : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
  have Rbound : ((2*R+1:ℕ):ℝ) ≤ B := by dsimp [B]; push_cast; linarith only [Rn]
  have Bp : 0 < B := by dsimp [B]; positivity
  have logB : Real.log B ≤ t/80 := by
    change 72*(1+Real.log B^2) ≤ t/80 at cold
    nlinarith only [cold,sq_nonneg (Real.log B),sq_nonneg (Real.log B-1/2)]
  have t0 : 0 ≤ t := by
    have nonn : 0 ≤ footprintCost (R+1) := by unfold footprintCost; positivity
    linarith only [nonn,cold]
  calc
    _ = ENNReal.ofReal (((2*R+1:ℕ):ℝ)*(4*(P.densityBound:ℝ))*Real.exp (-t/20)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_coe_nnreal]
      norm_num [mul_assoc]
    _ ≤ ENNReal.ofReal (B*C*Real.exp (-t/20)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_log Bp, ← Real.exp_log Cp, ← Real.exp_add, ← Real.exp_add,
        Real.exp_le_exp]
      change 40*Real.log C ≤ t at density
      linarith only [logB,density,t0]

end ImbrieModel.Multiscale.LogCubedHullRates
