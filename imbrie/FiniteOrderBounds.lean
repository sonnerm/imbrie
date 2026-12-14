import imbrie.QuadraticSweep
import imbrie.ext.bounded_mbl.HermitianScale

/-! # Fixed-order bounds for a perturbative rotation about the bare diagonal -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale NormedSpace Filter
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FiniteOrder

def order (k : ℕ) : ℝ := 1+(k:ℝ)/4
def mass (k : ℕ) (t : ℝ) := Real.exp (-(order k)*t)
def reserve (k : ℕ) (t : ℝ) := (2*(k:ℝ))*Real.exp (-t)
def weight (w : ℕ) (t : ℝ) := t/(16*((w:ℝ)+2))
def cutoff (w n : ℕ) := 32*(w+2)*(n+2)
def genMass (k : ℕ) (t : ℝ) := Real.exp (-(order k-1/4)*t)
def bulkMass (t : ℝ) := Real.exp (-(3/4)*t)

theorem mass_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : mass k t ≤ Real.exp (-t) := by
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ht
  dsimp [order]
  nlinarith only [h]

theorem weight_width (w : ℕ) (t : ℝ) :
    weight w t*((w:ℝ)+2)=t/16 := by
  unfold weight
  field_simp

theorem weight_cutoff (w n : ℕ) (t : ℝ) :
    weight w t / 2 * (cutoff w n:ℝ) = ((n:ℝ)+2)*t := by
  dsimp [weight,cutoff]
  push_cast
  field_simp
  ring

/-- The threshold may depend on the finite width and order. The powers
of the coupling gained per rotation are independent of both. -/
structure Budget (w k : ℕ) (t C : ℝ) : Prop where
  positive : 0 < t
  loss : 4*Real.exp 1 ≤ weight w t / 2
  generator : C*Real.exp (weight w t*((w:ℝ)+2)) * mass k t / Real.exp (-t/8) ≤ genMass k t
  input : Real.exp (weight w t*(w:ℝ))*(reserve k t + reserve k t + mass k t) ≤ bulkMass t
  accepted : 2*(Real.exp (weight w t*(w:ℝ))*mass k t) ≤ bulkMass t
  small : genMass k t ≤ 1/2
  correction : 6*(bulkMass t*genMass k t) ≤ mass (k+1) t

theorem eventually_budget (w k : ℕ) (C : ℝ) : ∀ᶠ t : ℝ in atTop, Budget w k t C := by
  have hw : 0 < (16:ℝ)*((w:ℝ)+2) := by positivity
  have ho : 1 ≤ order k := by unfold order; linarith [Nat.cast_nonneg (α:=ℝ) k]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (8*Real.exp 1*(16*((w:ℝ)+2))),
    QuadraticSweep.absorb C (a:=order k-3/16) (b:=order k-1/4) (by linarith),
    QuadraticSweep.absorb (4*(k:ℝ)+2) (a:=15/16) (b:=3/4) (by norm_num),
    QuadraticSweep.absorb 2 (a:=order k-1/4) (b:=0) (by linarith),
    QuadraticSweep.absorb 6 (a:=order k+1/2) (b:=order (k+1)) (by unfold order; push_cast; linarith)]
    with t ht wide g inputs small corr
  have t0 : 0 ≤ t := by linarith
  have wp : 0 ≤ weight w t := div_nonneg t0 hw.le
  have geom : Real.exp (weight w t*(w:ℝ)) ≤ Real.exp (t/16) := by
    rw [← weight_width w t]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) wp)
  have bill : Real.exp (t/16)*Real.exp (-t) = Real.exp (-(15/16)*t) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨by linarith,?_,?_,?_,?_,?_,?_⟩
  · change 4*Real.exp 1 ≤ t/(16*((w:ℝ)+2))/2
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (le_div_iff₀ hw).mpr (by linarith only [wide])
  · rw [weight_width, mass, genMass, mul_assoc, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub]
    convert g using 3
    ring
  · apply (mul_le_mul geom (add_le_add_right (mass_le t0 k) _) (by
      dsimp [mass,reserve]; positivity) (Real.exp_pos _).le).trans
    calc
      _ = (4*(k:ℝ)+1)*Real.exp (-(15/16)*t) := by rw [←bill]; unfold reserve; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith : 4*(k:ℝ)+1 ≤ 4*k+2) (Real.exp_pos _).le).trans inputs
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul geom (mass_le t0 k) (Real.exp_pos _).le (Real.exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [bill]
    exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)≤4*k+2) (Real.exp_pos _).le).trans inputs
  · dsimp only [genMass]
    simp only [neg_zero,zero_mul,Real.exp_zero] at small
    linarith only [small]
  · dsimp only [bulkMass,genMass,mass]
    rw [← Real.exp_add,show -(3/4:ℝ)*t+ -(order k-1/4)*t = -(order k+1/2)*t by ring]
    exact corr

theorem tail_increment (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (w k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {L : ℕ} {ι : Type} [Fintype ι] (A : Interaction L ι) (U V : Frame L),
      (V : Op L) = exp A.total → star A.total = -A.total → A.Intervals →
      A.Bounded (weight w t) (genMass k t) →
      (∀ i s r, tail U i s r ≤ c/2*Real.exp (-(8*b)*r)) →
      ∀ i s r, tail (V*U) i s r ≤ c*Real.exp (-b*r) := by
  let ν := 8*b
  let μ := ν+1
  let F := FiniteSweepTail.farConstant ν ν μ (c/2)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have mpos : 0 < μ := by dsimp [μ]; linarith
  have ho : 0 < order k-1/4 := by unfold order; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have go (z : ℝ) (hz : 0 < z) : ∀ᶠ t : ℝ in atTop, genMass k t ≤ z := by
    filter_upwards [QuadraticSweep.absorb (1/z) (a:=order k-1/4) (b:=0) ho] with t h
    simp only [zero_mul,neg_zero,Real.exp_zero] at h
    rw [one_div,← div_eq_inv_mul,div_le_one hz] at h
    exact h
  filter_upwards [eventually_ge_atTop (μ*(16*((w:ℝ)+2))), go 1 zero_lt_one,
    go (1/(8*Real.exp 1)) (by positivity),go ((c/2)^2/(4*(max 1 F))) (by
      have hmax : 0 < max 1 F := zero_lt_one.trans_le (le_max_left ..)
      positivity)] with t wide one sm pref
  intro L ι inst A U V frame sk ints bank incoming i s r
  have hμ : μ ≤ weight w t := (le_div_iff₀ (by positivity)).mpr wide
  have pos : 0 ≤ genMass k t := (Real.exp_pos _).le
  have q : 4*Real.exp 1*genMass k t/(μ-ν) ≤ 1/2 := by
    rw [show μ-ν=1 by dsimp [μ]; ring,div_one]
    have h := (le_div_iff₀ (by positivity)).mp sm
    linarith only [h]
  have inc := FiniteSweepTail.increment_bound A U V frame sk ints pos one hν hν (by dsimp [μ]; linarith)
    (by linarith : 0 ≤ c/2) (bank.weaken hμ) q i s r (fun j _ _ _ z => incoming j z _)
  have pre : Real.sqrt (4*genMass k t*F) ≤ c/2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith,?_⟩
    have h := (le_div_iff₀ (by have := le_max_left 1 F; positivity)).mp pref
    have := mul_le_mul_of_nonneg_left (le_max_right 1 F) (by positivity : 0 ≤ 4*genMass k t)
    linarith only [h,this]
  have tri : tail (V*U) i s r ≤ tail U i s r + BoundedMBL.ScaleClass.increment U (V*U) i s r := by
    simp only [tail,MFI.opNorm_eq,BoundedMBL.ScaleClass.increment,Anderson.localize_sub]
    convert norm_add_le (lbit U i s-localize (ball i r) (lbit U i s))
      ((lbit (V*U) i s-lbit U i s)-(localize (ball i r) (lbit (V*U) i s)-localize (ball i r) (lbit U i s))) using 2
    abel
  have eq : min ν ν/8=b := by rw [min_self]; dsimp [ν]; ring
  rw [eq] at inc
  have slow : Real.exp (-(8*b)*r) ≤ Real.exp (-b*r) := Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) r)])
  have total := add_le_add ((incoming i s r).trans (mul_le_mul_of_nonneg_left slow (by linarith : 0≤c/2)))
    (inc.trans (mul_le_mul_of_nonneg_right pre (Real.exp_pos _).le))
  exact tri.trans (total.trans_eq (by ring))

end ImbrieModel.Multiscale.FiniteOrder

