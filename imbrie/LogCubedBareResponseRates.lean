import imbrie.LogSquaredBounds
import imbrie.InstalledResponse

/-! # Summable field response of the linear bare epoch -/

noncomputable section
open Filter BoundedMBL
namespace ImbrieModel.Multiscale.LogCubedBareResponse
open FiniteOrder LogSquaredSweep

def sourceRate (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((1/2:ℝ)+(k:ℝ)/8)*t)

def generatorRate (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (2*μ k t)*((4/Real.exp (-t/8))*sourceRate k t+
    (8/(Real.exp (-t/8))^2)*(slack t*mass k t))

theorem sourceRate_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    sourceRate k t ≤ sourceRate 0 t := by
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht]

theorem response_price : ∀ᶠ t : ℝ in atTop, ∀ n k : ℕ, (n:ℝ) ≤ t/2048 → k < n →
    let a := gen k t
    let b := bulkMass t
    let q := 4*Real.exp 1*a/(μ k t-μ (k+1) t)
    let r := sourceRate k t
    let z := sourceRate 0 t
    correctionSlope q b b (generatorRate k t/a) ((k:ℝ)*z+2*k*z+r) (2*r) ≤ sourceRate (k+1) t := by
  filter_upwards [prices, QuadraticSweep.absorb 160 (a:=1/2) (b:=1/8) (by norm_num)]
    with t fees absorb
  intro n k cap step a b q r z
  have budget := fees n k cap step
  have t0 := budget.pos
  have k0 := Nat.cast_nonneg (α := ℝ) k
  have below : (k:ℝ)+1 ≤ n := by exact_mod_cast step
  have b0 : 0 < b := Real.exp_pos _
  have a0 : 0 < a := Real.exp_pos _
  have r0 : 0 < r := Real.exp_pos _
  have z0 : 0 < z := Real.exp_pos _
  have g0 : 0 ≤ generatorRate k t := by unfold generatorRate slack mass sourceRate; positivity
  have rle : r ≤ z := sourceRate_le t0 k
  have q0 : 0 ≤ q := by
    dsimp only [q]
    have loss : μ k t-μ (k+1) t = 16 := by unfold μ; push_cast; ring
    rw [loss]
    positivity
  have qa : q ≤ a := by
    dsimp only [q]
    have loss : μ k t-μ (k+1) t = 16 := by unfold μ; push_cast; ring
    rw [loss, div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    have fee : 4*Real.exp 1 ≤ 16 := by linarith only [Real.exp_one_lt_d9]
    exact (mul_le_mul_of_nonneg_right fee a0.le).trans_eq (mul_comm ..)
  have ah : a ≤ 1/2 := by
    have one : 1/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have move : 2*a ≤ 1/((n:ℝ)+1) := budget.motion
    linarith only [move,one]
  have qh : q ≤ 1/2 := qa.trans ah
  have den : 0 < 1-q := by linarith
  have hi : q/(1-q)^2 ≤ 4*q := by
    apply (div_le_iff₀ (by positivity : 0 < (1-q)^2)).mpr
    have sq : (1/2:ℝ)^2 ≤ (1-q)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left sq q0]
  have lo : q/(1-q) ≤ 2*q := by
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_left qh q0]
  have genPrice : generatorRate k t ≤ 12*Real.exp ((3/16:ℝ)*t)*r := by
    have weight : Real.exp (2*μ k t) ≤ Real.exp (t/16) := by
      apply Real.exp_le_exp.mpr
      unfold μ
      linarith only [k0]
    have first : Real.exp (t/16)*(4/Real.exp (-t/8)) =
        4*Real.exp ((3/16:ℝ)*t) := by
      rw [show Real.exp (t/16)*(4/Real.exp (-t/8)) =
        4*(Real.exp (t/16)/Real.exp (-t/8)) by ring, ← Real.exp_sub]
      congr 2
      ring
    have second : Real.exp (t/16)*(8/(Real.exp (-t/8))^2)*slack t*mass k t ≤
        8*Real.exp ((3/16:ℝ)*t)*r := by
      have eq : Real.exp (t/16)*(8/(Real.exp (-t/8))^2)*slack t*mass k t =
          8*Real.exp (-(5/8+(k:ℝ)/4)*t) := by
        unfold slack mass order
        rw [show Real.exp (t/16)*(8/(Real.exp (-t/8))^2)*Real.exp (t/16)*
          Real.exp (-(1+(k:ℝ)/4)*t) =
          8*((Real.exp (t/16)*Real.exp (t/16)*Real.exp (-(1+(k:ℝ)/4)*t))/
            (Real.exp (-t/8))^2) by ring]
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_sub]
        congr 2
        ring
      rw [eq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      dsimp only [r, sourceRate]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg k0 t0,t0]
    have nn : 0 ≤ (4/Real.exp (-t/8))*r + (8/(Real.exp (-t/8))^2)*(slack t*mass k t) := by
      unfold slack mass
      positivity
    change Real.exp (2*μ k t)*((4/Real.exp (-t/8))*r +
      (8/(Real.exp (-t/8))^2)*(slack t*mass k t)) ≤ _
    refine (mul_le_mul_of_nonneg_right weight nn).trans ?_
    rw [mul_add, ← mul_assoc, first]
    have second' : Real.exp (t/16)*(8/Real.exp (-t/8)^2*(slack t*mass k t)) ≤
        8*Real.exp (3/16*t)*r := by simpa only [mul_assoc] using second
    linarith only [second']
  have a_z : a*z ≤ Real.exp (-(2/3:ℝ)*t)*r := by
    unfold a z r gen order sourceRate
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith only [mul_nonneg k0 t0]
  have count : (k:ℝ)+1 ≤ Real.exp (t/64) := by
    linarith only [below,cap,t0,Real.add_one_le_exp (t/64)]
  have drift :
      (generatorRate k t/a*(b+2*b))*(q/(1-q)^2) ≤ 12*b*generatorRate k t := by
    have pay := mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left qa (by norm_num)))
      (show 0 ≤ generatorRate k t/a*(b+2*b) by positivity)
    apply pay.trans_eq
    field_simp [a0.ne']
    ring
  have carry : (((k:ℝ)*z+2*k*z+r)+2*(2*r))*q/(1-q) ≤
      10*((k:ℝ)+1)*(a*z) := by
    rw [mul_div_assoc]
    have rpay : (k:ℝ)*z+2*k*z+r+2*(2*r) ≤ 5*((k:ℝ)+1)*z := by
      nlinarith only [rle,mul_nonneg k0 z0.le]
    refine (mul_le_mul rpay (lo.trans (mul_le_mul_of_nonneg_left qa (by norm_num)))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  have first : 12*b*generatorRate k t ≤ 144*Real.exp (-t/2)*r := by
    refine (mul_le_mul_of_nonneg_left genPrice (show 0 ≤ 12*b by positivity)).trans ?_
    have eq : 12*b*(12*Real.exp ((3/16:ℝ)*t)*r) =
        144*Real.exp (-(9/16:ℝ)*t)*r := by
      dsimp [b,bulkMass]
      rw [show (12:ℝ)*Real.exp (-(3/4)*t)*(12*Real.exp (3/16*t)*r) =
        144*(Real.exp (-(3/4)*t)*Real.exp (3/16*t))*r by ring, ← Real.exp_add]
      congr 2
      ring
    rw [eq]
    gcongr
    linarith
  have second : 10*((k:ℝ)+1)*(a*z) ≤ 10*Real.exp (-t/2)*r := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left count (by norm_num))
      a_z (by positivity) (by positivity)).trans ?_
    rw [show 10*Real.exp (t/64)*(Real.exp (-(2/3:ℝ)*t)*r) =
      10*(Real.exp (t/64)*Real.exp (-(2/3:ℝ)*t))*r by ring, ← Real.exp_add]
    gcongr
    linarith
  unfold correctionSlope
  calc
    _ ≤ 144*Real.exp (-t/2)*r+10*Real.exp (-t/2)*r :=
      add_le_add (drift.trans first) (carry.trans second)
    _ ≤ 160*Real.exp (-(1/2:ℝ)*t)*r := by
      have decay := Real.exp_pos (-t/2)
      rw [show -(1/2:ℝ)*t = -t/2 by ring]
      nlinarith only [mul_nonneg decay.le r0.le]
    _ ≤ Real.exp (-(1/8:ℝ)*t)*r :=
      mul_le_mul_of_nonneg_right absorb r0.le
    _ = _ := by unfold r sourceRate; rw [← Real.exp_add]; congr 1; push_cast; ring

end ImbrieModel.Multiscale.LogCubedBareResponse
