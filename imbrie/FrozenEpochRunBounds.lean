import imbrie.FrozenEpochStep
import imbrie.LogCubedEpochRates

/-! # Budgets used by the physical fixed-floor iteration -/
noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FrozenEpoch
open LogCubedEpochRates

def spent (A : ℝ) (j : ℕ) := ∑ l ∈ Finset.range j, mass A l

def discard (A ν : ℝ) := Real.exp (-ν*A/256)/2

def error (A ν : ℝ) (j : ℕ) := ((2:ℝ)^(j+1)-1)*discard A ν

theorem spent_succ (A : ℝ) (j : ℕ) : spent A (j+1) = spent A j+mass A j := Finset.sum_range_succ ..

theorem spent_nonneg (A : ℝ) (j : ℕ) : 0 ≤ spent A j :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem error_nonneg (A ν : ℝ) (j : ℕ) : 0 ≤ error A ν j :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by unfold discard; positivity)

theorem error_succ (A ν : ℝ) (j : ℕ) : error A ν (j+1) = 2*error A ν j+discard A ν := by
  simp only [error,pow_succ]
  ring

structure Room (A ν : ℝ) (d : ℕ) : Prop where
  cold : 288 ≤ A
  warm : 16 ≤ ν
  count : ν ≤ A
  collar : 2*ν*(d:ℝ) ≤ A/16
  centers : 4*(2*(d:ℝ)+1) ≤ Real.exp (A/16)

theorem Room.width_pos {A ν : ℝ} {d : ℕ} (c : Room A ν d) : 0 < width A := by
  have h := (width_bounds (by linarith only [c.cold] : 64 ≤ A)).1
  exact_mod_cast (by linarith only [h,c.cold] : 0 < (width A:ℝ))

theorem Room.mass_le {A ν : ℝ} {d : ℕ} (c : Room A ν d) (j : ℕ) : mass A j ≤ Real.exp (-A) := by
  apply Real.exp_le_exp.mpr
  change -(1+(j:ℝ)/8)*A ≤ -A
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (by linarith only [c.cold] : 0 ≤ A)
  nlinarith only [h]

theorem Room.mass_half {A ν : ℝ} {d : ℕ} (c : Room A ν d) (j : ℕ) : mass A j ≤ 1/2 := by
  apply (c.mass_le j).trans
  rw [Real.exp_neg]
  apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
  norm_num
  linarith only [Real.add_one_le_exp A,c.cold]

theorem Room.transport {A ν : ℝ} {d : ℕ} (c : Room A ν d) (j : ℕ) :
    2*generatorMass A j ≤ 1/(((2*rotations ν+1:ℕ):ℝ)+1) := by
  have j0 := Nat.cast_nonneg (α:=ℝ) j
  have A0 : 0 ≤ A := by linarith only [c.cold]
  have N : (rotations ν:ℝ) ≤ ν/64 := Nat.floor_le (by linarith only [c.warm])
  unfold generatorMass
  rw [neg_mul,Real.exp_neg]
  push_cast
  rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have prod := mul_nonneg j0 A0
  nlinarith only [N,c.count,c.cold,prod,Real.add_one_le_exp ((3/8+(j:ℝ)/8)*A)]

theorem Room.step_prices {A ν : ℝ} {d : ℕ} (c : Room A ν d) {j : ℕ} (later : j+1 ≤ rotations ν) :
    let μ := weight ν j
    let μ' := weight ν (j+1)
    let η := errorWeight ν j
    let η' := errorWeight ν (j+1)
    let a := generatorMass A j
    let b := 6*Real.exp (-A)
    let q := 4*Real.exp 1*a/(μ-μ')
    2 ≤ μ' ∧ 0 ≤ η' ∧ η' < η ∧ η' ≤ μ' ∧ η ≤ μ ∧ μ' < μ ∧
    4*Real.exp 1*a/(η-η') ≤ 1/2 ∧ q < 1 ∧ (b+2*b)*q/(1-q) ≤ mass A (j+1) ∧
    Real.exp (-((μ'-η')*(width A:ℝ)))*mass A (j+1) ≤ discard A ν ∧
    Real.exp (-(μ'*(width A:ℝ)))*mass A (j+1) ≤ discard A ν := by
  intro μ μ' η η' a b q
  have ν0 : 0 ≤ ν := by linarith only [c.warm]
  have lo := weights ν0 later
  have diff : μ-μ'=16 := by dsimp [μ,μ',weight]; push_cast; ring
  have de : η-η'=16 := by dsimp [η,η',errorWeight,weight]; push_cast; ring
  have a0 : 0 ≤ a := (Real.exp_pos _).le
  have qa : q ≤ a := by
    dsimp only [q]; rw [diff]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9] : 4*Real.exp 1 ≤ 16) a0]
  have tr := c.transport j
  have frac : 1/(((2*rotations ν+1:ℕ):ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp
    positivity
  have ah : a ≤ 1/2 := by linarith only [tr,frac]
  have hh := qa.trans ah
  have q0 : 0 ≤ q := by dsimp only [q]; rw [diff]; positivity
  have cut := discard_budget ν0 (by linarith only [c.cold] : 64 ≤ A)
  have gap : μ'-η' = ν/4 := by dsimp only [η',μ',errorWeight]; ring
  have tail : Real.exp (-((μ'-η')*(width A:ℝ)))*mass A (j+1) ≤ discard A ν := by
    rw [gap,← neg_mul]
    apply (mul_le_mul cut (c.mass_half _) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    unfold discard
    ring
  have η'0 : 0 ≤ η' := by linarith only [lo.2.1,c.warm]
  refine ⟨by linarith only [lo.1,c.warm],η'0,by linarith only [de],by linarith only [gap,ν0],
    by dsimp only [η,μ,errorWeight]; linarith only [ν0],by linarith only [diff],?_,
    hh.trans_lt (by norm_num),correction_budget c.cold j q0 qa hh (by dsimp [b]; positivity) le_rfl,
    tail,?_⟩
  · simpa only [de] using (show 4*Real.exp 1*a/16 ≤ 1/2 by simpa only [q,diff] using hh)
  · apply le_trans _ tail
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [mul_nonneg η'0 (Nat.cast_nonneg (α:=ℝ) (width A))])) (Real.exp_pos _).le

end ImbrieModel.Multiscale.FrozenEpoch
