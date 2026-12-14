import imbrie.LRDefs

set_option autoImplicit false

noncomputable section

namespace PX.LR

open ImbrieModel PX PX.FH
open Birth.Stage (Numerics)

theorem boxConst_aux {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}
    {s : I1XScript.Sch} (hp : LRParHyp P par n C θ0 β' K s) : BoxConst P par s := by
  intro j
  have hA : P.a (1 + j) = par.a (j + 1) := by rw [hp.run.sched.a, Nat.add_comm]
  have hs : s.a j = par.a (j + 1) := hp.sa j
  have hpos : 1 ≤ par.a (j + 1) := par.a_pos (j + 1)
  have hgl : (FPar.ofReg par).gl ((FPar.ofReg par).a j) = ⌊par.G * (par.a (j + 1) : ℝ)⌋₊ := rfl
  rw [hA, hgl, hs]
  set A := par.a (j + 1) with hAdef
  have h1 : ⌈P.Cph * (A : ℝ)⌉₊ ≤ ⌈P.Cph⌉₊ * A := by
    rw [Nat.ceil_le]; push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h2 : ⌊par.G * (A : ℝ)⌋₊ ≤ ⌈par.G⌉₊ * A := by
    apply Nat.floor_le_of_le; push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h3 := hp.boxc
  have h4 : (⌈P.Cph⌉₊ + 2 * ⌈par.G⌉₊ + 2) * A ≤ s.c * A := Nat.mul_le_mul_right _ h3
  have h5 : max 1 ⌊par.G * (A : ℝ)⌋₊ ≤ ⌈par.G⌉₊ * A + 1 := by
    rw [max_le_iff]; constructor <;> omega
  have h6 : 2 ≤ 2 * A := by omega
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at h4
  omega

end PX.LR
