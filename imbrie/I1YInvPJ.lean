import imbrie.I1YInvR
import imbrie.SJParams

/-! # I1YInvPJ · (C-pre) at the Lean parameter set `SJ.PJ` (stage Y-3)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3.

* `Dt_exp`: `D̃_k = exp(Σ_{j=1}^k log(24 e j)/j)`.
* **`Dpre_PJ`**: at `SJ.PJ` (`a_0 = 4`, three stages, `C_invt = Count.Cinvt K0 ≥ 15`, `a′_0 = 3`)
  (C-pre) holds: `log D̃ = log(24e) + log(48e)/2 + log(72e)/3 ≈ 8.37 ≤ 15 log(3e)/3 ≈ 10.49`.
  Hence **`invRY_PJ`**: the inventory of the paper's roster holds at `PJ` at every sample. -/

set_option autoImplicit false

noncomputable section

namespace I1YInvPJ

open ImbrieModel PX PX.SB PX.RP.NVP I1YInvR

theorem Lam_exp {j : ℕ} (hj : 1 ≤ j) : I1YCnt.Lam j = Real.exp (Real.log (24 * Real.exp 1 * j) / j) := by
  unfold I1YCnt.Lam
  have : (0 : ℝ) < 24 * Real.exp 1 * j := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  rw [Real.rpow_def_of_pos this]
  congr 1; ring

/-- `D̃_k = exp(Σ_{j=1}^k log(24 e j)/j)`. -/
theorem Dt_exp (k : ℕ) :
    I1YCnt.Dt I1YCnt.Lam k = Real.exp (∑ j ∈ Finset.Icc 1 k, Real.log (24 * Real.exp 1 * j) / j) := by
  induction k with
  | zero => simp [I1YCnt.Dt]
  | succ k ih =>
    show I1YCnt.Dt I1YCnt.Lam k * I1YCnt.Lam (k + 1) = _
    rw [ih, Lam_exp (by omega), ← Real.exp_add, Finset.sum_Icc_succ_top (by omega)]

theorem log_24e (j : ℕ) (hj : 1 ≤ j) :
    Real.log (24 * Real.exp 1 * j) = Real.log 24 + 1 + Real.log j := by
  have : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Real.log_mul (by positivity) this.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
    Real.log_exp]

/-- **(C-pre) holds at `SJ.PJ`.** -/
theorem Dpre_PJ : Dpre SJ.PJ ≤ SJ.PJ.Dprev 1 := by
  have hK : K SJ.PJ = 3 := by show aP 1 - 1 = 3; rw [aP_one]
  have ha0 : SJ.PJ.ashell 0 = 3 := by
    rw [Params.ashell_of_top _ rfl]; rfl
  have hD : SJ.PJ.Dprev 1 = Real.exp (SJ.PJ.Cinvt * Real.log (Real.exp 1 * 3) / 3) := by
    show SJ.PJ.Dprev 0 * Real.exp (SJ.PJ.Cinvt * Real.log (Real.exp 1 * (SJ.PJ.ashell 0 : ℕ)) /
      (SJ.PJ.ashell 0 : ℕ)) = _
    rw [ha0]
    simp [Params.Dprev]
  unfold Dpre
  rw [hK, hD, Dt_exp]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  rw [log_24e 1 (by norm_num), log_24e 2 (by norm_num), log_24e 3 (by norm_num),
    Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
  have hC : 15 ≤ SJ.PJ.Cinvt := RunInst.Cinvt_ge
  have h24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  push_cast
  simp only [Real.log_one]
  rw [h24]
  nlinarith

/-- A unit-box sample, to read `Valid` off `SJ.legal_params`. -/
def ωz : Disorder := (fun _ => 0, (fun _ => 0, fun _ => 0))

theorem ωz_unit : AJGood.UnitBox ωz := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [ωz, transverse, field, bond]

theorem PJ_Cres : 1 ≤ SJ.PJ.Cres := by
  have := (SJ.legal_params ωz ωz_unit).2.1.Cres
  linarith

/-- **The inventory of the paper's roster holds at `SJ.PJ`**, at every sample, offset, volume. -/
theorem invRY_PJ (ω : Disorder) (o : ℤ) (L : ℕ) :
    I1YInvB.InvRY SJ.PJ (I1YDefs.sOutY SJ.PJ SJ.nJ ω o L) (I1YDefs.sOrigsY SJ.PJ SJ.nJ ω o L) :=
  invRY_sample SJ.nJ ω o L Dpre_PJ PJ_Cres

end I1YInvPJ
