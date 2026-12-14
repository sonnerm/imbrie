import imbrie.QPDRARow
import imbrie.I1BModel

/-! # QPDRAFin · DR2 constants from the `eDR` cut and non-vacuity witness

Round QA, package DR2; log `QP_DR2_log.md`.

* `drConsts_of_cut` — `DRConsts` from the run's constants (`0 < b̃ ≤ 1/6`, `b̃ ≤ ε^{β_B/2}`,
  `δ = β_B τ/2 − κ_B > 0`) and the `ε` cut `ε ≤ eDR δ C_Q` (DR (10.3) at `a₀ = 1`, `η₀ = 1/5`).
* `Cw`, `drConsts_witness` — the constant conditions are satisfiable together (non-vacuity).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPDRA

/-- **`DRConsts` from the run's constants and the `ε` cut** `ε ≤ eDR δ C_Q`. -/
theorem drConsts_of_cut {C : I1BRun.Consts} {ε βB dstar CQ κB : ℝ} (hbt0 : 0 < C.bt)
    (hbt6 : C.bt ≤ 1 / 6) (hbtε : C.bt ≤ ε ^ (βB / 2)) (hε : 0 < ε) (hd : 0 ≤ dstar)
    (hCQ : 0 ≤ CQ) (hδ : 0 < βB * min 1 (dstar / C.Cbox) / 2 - κB)
    (hcut : ε ≤ eDR (βB * min 1 (dstar / C.Cbox) / 2 - κB) CQ) :
    DRConsts C ε βB dstar CQ κB := by
  obtain ⟨h1, h2⟩ := cut_DR hδ hCQ hε hcut
  exact ⟨hbt0, hbt6, hbtε, hε, hd, hCQ, h1, h2⟩

/-- The one-site model's run constants (`I1BModel.C0`) with no pointed inventory and `b̃ = 1/1000`
(every clause of `I1BRun.Consts` holds). -/
def Cw : I1BRun.Consts :=
  { I1BModel.C0 with
    inv := fun _ => 0
    bt := 1 / 1000
    hinv := fun _ => le_rfl
    hbt := ⟨by norm_num, by norm_num⟩
    hbud := fun k q _ _ => by simp only [mul_zero, zero_mul]; positivity }

/-- **Non-vacuity of the constants**: at `Cw`, `β_B = 5/2`, `d_* = 1` (`τ = 1`), `C_Q = 1`,
`κ_B = 1/4` (`δ = 1`) and `ε = 1/16 ≤ eDR 1 1` all conditions of `DRConsts` hold. -/
theorem drConsts_witness : DRConsts Cw (1 / 16) (5 / 2) 1 1 (1 / 4) := by
  have hCb : Cw.Cbox = 1 := rfl
  have hbt : Cw.bt = 1 / 1000 := rfl
  have hδ : (5 / 2 : ℝ) * min 1 (1 / Cw.Cbox) / 2 - 1 / 4 = 1 := by rw [hCb]; norm_num
  refine drConsts_of_cut (by rw [hbt]; norm_num) (by rw [hbt]; norm_num) ?_ (by norm_num)
    zero_le_one zero_le_one (by rw [hδ]; norm_num) ?_
  · rw [hbt]
    have h1 : ((1 : ℝ) / 16) ^ (2 : ℝ) ≤ (1 / 16) ^ ((5 : ℝ) / 2 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((1 : ℝ) / 16) ^ (2 : ℝ) = 1 / 256 := by
      rw [Real.rpow_two]; norm_num
    rw [h2] at h1
    linarith
  · rw [hδ]
    unfold eDR
    refine le_min ?_ ?_
    · have he : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.exp_neg, div_one, one_div]
      exact inv_anti₀ (Real.exp_pos 1) he.le
    · norm_num

end QPDRA
