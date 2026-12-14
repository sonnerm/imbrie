import imbrie.QADualMotion
import imbrie.QAGaugeWindowCharge

/-! # Recover the slow residual estimate on selected records -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX QAGauge

namespace QADual
theorem reduce_residual {ε W : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 0 ≤ W) (j : ℕ)
    {p : ℕ} (hp : QPConstEx.ashT j ≤ p) (α d : ℝ) :
    QPS2.env (reserve W ε (j+1)/4) ε 157 α p 0 d ≤
    QPS2.env (QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W) ε 150 α p 0 d := by
  let x := max (max (p : ℝ) (0 : ℕ)) d
  have hx : (p:ℝ) ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht := (toll_bounds j).1
  have hw : W/4 ≤ QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W := by
    linarith [mul_nonneg ht hW,(QAGauge.Triangle.fund_bounds hW j).1]
  have ha : ε ^ (-(QPConstEx.aT (j+1+1) : ℝ)) * ε ^ (157 * x) ≤ ε ^ (150 * x) := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith [lag j hp hx])
  unfold QPS2.env reserve
  calc
    _ = (W/4) * |α| * (ε ^ (-(QPConstEx.aT (j+1+1) : ℝ)) * ε ^ (157 * x)) := by
      unfold x
      ring
    _ ≤ (W/4) * |α| * ε ^ (150 * x) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hw (abs_nonneg _)) (by positivity)


variable {L : ℕ} {κ : Type} {T : QUNv.TwoRun L} {j : ℕ} {V : Finset (Fin L)}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {W : ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

theorem residual (hP : T.W.P.Valid) (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hfloor : QPConstEx.ashT j ≤ T.W.P.ashell (T.rA j).Y.st.k)
    (hm : ResidualCost T j e V (reserve W T.W.P.ε (j+1) / 4) T.W.P.ε 157 S φ dv) :
    ResidualCost T j e V (QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W) T.W.P.ε 150 S φ dv := by
  intro i hi hv
  have hs := (WeakA.mem_selSet_of_mem_sel T.W.P i.2).1
  have hp := (hfloor.trans (Weak.ashell_le_reset' T.W.P (T.rA j).Y.st hP hs)).trans
    (Weak.reset_le_grade T.W.P (T.rA j).Y.st hP hs)
  refine ⟨(hm i hi hv).1.trans (Finset.sum_le_sum fun c _ => ?_), (hm i hi hv).2⟩
  exact mul_le_mul_of_nonneg_right
    (reduce_residual hP.ε_pos hP.ε_lt_one.le hW j hp _ _) (hd c)

end QADual
