import imbrie.QADual
import imbrie.QAGaugeWindowAllowance

/-! # Loss of the clock prefactor on passing to the slower rate -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QADual

theorem lag (j : ℕ) {p : ℕ} (hp : QPConstEx.ashT j ≤ p) {x : ℝ} (hx : p ≤ x) :
    (QPConstEx.aT (j+1+1) : ℝ) ≤ 7 * x := by
  linarith [(QPConstEx.aT_ratio j).2,(QPConstEx.aT_ratio (j+1)).2,QPConstEx.ashT_ge j,
    (Nat.cast_le (α := ℝ)).2 hp,Nat.cast_nonneg (α := ℝ) p]

theorem reduce {ε W : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 0 ≤ W) (j : ℕ)
    {p : ℕ} (hp : QPConstEx.ashT j ≤ p) (α d : ℝ) :
    QPS2.env (QAGauge.Triangle.toll j * (reserve W ε (j+1)/4)) ε 157 α p 0 d ≤
    QPS2.env (QAGauge.Triangle.toll j * (QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W)) ε 150 α p 0 d := by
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
    _ = QAGauge.Triangle.toll j * (W/4) * |α| * (ε ^ (-(QPConstEx.aT (j+1+1) : ℝ)) * ε ^ (157 * x)) := by
      unfold x
      ring
    _ ≤ QAGauge.Triangle.toll j * (W/4) * |α| * ε ^ (150 * x) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw ht) (abs_nonneg _)) (by positivity)

variable {L : ℕ} {Y Y' : GState L} {P P' : Params}
  (C : QUNv.PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {κ : Type} {V : Finset (Fin L)} {S : Finset κ} {dv : κ → ℝ} {φ : κ → Fin L → ℝ}

theorem slower {W : ℝ} (hP : P.Valid) (h4 : J4 P Y.st) (hβ : P.β = 39/40)
    (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (j : ℕ) (hfloor : QPConstEx.ashT j ≤ P.ashell Y.st.k)
    (hm : QAGauge.AbsMotion C π π' V (reserve W P.ε (j+1) / 4) 157 (QAGauge.Triangle.toll j) S φ dv) :
    QAGauge.AbsMotion C π π' V (QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W) 150
      (QAGauge.Triangle.toll j) S φ dv := by
  have he := hP.ε_pos
  have hu := hP.ε_lt_one.le
  constructor
  · intro a hv hc
    refine (hm.crowded a hv hc).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (abs_nonneg _))
    exact pow_le_pow_left₀ (Real.rpow_nonneg he.le _)
      (Real.rpow_le_rpow_of_exponent_ge he hu (by norm_num)) _
  · intro a hv
    refine (hm.priced a hv).trans (Finset.sum_le_sum fun c _ => ?_)
    have ht := hfloor.trans (QAGauge.shell_grade_bounds hP h4 hβ a).1
    exact mul_le_mul_of_nonneg_right (reduce he hu hW j ht _ _) (hd c)

end QADual

