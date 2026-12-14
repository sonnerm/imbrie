import imbrie.BufferedTrial
import imbrie.ClearGeneratorField

/-! # One graded gap threshold for the ratio, its field response, and rejection -/

noncomputable section
open MBL MeasureTheory Matrix BoundedMBL
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.CubicTest
variable {L : ℕ}

def threshold (a t : ℝ) (w : ℕ) := Real.exp (-a*t*w/3)

theorem cube (a t : ℝ) (w : ℕ) : threshold a t w^3 = Real.exp (-a*t*w) := by
  rw [threshold,←Real.exp_nat_mul]; congr 1; ring

/-- The quotient estimate for a single threshold at both endpoints. The
amplitude is bounded by g³; its own resampling variation is recorded explicitly. -/
theorem common_pass (E F : Config L → ℝ) (V W : Op L) (s u : Config L)
    {g η b d : ℝ} (hg : 0<g) (hd : 0≤d)
    (left : g≤|E s-E u|) (right : g≤|F s-F u|)
    (amp : ‖W s u‖≤g^3) (response : ‖V s u-W s u‖≤η*d)
    (gap : |(E s-E u)-(F s-F u)|≤b*d) :
    ‖W s u‖ ≤ g^2*|F s-F u| ∧
    ‖swGenerator E V s u-swGenerator F W s u‖ ≤ (η/g+b*g)*d := by
  have pass := amp.trans (show g^3 ≤ g^2*|F s-F u| by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left right (sq_nonneg _))
  have sec := swGenerator_entry_secant E F V W s u hg (sq_nonneg _) left pass response gap
  have coeff : η + g^2*b = g*(η/g+b*g) := by field_simp
  have rhs := mul_le_mul_of_nonneg_right coeff.le hd
  rw [mul_assoc] at rhs
  exact ⟨pass, le_of_mul_le_mul_left (sec.trans rhs) hg⟩

/-- Constant numerators and a bare gap of slope two give the stated
2g generator secant. For varying physical numerators the extra η/g is paid. -/
theorem constant_numerator (E F : Config L → ℝ) (V : Op L) (s u : Config L)
    {g d : ℝ} (hg : 0<g) (hd : 0≤d) (left : g≤|E s-E u|) (right : g≤|F s-F u|)
    (amp : ‖V s u‖≤g^3) (gap : |(E s-E u)-(F s-F u)|≤2*d) :
    ‖swGenerator E V s u-swGenerator F V s u‖≤2*g*d := by
  simpa using (common_pass E F V V s u hg hd left right amp (η:=0) (by simp) gap).2

/-- The reject event uses the identical cutoff on the actual installed
gap and inherits its one-coordinate probability price. -/
theorem law_failure {P γ t} {p : Prices t} {o k} (x : ScaleClass P γ t p o L k)
    (s u : Config L) (i : Fin L) (different : s i ≠ u i)
    (clear : MeasurableSet {ω | Clear (x.paid ω) i}) (a : ℝ) (w : ℕ) :
    law P {ω | Clear (x.paid ω) i ∧ |x.energy ω s-x.energy ω u|<threshold a t w} ≤
      (2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (threshold a t w) := by
  simpa only [sub_zero] using x.law_clear_gap_window_le s u i different clear 0 (threshold a t w)

/-- In the buffered version use half the same threshold. The retained
piece vanishes at g and the passing ratio pays only a factor two. -/
theorem buffered (E : Config L → ℝ) (V : Op L) (s u : Config L) {g : ℝ} (hg : 0<g)
    (amp : ‖V s u‖≤g^3) :
    ‖BufferedRatio.passing (g/2) E V s u‖ ≤ (2*g^2)*|E s-E u| ∧
    (g≤|E s-E u| → BufferedRatio.retained (g/2) E V s u = 0) := by
  refine ⟨BufferedRatio.passing_ratio (by positivity) _ _ _ _ (amp.trans_eq (by ring)),?_⟩
  intro ok
  exact BufferedRatio.retained_zero (by positivity) _ _ _ _ (by linarith)

end ImbrieModel.Multiscale.CubicTest
