import imbrie.QAShellSmall
import imbrie.QAShellBudget

/-! # Fixed moments and the shell-weight correction -/
set_option autoImplicit false
noncomputable section
open ImbrieModel

namespace QAShell

variable {n q : ℕ} {ε A E w d R D M U b x y : ℝ}

theorem Tiny.factor (h : Tiny ε) (hn : 1 ≤ n) :
    16384 * moments * ε ^ (-(n:ℝ)/20000) ≤ ε ^ (-(n:ℝ)/20) * QPConstEx.δT ^ (n-q) := by
  have he := h.pos
  have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 16384 * moments ≤ ε ^ (-((n:ℝ)/100)) :=
    h.const (by linarith [moments_pos]) (by unfold QPConstEx.κT; linarith)
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ ε ^ (-(n:ℝ)/20000))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.aux_power hn (q := q))
    (show 0 ≤ ε^(-(n:ℝ)/20) by positivity))
  rw [← Real.rpow_add he,← Real.rpow_add he]
  exact h.power (by linarith)

theorem Tiny.spend (h : Tiny ε) (hn : 1 ≤ n)
    (hD : 0 ≤ D) (hE : D ≤ E) (hM : 0 ≤ M) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hd : 0 ≤ d) (ht : b ≤ 1)
    (hx' : x ≤ 2048 * (w * d) * b) (hy' : y ≤ 4096 * (w * d) * E)
    (hm : M * b ≤ E) (hu : U * b ≤ 1)
    (hr : ∀ m : ℕ, 3 ≤ m → m ≤ 5 → R^m ≤ ε ^ (-(n:ℝ)/20000))
    (ha : QPConstEx.δT ^ (n-q) * w ≤ A) :
    budget (PZ.Ksh Birth.Stage.Cutoff.witness) moments R D M U x y ≤
      ε ^ (-(n:ℝ)/20) * (A * E) * d := by
  have he := h.pos
  have h0 := hD.trans hE
  have hh := QAShell.spend (PZ.Ksh_nonneg Birth.Stage.Cutoff.witness) (le_add_of_nonneg_right (PZ.c3_nonneg Birth.Stage.Cutoff.witness))
    hD hE hM hU hR hx hy (mul_nonneg hw hd) ht hx' hy' hm hu hr
  refine hh.trans ?_
  change 16384 * moments * ε ^ (-(n:ℝ)/20000) * (w*d) * E ≤ _
  calc
    _ ≤ ε ^ (-(n:ℝ)/20) * QPConstEx.δT ^ (n-q) * (w*d) * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h.factor hn) (mul_nonneg hw hd)) h0
    _ = ε ^ (-(n:ℝ)/20) * (QPConstEx.δT ^ (n-q) * w * E) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha h0) (by positivity)) hd

end QAShell
