import imbrie.QAShellScale
import imbrie.QPS2Shell
import imbrie.QPTwoCopySecond
import imbrie.QAShellFirst

/-! # Operator variation at moving cutoffs for zero, one and two connectors -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel.Birth.Stage

namespace QAShell

def budget (C K R D M U x y : ℝ) :=
  C * (R^3*y + 3*R^4*D*x) + K * (R*M + R^2*D*U) * (R^3*x)

variable {n : Type*} {δ δ' R D M U : ℝ}

def s0 (f : ℝ → ℝ) (g : n → ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => (f (g u - g v) : ℂ) * Y u v

def s2 (f : ℝ → ℝ) (g h i : n → ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => (ImbrieModel.RecordStage.second f (g u - g v) (h u - h v) (i u - i v) : ℂ) * Y u v

theorem s0_scale (χ : Cutoff) (hδ : 0 < δ) (g : n → ℝ) (Y : Matrix n n ℂ) :
    s0 (χ.fδ δ) g Y =
      s0 (χ.fδ 1) (fun u => g u / δ) (((δ⁻¹)^1) • Y) := by
  ext u v
  simp only [s0, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, ImbrieModel.AE.Kernel.scaled χ hδ,
    show δ⁻¹ * (g u - g v) = g u / δ - g v / δ by ring]
  push_cast
  ring

section
variable [Fintype n] [DecidableEq n]

theorem Width.s0_motion (w : Width δ δ' R D) (χ : Cutoff)
    (hM : 0 ≤ M) (hU : 0 ≤ U)
    (g g' : n → ℝ) (Y Y' : Matrix n n ℂ)
    (hg : Energy g g' M U) :
    ‖s0 (χ.fδ δ') g' Y' - s0 (χ.fδ δ) g Y‖ ≤
      budget (PZ.c0 χ) (2 * PZ.c1 χ) R D M U ‖Y‖ ‖Y'-Y‖ := by
  have hR := zero_le_one.trans w.one
  have hD := (abs_nonneg _).trans w.move
  have hm : 0 ≤ R*M + R^2*D*U := by positivity
  obtain ⟨_,hg⟩ := w.shift hg
  have hx := QPS2.schur0_two χ (show (0 : ℝ) < 1 by norm_num)
    (fun u => g u / δ)
    (fun u => g' u / δ')
    (((δ⁻¹)^1) • Y) (((δ'⁻¹)^1) • Y') hm hg
  simp only [inv_one,one_pow,mul_one] at hx
  rw [s0_scale χ w.right,s0_scale χ w.left]
  have hc := PZ.c0_nonneg χ
  have hk := PZ.c1_nonneg χ
  exact hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (w.numerator (by decide : 1 ≤ 3) Y Y') (by positivity))
    (mul_le_mul_of_nonneg_left (w.size (by decide : 1 ≤ 3) Y) (by positivity)))

end


theorem s1_scale (χ : Cutoff) (hδ : 0 < δ) (g h : n → ℝ) (Y : Matrix n n ℂ) :
    s1 (χ.fδ δ) g h Y =
      s1 (χ.fδ 1) (fun u => g u / δ) (fun u => h u / δ) (((δ⁻¹)^2) • Y) := by
  ext u v
  simp only [s1, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, PZ.first_fδ χ hδ,
    sub_div]
  push_cast
  ring

section
variable [Fintype n] [DecidableEq n]

theorem Width.s1_motion (w : Width δ δ' R D) (χ : Cutoff)
    (hM : 0 ≤ M) (hU : 0 ≤ U)
    (g h g' h' : n → ℝ) (Y Y' : Matrix n n ℂ)
    (hg : Energy g g' M U) (hh : Energy h h' M U) :
    ‖s1 (χ.fδ δ') g' h' Y' - s1 (χ.fδ δ) g h Y‖ ≤
      budget (PZ.c1 χ) (2 * PZ.c2 χ) R D M U ‖Y‖ ‖Y'-Y‖ := by
  have hR := zero_le_one.trans w.one
  have hD := (abs_nonneg _).trans w.move
  have hm : 0 ≤ R*M + R^2*D*U := by positivity
  obtain ⟨_,hg⟩ := w.shift hg
  obtain ⟨_,hh⟩ := w.shift hh
  have hx := s1_two χ (show (0 : ℝ) < 1 by norm_num)
    (fun u => g u / δ) (fun u => h u / δ)
    (fun u => g' u / δ') (fun u => h' u / δ')
    (((δ⁻¹)^2) • Y) (((δ'⁻¹)^2) • Y') hm hg hh
  simp only [inv_one,one_pow,mul_one] at hx
  rw [s1_scale χ w.right,s1_scale χ w.left]
  have hc := PZ.c1_nonneg χ
  have hk := PZ.c2_nonneg χ
  exact hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (w.numerator (by decide : 2 ≤ 3) Y Y') (by positivity))
    (mul_le_mul_of_nonneg_left (w.size (by decide : 2 ≤ 3) Y) (by positivity)))

end


theorem s2_scale (χ : Cutoff) (hδ : 0 < δ) (g h i : n → ℝ) (Y : Matrix n n ℂ) :
    s2 (χ.fδ δ) g h i Y =
      s2 (χ.fδ 1) (fun u => g u / δ) (fun u => h u / δ) (fun u => i u / δ) (((δ⁻¹)^3) • Y) := by
  ext u v
  simp only [s2, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, PZ.second_fδ χ hδ,
    sub_div]
  push_cast
  ring

section
variable [Fintype n] [DecidableEq n]

theorem Width.s2_motion (w : Width δ δ' R D) (χ : Cutoff)
    (hM : 0 ≤ M) (hU : 0 ≤ U)
    (g h i g' h' i' : n → ℝ) (Y Y' : Matrix n n ℂ)
    (hg : Energy g g' M U) (hh : Energy h h' M U) (hi : Energy i i' M U) :
    ‖s2 (χ.fδ δ') g' h' i' Y' - s2 (χ.fδ δ) g h i Y‖ ≤
      budget (PZ.c2 χ / 2) (PZ.c3 χ) R D M U ‖Y‖ ‖Y'-Y‖ := by
  have hR := zero_le_one.trans w.one
  have hD := (abs_nonneg _).trans w.move
  have hm : 0 ≤ R*M + R^2*D*U := by positivity
  obtain ⟨_,hg⟩ := w.shift hg
  obtain ⟨_,hh⟩ := w.shift hh
  obtain ⟨_,hi⟩ := w.shift hi
  have hx := TwoCopyShell.schur2_two χ (show (0 : ℝ) < 1 by norm_num)
    (fun u => g u / δ) (fun u => h u / δ) (fun u => i u / δ)
    (fun u => g' u / δ') (fun u => h' u / δ') (fun u => i' u / δ')
    (((δ⁻¹)^3) • Y) (((δ'⁻¹)^3) • Y') hm hg hh hi
  simp only [inv_one,one_pow,mul_one] at hx
  rw [s2_scale χ w.right,s2_scale χ w.left]
  have hc := PZ.c2_nonneg χ
  have hk := PZ.c3_nonneg χ
  exact hx.trans (add_le_add
    (mul_le_mul_of_nonneg_left (w.numerator (by decide : 3 ≤ 3) Y Y') (by positivity))
    (mul_le_mul_of_nonneg_left (w.size (by decide : 3 ≤ 3) Y) (by positivity)))

end

end QAShell
