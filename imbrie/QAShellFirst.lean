import imbrie.PZFourier

/-! # First divided differences when both energies and the numerator move

Confluent second differences telescope each energy change, including repeated
nodes. Independent scalar offsets on the two energy functions cancel. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel.Birth.Stage ImbrieModel.RecordStage

namespace QAShell

variable {n : Type*} [Fintype n] [DecidableEq n]

def s1 (f : ℝ → ℝ) (g h : n → ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => (first f (g u - g v) (h u - h v) : ℂ) * Y u v

omit [Fintype n] [DecidableEq n] in
theorem s1_symm (f : ℝ → ℝ) (g h : n → ℝ) (Y : Matrix n n ℂ) :
    s1 f g h Y = s1 f h g Y := by
  ext u v
  simp only [s1,Matrix.of_apply,first_symm f (g u - g v)]

theorem s1_left (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ)
    (g g' h : n → ℝ) (Y : Matrix n n ℂ)
    {M c : ℝ} (hM : 0 ≤ M) (hg : ∀ u, |g' u - g u - c| ≤ M) :
    ‖s1 (χ.fδ δ) g' h Y - s1 (χ.fδ δ) g h Y‖ ≤
      PZ.c2 χ * (δ⁻¹)^3 * M * ‖Y‖ := by
  let d := fun u => g' u - g u - c
  let Z := Matrix.of fun u v => ((d u - d v : ℝ) : ℂ) * Y u v
  have hz : ‖Z‖ ≤ 2 * M * ‖Y‖ := PZ.diagDiff_bound d hM hg Y
  have he : s1 (χ.fδ δ) g' h Y - s1 (χ.fδ δ) g h Y =
      Matrix.of (fun u v =>
        (second (χ.fδ δ) (g' u-g' v) (h u-h v) (g u-g v) : ℂ) * Z u v) := by
    ext u v
    simp only [s1,Z,Matrix.sub_apply,Matrix.of_apply,← sub_mul,← Complex.ofReal_sub,
      ← second_sub]
    rw [show d u - d v = (g' u-g' v) - (g u-g v) by unfold d; ring]
    push_cast
    ring
  rw [he]
  refine (PZ.schur2_bound χ hδ g' h g Z).trans ?_
  have h2 := PZ.c2_nonneg χ
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring)

theorem s1_two (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ)
    (g h g' h' : n → ℝ) (Y Y' : Matrix n n ℂ)
    {M c d : ℝ} (hM : 0 ≤ M) (hg : ∀ u, |g' u - g u - c| ≤ M)
    (hh : ∀ u, |h' u - h u - d| ≤ M) :
    ‖s1 (χ.fδ δ) g' h' Y' - s1 (χ.fδ δ) g h Y‖ ≤
      PZ.c1 χ * (δ⁻¹)^2 * ‖Y'-Y‖ + 2 * PZ.c2 χ * (δ⁻¹)^3 * M * ‖Y‖ := by
  have hy : s1 (χ.fδ δ) g' h' Y' - s1 (χ.fδ δ) g' h' Y = s1 (χ.fδ δ) g' h' (Y'-Y) := by
    ext u v
    simp only [s1,Matrix.sub_apply,Matrix.of_apply,mul_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s1 (χ.fδ δ) g' h' Y) _).trans ?_
  rw [hy]
  refine add_le_add (PZ.schur1_bound χ hδ g' h' _) ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s1 (χ.fδ δ) g h' Y) _).trans ?_
  have he := s1_left χ hδ h h' g Y hM hh
  rw [s1_symm _ h' g, s1_symm _ h g] at he
  exact (add_le_add (s1_left χ hδ g g' h' Y hM hg) he).trans_eq (by ring)

end QAShell
