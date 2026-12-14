import imbrie.ConnectorGradedT1a
import imbrie.ext.weak_link.Krylov

/-!
# Vacuity of `LLA` for a nonpositive constant, and monotonicity in the constant

For `C ≤ 0` the hypothesis `LLA P γ ν C` is contradictory: the single-site box has two
eigenvalues within `2 (3 + |γ|)` of each other almost surely, so the small-gap event has
probability one, while the bound `ofReal (δ^ν * C)` vanishes.
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.LLAVacuous

theorem abs_spinSign_le (b : Fin 2) : |spinSign b| ≤ 1 := by
  unfold spinSign
  split_ifs <;> simp

theorem abs_leftSpin_le {L : ℕ} (s : Config L) (k : Fin (L+1)) : |leftSpin s k| ≤ 1 := by
  unfold leftSpin
  induction k using Fin.cases with
  | zero => simp
  | succ i => simpa using abs_spinSign_le (s i)

theorem abs_rightSpin_le {L : ℕ} (s : Config L) (k : Fin (L+1)) : |rightSpin s k| ≤ 1 := by
  unfold rightSpin
  induction k using Fin.lastCases with
  | last => simp
  | cast i => simpa using abs_spinSign_le (s i)

theorem abs_bareEnergy_le (ω : Disorder) (o : ℤ) (s : Config 1)
    (hf : ∀ x : ℤ, |field ω x| ≤ 1) (hb : ∀ x : ℤ, |bond ω x| ≤ 1) :
    |bareEnergy ω o s| ≤ 3 := by
  have h1 : |∑ i : Fin 1, field ω (o + (i.val : ℤ)) * spinSign (s i)| ≤ 1 := by
    rw [Fin.sum_univ_one, abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (hf _) (abs_spinSign_le _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : |∑ k : Fin 2, bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_mul]
          have a := hb (o + (k.val : ℤ) - 1)
          have b := abs_leftSpin_le s k
          have c := abs_rightSpin_le s k
          exact (mul_le_mul (mul_le_mul a b (abs_nonneg _) zero_le_one) c (abs_nonneg _)
            (by norm_num)).trans (by norm_num)
      _ = 2 := by simp
  unfold bareEnergy
  exact (abs_add_le _ _).trans (by linarith)

theorem norm_boxHam_le (γ : ℝ) (ω : Disorder) (o : ℤ)
    (ht : ∀ x : ℤ, |transverse ω x| ≤ 1)
    (hf : ∀ x : ℤ, |field ω x| ≤ 1) (hb : ∀ x : ℤ, |bond ω x| ≤ 1) :
    ‖boxHam γ ω o 1‖ ≤ 3 + |γ| := by
  unfold boxHam
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold bareDiagonal
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun s => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_bareEnergy_le ω o s hf hb
  · rw [Fin.sum_univ_one]
    unfold flipTerm
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc _ ≤ |γ| * 1 * 1 := by
          gcongr
          · exact ht _
          · exact MFI.norm_siteOp_pauli_zero_le _
      _ = |γ| := by ring

/-- `LLA` is contradictory for `C ≤ 0`. -/
theorem not_LLA_of_nonpos {P : DisorderLaw} {γ ν C : ℝ} (hC : C ≤ 0) : ¬ LLA P γ ν C := by
  intro h
  set δ : ℝ := 7 + 2 * |γ| with hδ
  have hδ0 : 0 < δ := by positivity
  have hle := h 0 1 δ hδ0
  have hbound : ENNReal.ofReal (δ ^ ν * C ^ 1) = 0 := by
    rw [ENNReal.ofReal_eq_zero, pow_one]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hδ0.le _) hC
  rw [hbound] at hle
  have hae : ∀ᵐ ω ∂law P, ¬ HeavyTail.HasGap (boxHam γ ω 0 1) δ := by
    filter_upwards [ImbrieModel.GraphRotation.ConnectorGraded.Final.ae_streams_bound P] with ω ⟨ht, hf, hb⟩
    rintro ⟨hH, hsep⟩
    have hn := norm_boxHam_le γ ω 0 ht hf hb
    let s0 : Config 1 := fun _ => 0
    let s1 : Config 1 := fun _ => 1
    have hne : s0 ≠ s1 := fun e => by
      have := congrFun e 0
      simp [s0, s1] at this
    have h0 := WeakLink.abs_eigenvalues_le_norm hH s0
    have h1 := WeakLink.abs_eigenvalues_le_norm hH s1
    have := hsep s0 s1 hne
    have := abs_sub (hH.eigenvalues s0) (hH.eigenvalues s1)
    have := abs_sub_comm (hH.eigenvalues s0) (hH.eigenvalues s1)
    linarith [hsep s0 s1 hne, abs_sub (hH.eigenvalues s0) (hH.eigenvalues s1)]
  have hc : law P {ω | ¬ HeavyTail.HasGap (boxHam γ ω 0 1) δ}ᶜ = 0 := by
    exact ae_iff.mp hae
  have h1 := measure_univ_le_add_compl (μ := law P) {ω | ¬ HeavyTail.HasGap (boxHam γ ω 0 1) δ}
  rw [hc, add_zero, measure_univ] at h1
  have := h1.trans hle
  simp at this

/-- Monotonicity in the constant. -/
theorem _root_.ImbrieModel.LLA.mono_C {P : DisorderLaw} {γ ν C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (h : LLA P γ ν C) : LLA P γ ν C' := by
  intro o n δ hδ
  refine (h o n δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ δ ^ ν := Real.rpow_nonneg hδ.le _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hCC n) this

end ImbrieModel.LLAVacuous
