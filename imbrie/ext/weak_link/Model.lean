import imbrie.ext.Definitions

/-!
# The weak-link chain

An open chain of `L` spins-1/2 with a random field in a random direction at
every site and a random XYZ exchange on every bond, where the bond strength is

  `κ(l) = exp (-exp (l⁻⁴))`,   `l` uniform on `[-1, 1]`.

All bonds satisfy `κ ≤ e^{-e}`, and a fraction `(log m)^{-1/4}` of them is weaker
than `e^{-m}`.

  `H_L = ∑_i ∑_α h_{iα} σ^α_i + ∑_i κ(l_i) ∑_α n_{iα} σ^α_i σ^α_{i+1}`

with `h_{iα}`, `l_i`, `n_{iα}` independent and uniform on `[-1, 1]`.

The exponential localization conjecture is `WeakLink.Statement`.
The stretched-exponential sample conclusion `WeakLink.PStatement` is proved in `weak_link.Main`.
The ensemble result `WeakLink.isPLIOMLocalized` is proved in `weak_link.Ensemble`.
-/

open MeasureTheory MBL
open scoped ENNReal

noncomputable section

namespace WeakLink

/-- The uniform distribution on `[-1, 1]`. -/
def unif : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance : IsProbabilityMeasure unif :=
  ⟨by
    rw [unif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Seven independent uniform variables per site: three field components, the
bond variable, and three exchange components. -/
abbrev Disorder := ℕ × Fin 7 → ℝ

/-- The law of the disorder. -/
def law : Measure Disorder := Measure.infinitePi (fun _ : ℕ × Fin 7 => unif)

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ × Fin 7 => unif)))

/-- The field at site `i` along axis `α`. -/
def field (ω : Disorder) (i : ℕ) (α : Fin 3) : ℝ := ω (i, ⟨α.val, by omega⟩)

/-- The bond variable `l_i` of the bond `(i, i+1)`. -/
def bondVar (ω : Disorder) (i : ℕ) : ℝ := ω (i, 3)

/-- The exchange on the bond `(i, i+1)` along axis `α`. -/
def exchange (ω : Disorder) (i : ℕ) (α : Fin 3) : ℝ := ω (i, ⟨4 + α.val, by omega⟩)

/-- The bond strength `exp (-exp (l⁻⁴))`, with value `0` at `l = 0`. -/
def coupling (l : ℝ) : ℝ := if l = 0 then 0 else Real.exp (-Real.exp ((l⁻¹) ^ 4))

theorem coupling_nonneg (l : ℝ) : 0 ≤ coupling l := by
  unfold coupling
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Every bond is weaker than `e^{-e}`. -/
theorem coupling_le {l : ℝ} (hl : |l| ≤ 1) : coupling l ≤ Real.exp (-Real.exp 1) := by
  unfold coupling
  split_ifs with h0
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply Real.exp_le_exp.mpr
    have habs : 0 < |l| := abs_pos.mpr h0
    have h1 : 1 ≤ |l|⁻¹ := (one_le_inv₀ habs).mpr hl
    have h2 : (1 : ℝ) ≤ |l|⁻¹ ^ 4 := one_le_pow₀ h1
    have h3 : (l⁻¹) ^ 4 = |l|⁻¹ ^ 4 := by
      rw [← abs_inv, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h3]
    exact h2

/-- The weak-link Hamiltonian on `L` sites. -/
def hamiltonian (L : ℕ) (ω : Disorder) : Op L :=
  ∑ i : Fin L,
    ((∑ α : Fin 3, (field ω i.val α : ℂ) • siteOp i (pauli α)) +
      if h : i.val + 1 < L then
        (coupling (bondVar ω i.val) : ℂ) •
          ∑ α : Fin 3, (exchange ω i.val α : ℂ) •
            (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
      else 0)

/-- **Conjecture.** Almost every sample of the weak-link chain is sample localized. -/
def Statement : Prop :=
  ∀ᵐ ω ∂law, IsLIOMLocalizedSample fun L => hamiltonian L ω

/-- Almost every sample of the weak-link chain is sample localized with
stretching exponent `3/4`. See `WeakLink.pstatement` in `weak_link.Main`. -/
def PStatement : Prop :=
  ∀ᵐ ω ∂law, IsPLIOMLocalizedSample (fun L => hamiltonian L ω) (3 / 4)

end WeakLink
