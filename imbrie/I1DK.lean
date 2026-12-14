import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# I1DK: rank-one projectors and two-sided sin θ bound (W6ρ′, dimension free)

Source: `imbrie/i1_bounds.md` 5.2, **W6ρ′**. The analytic core is the two-sided sin θ theorem for
an isolated eigenvector anywhere in the spectrum (no dimension factor):
* `proj`: the rank-one projector `|v⟩⟨v|`.
* `sin_theta_two_sided`: for an isolated unit eigenvector `φ` of a self-adjoint `K` (eigenvalue `l`,
  two-sided gap `‖(K − l)ψ‖ ≥ g‖ψ‖` on `φ^⊥`) and a unit eigenvector `φ′` of `K′` with
  `|l′ − l| ≤ ‖K′ − K‖ < g`, `‖φ′ − ⟪φ, φ′⟫ φ‖ ≤ ‖K′ − K‖ / (g − ‖K′ − K‖)`.
-/

namespace I1DK

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `|v⟩⟨v|`. -/
noncomputable def proj (v : E) : E →L[ℂ] E := InnerProductSpace.rankOne ℂ v v

omit [FiniteDimensional ℂ E] in
/-- The part of `v` orthogonal to a unit vector `φ` is orthogonal to `φ`. -/
private lemma inner_perp {φ : E} (hφ : ‖φ‖ = 1) (v : E) : ⟪φ, v - ⟪φ, v⟫_ℂ • φ⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hφ, mul_one, sub_self]

omit [FiniteDimensional ℂ E] in
/-- Pythagoras: `‖v − ⟪φ, v⟫ φ‖² = ‖v‖² − |⟪φ, v⟫|²` for a unit vector `φ`. -/
private lemma norm_perp_sq {φ : E} (hφ : ‖φ‖ = 1) (v : E) :
    ‖v - ⟪φ, v⟫_ℂ • φ‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪φ, v⟫_ℂ‖ ^ 2 := by
  have h : RCLike.re ⟪v, ⟪φ, v⟫_ℂ • φ⟫_ℂ = ‖⟪φ, v⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm v φ, RCLike.mul_conj]
    norm_cast
  rw [norm_sub_sq (𝕜 := ℂ), h, norm_smul, hφ]
  ring

omit [FiniteDimensional ℂ E] in
private lemma norm_perp_le {φ : E} (hφ : ‖φ‖ = 1) (v : E) : ‖v - ⟪φ, v⟫_ℂ • φ‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_perp_sq hφ]
  linarith [sq_nonneg ‖⟪φ, v⟫_ℂ‖]

/-- **sin θ for an isolated eigenvector anywhere in the spectrum.** The conditional
eigenprojectors `P^{a|η}` of a core that controls a younger one (the indicator case of W6ρ′) sit
anywhere in the spectrum. Here the gap is two-sided, `‖(K − l)ψ‖ ≥ g‖ψ‖` on `φ^⊥` (all other
eigenvalues of the self-adjoint `K` at distance `≥ g` from `l`), and `|l′ − l| ≤ ‖K′ − K‖` (Weyl,
for the eigenvalue with the same index). Self-adjointness of `K` is used; `K′` is arbitrary. -/
theorem sin_theta_two_sided {K K' : E →L[ℂ] E} (hK : IsSelfAdjoint K)
    {φ φ' : E} {l l' g : ℝ} (hφ : ‖φ‖ = 1) (hφ' : ‖φ'‖ = 1)
    (hKφ : K φ = (l : ℂ) • φ) (hK'φ' : K' φ' = (l' : ℂ) • φ')
    (hgap : ∀ ψ : E, ⟪φ, ψ⟫_ℂ = 0 → g * ‖ψ‖ ≤ ‖K ψ - (l : ℂ) • ψ‖)
    (hl' : |l' - l| ≤ ‖K' - K‖) (hsmall : ‖K' - K‖ < g) :
    ‖φ' - ⟪φ, φ'⟫_ℂ • φ‖ ≤ ‖K' - K‖ / (g - ‖K' - K‖) := by
  have hperp0 := inner_perp hφ φ'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟪φ, φ'⟫_ℂ := ⟨_, rfl⟩
  rw [← hc] at hperp0 ⊢
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E, ψ = φ' - c • φ := ⟨_, rfl⟩
  rw [← hψ] at hperp0 ⊢
  obtain ⟨w, hw⟩ : ∃ w : E, w = (K' - K) φ' := ⟨_, rfl⟩
  have hsymm : ∀ x y : E, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := fun x y => by
    have h := ContinuousLinearMap.adjoint_inner_left K y x
    rwa [hK.adjoint_eq] at h
  have hφφ : ⟪φ, φ⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hφ
  -- `(K − l′)ψ = −w − c (l − l′) φ`, and it is orthogonal to `φ`
  have hu : K ψ - (l' : ℂ) • ψ = -w - (c * ((l : ℂ) - l')) • φ := by
    rw [hψ, hw, map_sub, map_smul, hKφ, sub_apply, hK'φ']
    module
  have hu0 : ⟪φ, K ψ - (l' : ℂ) • ψ⟫_ℂ = 0 := by
    rw [inner_sub_right, ← hsymm, hKφ, inner_smul_left, inner_smul_right, hperp0, mul_zero,
      mul_zero, sub_zero]
  have hcw : c * ((l : ℂ) - l') = -⟪φ, w⟫_ℂ := by
    have h := hu0
    rw [hu, inner_sub_right, inner_neg_right, inner_smul_right, hφφ, mul_one] at h
    linear_combination (-1 : ℂ) * h
  have hnu : ‖K ψ - (l' : ℂ) • ψ‖ ≤ ‖K' - K‖ := by
    have e : K ψ - (l' : ℂ) • ψ = -(w - ⟪φ, w⟫_ℂ • φ) := by
      rw [hu, hcw]
      module
    have hwn : ‖w‖ ≤ ‖K' - K‖ := by
      have h := (K' - K).le_opNorm φ'
      rwa [hφ', mul_one, ← hw] at h
    rw [e, norm_neg]
    exact (norm_perp_le hφ w).trans hwn
  have hB : g * ‖ψ‖ ≤ ‖K' - K‖ + ‖K' - K‖ * ‖ψ‖ := by
    have e : K ψ - (l : ℂ) • ψ = (K ψ - (l' : ℂ) • ψ) + ((l' - l : ℝ) : ℂ) • ψ := by
      push_cast
      module
    calc g * ‖ψ‖ ≤ ‖K ψ - (l : ℂ) • ψ‖ := hgap ψ hperp0
      _ ≤ ‖K ψ - (l' : ℂ) • ψ‖ + ‖((l' - l : ℝ) : ℂ) • ψ‖ := by
        rw [e]
        exact norm_add_le _ _
      _ ≤ ‖K' - K‖ + ‖K' - K‖ * ‖ψ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
  rw [le_div_iff₀ (sub_pos.mpr hsmall)]
  linarith

end I1DK

