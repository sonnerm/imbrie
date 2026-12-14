import imbrie.RecordStageDifferences

/-! # PV, point 09 of `cap_price.md`: the four-context identity

One identity from the defining relations of first and second divided differences, instantiated for
`DivDiff.ofReal f` (any `f : ℝ → ℝ` with the confluent kernels `RecordStage.first`,
`RecordStage.second`). `DivDiff.indexed` is the version with each context a sum of atom
contributions (the connector expansion of point 09). -/

noncomputable section

namespace PV

/-- First and second divided differences of `f` on a set `U`, given by their defining
relations. The middle argument of `f2` is the shared node. -/
structure DivDiff (K : Type*) [CommRing K] where
  U : Set K
  f : K → K
  f1 : K → K → K
  f2 : K → K → K → K
  rel1 : ∀ x ∈ U, ∀ y ∈ U, (x - y) * f1 x y = f x - f y
  symm1 : ∀ x ∈ U, ∀ y ∈ U, f1 x y = f1 y x
  rel2 : ∀ x ∈ U, ∀ y ∈ U, ∀ w ∈ U, (x - w) * f2 x y w = f1 x y - f1 w y

namespace DivDiff
variable {K : Type*} [CommRing K] (F : DivDiff K)

/-- The four-context identity (point 09), with `b = x₀₁ - x₀₀`, `c = x₁₁ - x₀₁`,
`e = x₁₀ - x₀₀`, `d = x₁₁ - x₁₀ - b`. Context `ij`: left end extended iff `i = 1`, right end
extended iff `j = 1`. -/
theorem four_context {x₀₀ x₀₁ x₁₀ x₁₁ : K} (h₀₀ : x₀₀ ∈ F.U) (h₀₁ : x₀₁ ∈ F.U)
    (h₁₀ : x₁₀ ∈ F.U) (h₁₁ : x₁₁ ∈ F.U) :
    F.f x₁₁ - F.f x₁₀ - F.f x₀₁ + F.f x₀₀ =
      (x₁₁ - x₁₀ - (x₀₁ - x₀₀)) * F.f1 x₁₁ x₁₀ +
      (x₀₁ - x₀₀) * (x₁₁ - x₀₁) * F.f2 x₁₁ x₀₀ x₀₁ +
      (x₀₁ - x₀₀) * (x₁₀ - x₀₀) * F.f2 x₁₀ x₁₁ x₀₀ := by
  have r₁ := F.rel1 x₁₁ h₁₁ x₁₀ h₁₀
  have r₀ := F.rel1 x₀₁ h₀₁ x₀₀ h₀₀
  have hc := F.rel2 x₁₁ h₁₁ x₀₀ h₀₀ x₀₁ h₀₁
  have he := F.rel2 x₁₀ h₁₀ x₁₁ h₁₁ x₀₀ h₀₀
  have s₁ := F.symm1 x₁₀ h₁₀ x₁₁ h₁₁
  have s₂ := F.symm1 x₀₀ h₀₀ x₁₁ h₁₁
  linear_combination (-1 : K) * r₁ + r₀ - (x₀₁ - x₀₀) * hc - (x₀₁ - x₀₀) * he
    - (x₀₁ - x₀₀) * s₁ + (x₀₁ - x₀₀) * s₂

/-- The four contexts as sums over atoms: `x_ab = base + ∑ j, u j ab`. The mixed difference is
one-connector terms (the atom's own mixed increment) plus ordered two-connector terms. -/
theorem indexed {ι : Type*} (js : Finset ι) (base : K) (u₀₀ u₀₁ u₁₀ u₁₁ : ι → K)
    (h₀₀ : base + ∑ j ∈ js, u₀₀ j ∈ F.U) (h₀₁ : base + ∑ j ∈ js, u₀₁ j ∈ F.U)
    (h₁₀ : base + ∑ j ∈ js, u₁₀ j ∈ F.U) (h₁₁ : base + ∑ j ∈ js, u₁₁ j ∈ F.U) :
    let x₀₀ := base + ∑ j ∈ js, u₀₀ j
    let x₀₁ := base + ∑ j ∈ js, u₀₁ j
    let x₁₀ := base + ∑ j ∈ js, u₁₀ j
    let x₁₁ := base + ∑ j ∈ js, u₁₁ j
    F.f x₁₁ - F.f x₁₀ - F.f x₀₁ + F.f x₀₀ =
      ∑ j ∈ js, (u₁₁ j - u₁₀ j - u₀₁ j + u₀₀ j) * F.f1 x₁₁ x₁₀ +
      ∑ j ∈ js, ∑ k ∈ js,
        ((u₀₁ j - u₀₀ j) * (u₁₁ k - u₀₁ k) * F.f2 x₁₁ x₀₀ x₀₁ +
         (u₀₁ j - u₀₀ j) * (u₁₀ k - u₀₀ k) * F.f2 x₁₀ x₁₁ x₀₀) := by
  intro x₀₀ x₀₁ x₁₀ x₁₁
  rw [F.four_context h₀₀ h₀₁ h₁₀ h₁₁]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    x₀₀, x₀₁, x₁₀, x₁₁]
  ring

end DivDiff

/-! ## Instance: any real function, confluent kernels -/

/-- Any `f : ℝ → ℝ` with `RecordStage.first`/`second`; no hypothesis on `f` (the relations hold
by definition, the derivative entering only at coincident nodes). For `f_δ`, which is smooth,
these are the genuine divided differences. -/
def DivDiff.ofReal (f : ℝ → ℝ) : DivDiff ℝ where
  U := Set.univ
  f := f
  f1 := ImbrieModel.RecordStage.first f
  f2 := ImbrieModel.RecordStage.second f
  rel1 x _ y _ := ImbrieModel.RecordStage.first_sub f x y
  symm1 x _ y _ := ImbrieModel.RecordStage.first_symm f x y
  rel2 x _ y _ w _ := ImbrieModel.RecordStage.second_sub f x y w

end PV
