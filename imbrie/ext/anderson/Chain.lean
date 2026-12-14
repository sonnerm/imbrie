import imbrie.ext.anderson.Ensemble

/-!
The right Dirichlet solution of the one-particle eigenvalue equation.

For a chain with sites `0, …, L-1`, potential `ω` and energy `E`, every solution
of `f (j-1) + ω j * f j + f (j+1) = E * f j` with `f L = 0` is a multiple of
`theta L ω E`, normalized by `theta L ω E (L-1) = 1`. The value at site `j`
depends only on the potential at the sites to the right of `j`.
-/

open scoped ENNReal

noncomputable section
namespace Anderson

/-- Solution of the three-term recursion `s (n+2) = c (n+1) * s (n+1) - s n`
with `s 0 = 1`, `s 1 = c 0`. -/
def sol (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c 0
  | (n + 2) => c (n + 1) * sol c (n + 1) - sol c n

/-- The right Dirichlet solution at site `j` of the chain of length `L`. -/
def theta (L : ℕ) (ω : ℕ → ℝ) (E : ℝ) (j : ℕ) : ℝ :=
  if j < L then sol (fun n => E - ω (L - 1 - n)) (L - 1 - j) else 0

/-- `√|θ_b| / √|θ_a|` in `[0, ∞]`. -/
def thetaRatio (L : ℕ) (ω : ℕ → ℝ) (E : ℝ) (a b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt |theta L ω E b|) / ENNReal.ofReal (Real.sqrt |theta L ω E a|)

end Anderson
