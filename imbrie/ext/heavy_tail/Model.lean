import imbrie.ext.weak_link.Model

/-!
# Ising chains with constant coupling and disorder in the site terms

Open chain of `L` spins-1/2. Every bond carries the same coupling `σ^z_i σ^z_{i+1}`. All the
disorder sits in the single-site terms

  `H_L = ∑_i m_i (a_i σ^z_i + b_i σ^x_i) + ∑_i σ^z_i σ^z_{i+1}`,

a field of signed magnitude `m_i` along a unit vector `(b_i, 0, a_i)` in the `xz` plane. Per
site there are two independent variables, uniform on `[-1, 1]`: `u_i` and `l_i`, and

  `m_i = pin i (l_i) + u_i`,   `(a_i, b_i) = ((1 - t_i²), 2 t_i) / (1 + t_i²)`,   `t_i = tilt (l_i)`.

The functions `pin` and `tilt` are the fields of `HeavyTail.Site` (in `heavy_tail.Numerics`).
The sites with `|l| ≤ n^{-1/4}/2` must be weak links: either their tilt is below `1/Q n`
(`Aligned`), or their field is strong and off resonance with the next site (`Strong`).
Three choices are worked out:

* `heavy_tail.Strong`: a heavy-tailed `pin` (a multiple of `Q k / 2` between `Q k / 2` and
  `Q k ^ 2` on a site of level `k = ⌊(2|l|)⁻⁴⌋`, the same function at every site) and an
  arbitrary tilt: a strong field along any axis;
* `heavy_tail.Heavy`: a heavy-tailed, lacunary `pin` (the longitudinal field is of size `Q k`
  on a site of level `k = ⌊(2|l|)⁻⁴⌋`) and a tilt that keeps the transverse field of order one;
* `heavy_tail.Smooth`: `pin = 0` and the smooth tilt `exp (-exp (l⁻⁸)) / 2`. All fields are
  bounded, and both site functions are smooth functions of `(u_i, l_i)`.

The sample space is that of the weak-link chain (seven uniform coordinates per site), of
which the Hamiltonian uses two: coordinate `2` is `u_i`, coordinate `3` is `l_i`.
`HeavyTail.isPLIOMLocalized` in `heavy_tail.Main` proves stretched-exponential localization
of the ensemble for every `Site` whose frozen sites are `Restorable`.
-/

open MeasureTheory MBL

noncomputable section

namespace HeavyTail

/-- The scales, `2^(2^(n² + 3n + 5))`. Each divides the next, and each is far larger than a
power `4^n` of the square of the previous one (`HeavyTail.Q_rec`). -/
def Q (n : ℕ) : ℕ := 2 ^ 2 ^ (n ^ 2 + 3 * n + 5)

/-- The bound on the heavy part of the field of a site of level `n`. -/
def Qb (n : ℕ) : ℕ := Q n ^ 2

/-- The level of a site: the largest `n` with `|l| ≤ n^{-1/4} / 2`. -/
def lev (l : ℝ) : ℕ := ⌊((2 * |l|)⁻¹) ^ 4⌋₊

/-- `a σ^z + b σ^x`. -/
def zeta (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (a : ℂ) • pauli 2 + (b : ℂ) • pauli 0

abbrev Word := Option (Fin 3) × Option (Fin 3)

/-- Coefficients may depend measurably on the heavy coordinates, which are held
fixed during field resampling. This includes a fixed lab-frame interaction
expressed in the random field frame. -/
structure Background where
  coeff : (ℕ → ℝ) → ℕ → Word → ℝ
  measurable_coeff : ∀ k w, Measurable fun l => coeff l k w
  bound : ℝ
  bounded : ∀ l k, ∑ w, |coeff l k w| ≤ bound

/-- Zero background recovers the constant-coupling models. -/
def Background.empty : Background where
  coeff := fun _ _ _ => 0
  measurable_coeff := fun _ _ => measurable_const
  bound := 0
  bounded := by simp

end HeavyTail
