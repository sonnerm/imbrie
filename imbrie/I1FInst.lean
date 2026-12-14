import imbrie.I1FRun

/-!
# I1FInst: fixed filter and gate functions (`psi0`, `theta0`, `par0`)

Concrete parameter set `par0 : I1FRun.Params` using the triangle filter `psi0 x = max 0 (1 - |x|)`
and piecewise-linear gate `theta0 s = min 1 (max 0 (2 - 4 * s))`.
-/

set_option autoImplicit false

noncomputable section

namespace I1FInst

/-! ## Fixed functions -/

/-- `ψ(x) = max(0, 1 − |x|)`: even, `ψ(0) = 1`, `ψ = 0` for `|x| ≥ 1`. -/
def psi0 (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- `ϑ(s) = min(1, max(0, 2 − 4s))`. -/
def theta0 (s : ℝ) : ℝ := min 1 (max 0 (2 - 4 * s))

/-- A parameter set of the interface. -/
def par0 : I1FRun.Params where
  cut := fun _ => 1
  cut_even := fun _ => rfl
  ψ := psi0
  ψ_even := fun x => by simp [psi0, abs_neg]
  ψ_zero := by simp [psi0]
  ψ_vanish := fun x hx => by
    simp only [psi0]
    exact max_eq_left (by linarith)
  ϑ := theta0
  ϑ_zero := fun s hs => by
    simp only [theta0]
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  ϑ_one := fun s hs => by
    simp only [theta0]
    exact min_eq_left (le_max_of_le_right (by linarith))

end I1FInst
