import imbrie.StretchedStatement
import imbrie.LLAVacuous

/-!
# The master frame hypothesis (Theorem M, form (2.3))

`MasterFrame P` is the open hypothesis in the form of equation (2.3) of
`gemini_reduction_to_theorem_M.md`: for every `ν > 0` and `C ≥ 1` there are constants
(`γ₀, ζ, C₀, c₀, K_w`, all before `γ`, `o`, `L`) such that for small coupling satisfying `LLA`,
every box carries an exact eigenframe `V ω` and a radius `R ω i` with

* the dressed spin `τ_i^a` is within `2 K_w (2R+1) e^{-(r-R)}` of local in the ball of radius
  `r ≥ R` (almost surely), and
* the radius has the stretched-logarithmic tail `C₀ exp(-c₀ log(e+m)^ζ)` with `ζ > 2`.

The rate `μ_w = 1` is fixed. It is **not proved** here; see `MasterEndgame.lean` for what
it implies. `clauses_at_zero` shows the conclusion is satisfiable (at `γ = 0`).
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Master

def MasterFrame (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ γ₀ ζ C₀ c₀ Kw : ℝ,
    0 < γ₀ ∧ 2 < ζ ∧ 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ Kw ∧
    ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ → LLA P γ ν C → ∀ (o : ℤ) (L : ℕ),
      ∃ (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
        (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam γ ω o L)).IsDiag) ∧
        (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))) ∧
        (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ)))

/-- The three conclusion clauses are satisfiable: the diagonal box at zero coupling, with the
identity frame and radius zero, satisfies them for every admissible choice of constants. -/
theorem clauses_at_zero (P : DisorderLaw) (ζ C₀ c₀ Kw : ℝ) (hKw : 1 ≤ Kw)
    (o : ℤ) (L : ℕ) :
    ∃ (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
        (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam 0 ω o L)).IsDiag) ∧
        (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))) ∧
        (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ))) := by
  refine ⟨fun _ => 1, fun _ _ => 0, ?_, ?_, ?_⟩
  · intro ω
    have : Imbrie.inEigenbasis ((fun _ => (1 : unitaryGroup (Config L) ℂ)) ω) (bareDiagonal ω o L)
        = bareDiagonal ω o L := by simp [Imbrie.inEigenbasis]
    rw [boxHam_zero, this]
    exact Matrix.isDiag_diagonal _
  · refine Filter.Eventually.of_forall fun ω i a r _ => ?_
    rw [tail_one]
    positivity
  · intro i m
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    intro ω hω
    simp at hω

end ImbrieModel.Master
