import imbrie.MasterEndgame

/-!
# The master frame hypothesis with constants chosen after the coupling

`MasterFrameAt P` is the same as `MasterFrame P`, except that only `γ₀` is chosen before the
coupling `γ`; the constants `ζ, C₀, c₀, K_w` are chosen after `γ` and `LLA`, but before the
origin `o` and the length `L`. `MasterFrameAt₀` asks for the clauses at origin `o = 0` only.
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Master

/-- Open hypothesis, weaker than `MasterFrame`: only `γ₀` is uniform in the coupling, while
`ζ, C₀, c₀, K_w` may depend on `γ` (and on the `LLA` data). It is sufficient for `QAStatement`
and `WAStatement`, but not for `StretchedStatement`, which fixes its constants before `γ`. -/
def MasterFrameAt (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ → LLA P γ ν C →
      ∃ ζ C₀ c₀ Kw : ℝ, 2 < ζ ∧ 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ Kw ∧
        ∀ (o : ℤ) (L : ℕ),
      ∃ (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
        (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam γ ω o L)).IsDiag) ∧
        (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))) ∧
        (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ)))

/-- As `MasterFrameAt`, with the clauses required only at origin `o = 0`. -/
def MasterFrameAt₀ (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ → LLA P γ ν C →
      ∃ ζ C₀ c₀ Kw : ℝ, 2 < ζ ∧ 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ Kw ∧
        ∀ (L : ℕ),
      ∃ (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
        (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam γ ω 0 L)).IsDiag) ∧
        (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))) ∧
        (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ)))

theorem masterFrameAt_of_masterFrame {P : DisorderLaw} (h : MasterFrame P) : MasterFrameAt P := by
  intro ν C hν hC
  obtain ⟨γ₀, ζ, C₀, c₀, Kw, hγ₀, hζ, hC₀, hc₀, hKw, run⟩ := h ν C hν hC
  exact ⟨γ₀, hγ₀, fun γ hγ hγlt lla =>
    ⟨ζ, C₀, c₀, Kw, hζ, hC₀, hc₀, hKw, run γ hγ hγlt lla⟩⟩

theorem masterFrameAt₀_of_masterFrameAt {P : DisorderLaw} (h : MasterFrameAt P) :
    MasterFrameAt₀ P := by
  intro ν C hν hC
  obtain ⟨γ₀, hγ₀, run⟩ := h ν C hν hC
  refine ⟨γ₀, hγ₀, fun γ hγ hγlt lla => ?_⟩
  obtain ⟨ζ, C₀, c₀, Kw, hζ, hC₀, hc₀, hKw, run'⟩ := run γ hγ hγlt lla
  exact ⟨ζ, C₀, c₀, Kw, hζ, hC₀, hc₀, hKw, fun L => run' 0 L⟩

theorem qaStatement_of_masterFrameAt₀ {P : DisorderLaw} (h : MasterFrameAt₀ P) :
    QAStatement P := by
  intro ν C hν
  by_cases hC : C ≤ 0
  · exact ⟨1, one_pos, fun γ _ lla => (LLAVacuous.not_LLA_of_nonpos hC lla).elim⟩
  · rw [not_le] at hC
    obtain ⟨γ₀, hγ₀, run⟩ := h ν (max C 1) hν (le_max_right _ _)
    refine ⟨γ₀ / 2, by positivity, ?_⟩
    intro γ hγ lla
    by_cases hz : γ = 0
    · subst hz
      exact isQLAIOMLocalized_zero P
    · have hγpos : 0 < |γ| := abs_pos.2 hz
      have hγlt : |γ| < γ₀ := by linarith
      have lla' : LLA P γ ν (max C 1) := LLA.mono_C hC (le_max_left _ _) lla
      obtain ⟨ζ, C₀, c₀, Kw, hζ, hC₀, hc₀, hKw, run'⟩ := run γ hγpos hγlt lla'
      obtain ⟨K, hK, tails⟩ := quasi_tail_law (κ := 1) hζ hC₀ hc₀ (by linarith) one_pos
      have step := run'
      choose V R diag hae hlaw using step
      refine ⟨{ κ := 1, K := K, α := 1, κ_pos := one_pos, α_pos := one_pos,
                U := fun L => V L,
                D := fun L ω => Imbrie.inEigenbasis (V L ω) (hamiltonian γ L ω),
                diagonal := fun L ω => diag L ω,
                ε := fun _ => 0, ε_tendsto := tendsto_const_nhds,
                approx := ?_, tail_bound := ?_ }⟩
      · intro L
        exact Filter.Eventually.of_forall fun ω => by simp [opNorm]
      · intro L i M hM
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact tails P L (V L) (R L) (hae L) (hlaw L) i M hM

theorem qaStatement_of_masterFrameAt {P : DisorderLaw} (h : MasterFrameAt P) : QAStatement P :=
  qaStatement_of_masterFrameAt₀ (masterFrameAt₀_of_masterFrameAt h)

theorem waStatement_of_masterFrameAt {P : DisorderLaw} (h : MasterFrameAt P) : WAStatement P :=
  waStatement_of_qaStatement (qaStatement_of_masterFrameAt h)

end ImbrieModel.Master
