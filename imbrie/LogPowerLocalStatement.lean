import imbrie.Quasi

/-! # Common spatial constants at every fixed logarithmic accuracy power -/
noncomputable section
open MBL MeasureTheory
open scoped ENNReal
namespace ImbrieModel

/-- One physical frame satisfies all three bounds at error density ε. -/
def LocalFrameAt (P : DisorderLaw) (κ K γ ε : ℝ) (o : ℤ) (L : ℕ) : Prop :=
  ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
    (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
      opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤ (L:ℝ)*ε) ∧
    ∀ (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | M*ε < opNorm (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L)} ≤
        ENNReal.ofReal (K/M) ∧
      law P {ω | ∃ a r, M < quasiWeight κ r*tail (U ω) i a r} ≤ ENNReal.ofReal (K/M)

/-- Fable §31.1. The spatial constants precede the epoch count.
The accuracy coefficient and the small-coupling threshold may depend on it. -/
def LogPowerLocalStatement (P : DisorderLaw) : Prop :=
  ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ k : ℕ,
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧ ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) →
      ∀ (o : ℤ) (L : ℕ), LocalFrameAt P κ K γ (Real.exp (-c*t^(k+2))) o L

theorem LogPowerLocalStatement.toLogCubedLocalStatement {P : DisorderLaw} (h : LogPowerLocalStatement P) :
    LogCubedLocalStatement P := by
  obtain ⟨κ,K,hκ,hK,powers⟩ := h
  obtain ⟨c,T,hc,hT,frames⟩ := powers 1
  exact ⟨c,κ,K,T,hc,hκ,hK,hT,frames⟩

end ImbrieModel
