import imbrie.LargeVolumeDepth

/-! # Finite-volume conservation up to the cutoff of the geometric schedule -/
noncomputable section
open MBL MeasureTheory
open scoped ENNReal
namespace ImbrieModel
open Multiscale.LogPower

/-- Fable §32.2. One small-coupling threshold works for all boxes up to
`cheapCutoff t` at that coupling. All three conclusions use the same frame. -/
def LargeVolumeStatement (P : DisorderLaw) : Prop :=
  ∃ κ K T : ℝ, 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      1 ≤ L → (L:ℝ) ≤ cheapCutoff t →
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L)-D) ≤ 1/(L:ℝ)) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | M/(L:ℝ)^2 < opNorm
            (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L)} ≤
              ENNReal.ofReal (K/M) ∧
          law P {ω | ∃ a r, M < quasiWeight κ r*tail (U ω) i a r} ≤ ENNReal.ofReal (K/M)

namespace Multiscale.LogPower
open LogCubedEpochRates

/-- Even a small box may stop as soon as the current mass exponent buys
its requested error density. The terminal index witnesses existence. -/
def firstVolumeEpoch (t : ℝ) (L : ℕ) (fits : (L:ℝ) ≤ cheapCutoff t) : ℕ :=
  Nat.find (show ∃ k : ℕ, (L:ℝ) ≤ Real.exp (exponent k t/2) from ⟨cheapDepth t,fits⟩)

theorem firstVolumeEpoch_spec {t : ℝ} {L : ℕ} (fits : (L:ℝ) ≤ cheapCutoff t) :
    firstVolumeEpoch t L fits ≤ cheapDepth t ∧
    (L:ℝ) ≤ Real.exp (exponent (firstVolumeEpoch t L fits) t/2) ∧
    ∀ j < firstVolumeEpoch t L fits, Real.exp (exponent j t/2) < (L:ℝ) := by
  let witness : ∃ k : ℕ, (L:ℝ) ≤ Real.exp (exponent k t/2) := ⟨cheapDepth t,fits⟩
  exact ⟨Nat.find_min' witness fits,Nat.find_spec witness,fun _ hj => lt_of_not_ge (Nat.find_min witness hj)⟩

theorem volume_error {A : ℝ} {L : ℕ} (positive : 1 ≤ L) (fits : (L:ℝ) ≤ Real.exp (A/2)) :
    (L:ℝ)*Real.exp (-A) ≤ 1/(L:ℝ) ∧ Real.exp (-A) ≤ 1/(L:ℝ)^2 := by
  have pos : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have price := pow_le_pow_left₀ pos.le fits 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at price
  have small : Real.exp (-A)*(L:ℝ)^2 ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left price (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  refine ⟨(le_div_iff₀ pos).mpr ?_,(le_div_iff₀ (sq_pos_of_pos pos)).mpr small⟩
  nlinarith only [small]

end Multiscale.LogPower
end ImbrieModel
