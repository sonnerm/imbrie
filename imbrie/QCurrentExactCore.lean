import imbrie.ext.properties.QLAIOM

/-!
# Exact endpoint for the project's quasi-polynomial locality predicate

This module imports the Quasi, Exact and light-cone source chains (through `ext.properties.QLAIOM`) and keeps one exact spin frame.
It does not claim to produce the analytic RG inputs for Imbrie's model.
The definitions Config, Op, lbit, tail, quasiWeight are the original source definitions.
-/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.QCurrentExact
open MBL

/-- Exact common-frame localization with the same locality law as QLAIOMWitness.
No measurable choice of frame is asserted: bad events use outer measure, as in the source. -/
structure ExactQLIOMWitness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : (L : ℕ) → Ω → Op L) where
  κ : ℝ
  K : ℝ
  α : ℝ
  κ_pos : 0 < κ
  α_pos : 0 < α
  U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ
  diagonalizes : ∀ L, ∀ᵐ ω ∂μ,
    (Imbrie.inEigenbasis (U L ω) (H L ω)).IsDiag
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

def IsExactQLIOMLocalized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop := Nonempty (ExactQLIOMWitness μ H)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H : (L : ℕ) → Ω → Op L}

/-- Every Z bit of the common frame is exactly conserved on the same event.
This uses the original source theorem, so it also covers degenerate spectra. -/
theorem ExactQLIOMWitness.conserved (w : ExactQLIOMWitness μ H) (L : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : Fin L, Commute (H L ω) (lbit (w.U L ω) i 2) := by
  filter_upwards [w.diagonalizes L] with ω hd i
  exact Anderson.commute_lbit_of_diagonal (w.U L ω) (H L ω) hd i

/-- A zero-error approximate witness already gives the exact endpoint, with
identical frame and identical spatial/probabilistic constants. -/
def exactOfZero (w : QLAIOMWitness μ H)
    (hε : ∀ L, w.ε L = 0) : ExactQLIOMWitness μ H where
  κ := w.κ
  K := w.K
  α := w.α
  κ_pos := w.κ_pos
  α_pos := w.α_pos
  U := w.U
  diagonalizes := by
    intro L
    filter_upwards [w.approx L] with ω h
    rw [hε L] at h
    change ‖Imbrie.inEigenbasis (w.U L ω) (H L ω) - w.D L ω‖ ≤ 0 at h
    have heq : Imbrie.inEigenbasis (w.U L ω) (H L ω) = w.D L ω :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    rw [heq]
    exact w.diagonal L ω
  tail_bound := w.tail_bound

/-- Forgetting exactness gives a source QLAIOMWitness with identically zero error. -/
def ExactQLIOMWitness.toApproximate (w : ExactQLIOMWitness μ H) : QLAIOMWitness μ H where
  κ := w.κ
  K := w.K
  α := w.α
  κ_pos := w.κ_pos
  α_pos := w.α_pos
  U := w.U
  D := fun L ω => diagonal ((Imbrie.inEigenbasis (w.U L ω) (H L ω)).diag)
  diagonal := fun _ _ => isDiag_diagonal _
  ε := fun _ => 0
  ε_tendsto := tendsto_const_nhds
  approx := by
    intro L
    filter_upwards [w.diagonalizes L] with ω h
    rw [h.diagonal_diag, sub_self]
    simp [opNorm]
  tail_bound := w.tail_bound

/-- The zero-error subclass of the approximate predicate is precisely the exact
common-frame predicate. Approximation merely tending to zero is not used here. -/
theorem exact_iff_zero_error [IsProbabilityMeasure μ] :
    IsExactQLIOMLocalized μ H ↔ ∃ w : QLAIOMWitness μ H, ∀ L, w.ε L = 0 := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.toApproximate, fun _ => rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨exactOfZero w hw⟩

/-- A summable mean majorant over every Pauli direction and radius yields the
whole-frame exact endpoint. This is an interface for a future RG numerator
bound, not a claim that this majorant is available for Imbrie's model. -/
theorem exact_of_summable_majorant [IsProbabilityMeasure μ]
    (U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ) {κ K : ℝ} (hκ : 0 < κ)
    (diagonalizes : ∀ L, ∀ᵐ ω ∂μ,
      (Imbrie.inEigenbasis (U L ω) (H L ω)).IsDiag)
    (majorant : (L : ℕ) → Fin L → Fin 3 × ℕ → Ω → ℝ≥0∞)
    (dominates : ∀ L (i : Fin L) p ω,
      ENNReal.ofReal (quasiWeight κ p.2 * tail (U L ω) i p.1 p.2) ≤ majorant L i p ω)
    (meas : ∀ L (i : Fin L) p, Measurable (majorant L i p))
    (mean : ∀ L (i : Fin L),
      (∑' p, ∫⁻ ω, majorant L i p ω ∂μ) ≤ ENNReal.ofReal K) :
    IsExactQLIOMLocalized μ H := by
  refine ⟨{ κ := κ, K := K, α := 1, κ_pos := hκ, α_pos := zero_lt_one,
            U := U, diagonalizes := diagonalizes, tail_bound := ?_ }⟩
  intro L i M hM
  let f := majorant L i
  have hf (p) : Measurable (f p) := meas L i p
  have hsum : Measurable (fun ω => ∑' p, f p ω) := by fun_prop
  calc
    _ ≤ μ {ω | ENNReal.ofReal M ≤ ∑' p, f p ω} := by
      apply measure_mono
      rintro ω ⟨a, r, h⟩
      exact ((ENNReal.ofReal_le_ofReal h.le).trans (dominates L i (a,r) ω)).trans
        (ENNReal.le_tsum (f := fun p => f p ω) (a, r))
    _ ≤ (∫⁻ ω, ∑' p, f p ω ∂μ) / ENNReal.ofReal M :=
      meas_ge_le_lintegral_div hsum.aemeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hM) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K / ENNReal.ofReal M := by
      rw [lintegral_tsum fun p => (hf p).aemeasurable]
      gcongr
      exact mean L i
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos hM, Real.rpow_neg_one, div_eq_mul_inv]

end ImbrieModel.QCurrentExact
