import imbrie.ext.Definitions

/-!
The open Anderson chain and the general probability argument for the exact
criterion. The concrete dressing and its diagonalization are constructed
in Fock.lean and Conservation.lean.
-/
open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace Anderson

open MBL

/-- An occupied site has computational basis label 1. -/
def occupation : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Annihilation on one spin, before attaching a Jordan–Wigner string. -/
def lower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Open nearest-neighbour Anderson chain with unit hopping and site potential V. -/
def hamiltonian {Ω : Type*} (V : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω) : Op L :=
  ∑ i : Fin L, ((V i.val ω : ℂ) • siteOp i occupation +
    if h : i.val + 1 < L then
      let hop := siteOp i (star lower) * siteOp ⟨i.val + 1, h⟩ lower
      hop + star hop
    else 0)

private theorem siteZ_isDiag {L : ℕ} (i : Fin L) : (siteOp i (pauli 2)).IsDiag := by
  intro s t hst
  simp only [siteOp, Matrix.of_apply]
  split_ifs with hoff
  · have hne : s i ≠ t i := by
      intro heq
      apply hst
      funext j
      by_cases hj : j = i
      · simpa [hj] using heq
      · exact hoff j hj
    have hz : (pauli 2).IsDiag := by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> first | exact (hjk rfl).elim | rfl
    exact hz hne
  · rfl

/-- Diagonalization in the project's convention implies exact bit conservation. -/
theorem commute_lbit_of_diagonal {L : ℕ} (u : Matrix.unitaryGroup (Config L) ℂ)
    (H : Op L) (hd : ((u : Op L) * H * star (u : Op L)).IsDiag) (i : Fin L) :
    Commute H (lbit u i 2) := by
  let e := Unitary.conjStarAlgAut ℂ (Op L) u
  have hdiag : Commute (e H) (siteOp i (pauli 2)) := by
    have h := Matrix.commute_diagonal ((e H).diag) (siteOp i (pauli 2)).diag
    have he : (e H).IsDiag := hd
    rwa [he.diagonal_diag, (siteZ_isDiag i).diagonal_diag] at h
  have h := hdiag.map e.symm.toRingEquiv.toRingHom
  change Commute (e.symm (e H)) (e.symm (siteOp i (pauli 2))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-- Weighted spatial error for one Pauli component and one radius. -/
def weightedTail {L : ℕ} (ξ : ℝ) (u : Matrix.unitaryGroup (Config L) ℂ)
    (i : Fin L) (p : Fin 3 × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((p.2 : ℝ) / ξ) * tail u i p.1 p.2)

/-- A measurable majorant suffices for the outer-measure formulation of the
challenge, even when no measurability is available for the chosen unitary. -/
theorem localized_of_summable_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : (L : ℕ) → Ω → Op L)
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ)
    {ξ K : ℝ} (hξ : 0 < ξ)
    (diagonalizes : ∀ L, ∀ᵐ ω ∂μ,
      ((U L ω : Op L) * H L ω * star (U L ω : Op L)).IsDiag)
    (majorant : (L : ℕ) → Fin L → Fin 3 × ℕ → Ω → ℝ≥0∞)
    (dominates : ∀ L (i : Fin L) p ω, weightedTail ξ (U L ω) i p ≤ majorant L i p ω)
    (meas : ∀ L (i : Fin L) p, Measurable (majorant L i p))
    (mean : ∀ L (i : Fin L),
      (∑' p, ∫⁻ ω, majorant L i p ω ∂μ) ≤ ENNReal.ofReal K) :
    IsLIOMLocalized μ H := by
  refine ⟨{ ξ := ξ, K := K, α := 1, ξ_pos := hξ, α_pos := zero_lt_one, U := U,
            conserved := ?_, tail_bound := ?_ }⟩
  · intro L
    filter_upwards [diagonalizes L] with ω hω
    intro i
    exact commute_lbit_of_diagonal (U L ω) (H L ω) hω i
  · intro L i M hM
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

/-- A uniform summable bound on the means of the weighted tails yields
`IsLIOMLocalized`, with probability exponent one. -/
theorem localized_of_summable_mean_tails {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : (L : ℕ) → Ω → Op L)
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ)
    {ξ K : ℝ} (hξ : 0 < ξ)
    (diagonalizes : ∀ L, ∀ᵐ ω ∂μ,
      ((U L ω : Op L) * H L ω * star (U L ω : Op L)).IsDiag)
    (meas : ∀ L (i : Fin L) p, Measurable fun ω => weightedTail ξ (U L ω) i p)
    (mean : ∀ L (i : Fin L),
      (∑' p, ∫⁻ ω, weightedTail ξ (U L ω) i p ∂μ) ≤ ENNReal.ofReal K) :
    IsLIOMLocalized μ H :=
  localized_of_summable_majorant μ H U hξ diagonalizes
    (fun L i p ω => weightedTail ξ (U L ω) i p) (fun _ _ _ _ => le_rfl) meas mean

end Anderson

