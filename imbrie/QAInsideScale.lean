import imbrie.QCurrentExact

/-! # Expressing the small-coupling conclusion in disorder units -/

set_option autoImplicit false
noncomputable section

open MBL ImbrieModel ImbrieModel.QCurrentExact MeasureTheory

namespace QAInside

/-- Strength `W` multiplies the diagonal fields and Ising bonds, including
the boundary bonds. The transverse term has fixed strength `g`. -/
def disorderHamiltonian (W g : ℝ) (L : ℕ) (ω : Disorder) : Op L :=
  (W : ℂ) • bareDiagonal ω 0 L + ∑ i : Fin L, flipTerm g ω 0 i

theorem energy_units {W : ℝ} (hw : 0 < W) (g : ℝ) (L : ℕ) (ω : Disorder) :
    disorderHamiltonian W g L ω = (W : ℂ) • hamiltonian (g / W) L ω := by
  unfold disorderHamiltonian hamiltonian boxHam
  rw [smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flipTerm
  rw [smul_smul, ← Complex.ofReal_mul, ← mul_assoc, mul_div_cancel₀ _ hw.ne']

/-- Use the same frame and the same locality constants after rescaling energy. -/
theorem change_units {P : DisorderLaw} {W g : ℝ} (hw : 0 < W)
    (h : IsExactQLIOMLocalized (law P) (hamiltonian (g / W))) :
    IsExactQLIOMLocalized (law P) (disorderHamiltonian W g) := by
  obtain ⟨w⟩ := h
  refine ⟨⟨w.κ, w.K, w.α, w.κ_pos, w.α_pos, w.U, ?_, w.tail_bound⟩⟩
  intro L
  filter_upwards [w.diagonalizes L] with ω hd
  rw [energy_units hw]
  unfold Imbrie.inEigenbasis
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hd.smul (W : ℂ)

/-- The assumed physical gap bound is in the units of the original model. -/
theorem large_of_exact {P : DisorderLaw} (h : ExactQStatement P) (g ν C : ℝ) (hν : 0 < ν) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W → LLA P (g / W) ν C →
      IsExactQLIOMLocalized (law P) (disorderHamiltonian W g) := by
  obtain ⟨δ,hδ,hs⟩ := h ν C hν
  refine ⟨max 1 (|g| / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro W hW hLLA
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hW)
  apply change_units hw
  refine hs _ ?_ hLLA
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm]
  exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hW)

/-- Countably many lengths share a probability-one event. The frame may
depend on the length. Every site uses the same frame at that length. -/
theorem simultaneous {P : DisorderLaw} {H : (L : ℕ) → Disorder → Op L}
    (h : IsExactQLIOMLocalized (law P) H) :
    ∃ w : ExactQLIOMWitness (law P) H, ∀ᵐ ω ∂law P, ∀ L : ℕ,
      (Imbrie.inEigenbasis (w.U L ω) (H L ω)).IsDiag ∧
      ∀ i : Fin L, Commute (H L ω) (lbit (w.U L ω) i 2) := by
  obtain ⟨w⟩ := h
  refine ⟨w, ae_all_iff.mpr fun L => ?_⟩
  filter_upwards [w.diagonalizes L, w.conserved L] with ω hd hc
  exact ⟨hd, hc⟩

end QAInside
