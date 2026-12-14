import imbrie.AstraRadiusTails
import imbrie.ext.relations.TLIOM
import imbrie.ext.wliom.Sample

/-! # Classification of the exact Imbrie frame under LLA

The log-squared weight dominates all polynomial weights. Use the inherited
comparison for the tails and the exact diagonalization for conservation.
-/

set_option autoImplicit false
noncomputable section
open MBL ImbrieModel ImbrieModel.QCurrentExact MeasureTheory

namespace AstraClasses

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}

/-- Even the original exact endpoint suffices for ensemble WLIOM. -/
def weak (w : ExactQLIOMWitness μ H) : WLIOMWitness μ H where
  α := w.α
  α_pos := w.α_pos
  U := w.U
  conserved := w.conserved
  tail_bound := w.toApproximate.toWLAIOM.tail_bound

/-- A quadratic spatial weight suffices when the probability power is three. -/
theorem transport (w : WLIOMWitness μ H) (hα : w.α = 3) :
    ∃ t : TLIOMWitness μ H, t.U = w.U ∧ t.ξ = 1 ∧ t.a = 2 ∧ t.α = 3 := by
  obtain ⟨K, bound⟩ := w.tail_bound 2
  refine ⟨⟨1, K, w.α, 2, one_pos, w.α_pos, by norm_num, by rw [hα]; norm_num,
    w.U, w.conserved, ?_⟩, rfl, rfl, rfl, hα⟩
  intro L i M hM
  simpa only [div_one, Real.rpow_two, add_comm (1 : ℝ)] using bound L i M hM

/-- The two exact ensemble witnesses use the very unitary from the radius theorem. -/
theorem same_frame {P : DisorderLaw} {γ A b : ℝ} (w : AstraRadius.Witness P γ A b)
    (hA : 0 < A) (hb : 0 < b) :
    ∃ (u : WLIOMWitness (law P) (hamiltonian γ)) (t : TLIOMWitness (law P) (hamiltonian γ)),
      u.U = w.U ∧ t.U = w.U ∧ u.α = 3 ∧ t.ξ = 1 ∧ t.a = 2 ∧ t.α = 3 := by
  obtain ⟨v, hv, _, hp⟩ := w.exact hA hb one_pos (by norm_num : (1 : ℝ) ≤ 3)
  obtain ⟨t, ht, hξ, ha, hα⟩ := transport (weak v) hp
  exact ⟨weak v, t, hv, ht.trans hv, hp, hξ, ha, hα⟩

/-- Fixed coupling in the same volume-independent small-coupling regime. -/
theorem imbrie (P : DisorderLaw) (ν C : ℝ) (hν : 0 < ν) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ → LLA P γ ν C →
      IsWLIOMLocalized (law P) (hamiltonian γ) ∧
      IsTLIOMLocalized (law P) (hamiltonian γ) ∧
      ∀ᵐ ω ∂law P, IsWLIOMLocalizedSample (fun L => hamiltonian γ L ω) := by
  obtain ⟨A, b, hA, hb, run⟩ := AstraRadius.imbrie
  obtain ⟨γ₀, hγ₀, localize⟩ := run P ν C hν
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hl
  obtain ⟨w⟩ := localize γ hγ hl
  obtain ⟨u, t, _⟩ := same_frame w hA hb
  exact ⟨⟨u⟩, ⟨t⟩, isWLIOMLocalizedSample_ae (H := hamiltonian γ) ⟨u⟩⟩

end AstraClasses
