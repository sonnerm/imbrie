/-
The single-sample version of WLIOM.

* `MBL.WLIOMSampleWitness`, `MBL.IsWLIOMLocalizedSample`: the definition.
* `MBL.isWLIOMLocalizedSample_ae`: ensemble WLIOM localization implies sample WLIOM
  localization almost surely.

Informal statement. There are unitaries `U_L` and one exponent `p` such that, with
`τ^a_i = U† σ^a_i U`:

* conservation:  `[H_L, τ^z_i] = 0` for all sites `i`;
* tails:         for every power `k` there is `K_k` with
                 `(r + 1)^k ‖τ^a_i - Π_{i,r} τ^a_i‖ ≤ K_k * L^p` for all `L`, `i`, `a`, `r`.

The exponent `p` is the same for every power, as the probability exponent `α` of the ensemble
is: the almost-sure bound comes with `p = ⌈3/α⌉`. If `p` could depend on `k` the predicate
would hold for every chain, with `p = k`: a tail is at most `2` and vanishes for `r ≥ L`.
-/
import imbrie.ext.wliom.Definition

open MeasureTheory

noncomputable section

namespace MBL

/-- Data witnessing WLIOM localization of a single sequence `H L` of Hamiltonians: as
`PLIOMSampleWitness`, with the polynomial weights `(r + 1)^k` for every `k` in place of
`e^{(r/ξ)^β}`. One dressing and one exponent `p` serve every power; only the prefactor
depends on `k`. -/
structure WLIOMSampleWitness (H : (L : ℕ) → Op L) where
  /-- exponent of the polynomial bound, the same for every power: `C^k_i ≤ K_k * L^p` -/
  p : ℕ
  /-- the dressing unitaries -/
  U : (L : ℕ) → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ (L : ℕ) (i : Fin L), Commute (H L) (lbit (U L) i 2)
  /-- polynomial bound on the localization constant at every polynomial weight, for all
  sites at once -/
  tail_bound : ∀ k : ℕ, ∃ K : ℝ, ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
    ((r : ℝ) + 1) ^ k * tail (U L) i a r ≤ K * (L : ℝ) ^ p

/-- Single-sample version of `IsWLIOMLocalized`. -/
def IsWLIOMLocalizedSample (H : (L : ℕ) → Op L) : Prop :=
  Nonempty (WLIOMSampleWitness H)

/-! ### Ensemble implies sample, almost surely -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Ensemble WLIOM localization implies sample WLIOM localization almost surely.** The
Borel–Cantelli step costs the factor `L^p` with `p = ⌈3/α⌉`, the same for every power because
the probability exponent `α` is. -/
theorem isWLIOMLocalizedSample_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsWLIOMLocalized μ H) :
    ∀ᵐ ω ∂μ, IsWLIOMLocalizedSample fun L => H L ω := by
  obtain ⟨w⟩ := h
  have htail : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ K' : ℝ, ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
      ((r : ℝ) + 1) ^ k * tail (w.U L ω) i a r ≤ K' * (L : ℝ) ^ ⌈3 / w.α⌉₊ := fun k => by
    obtain ⟨K, hK⟩ := w.tail_bound k
    exact ae_tail_bound w.U (fun r => ((r : ℝ) + 1) ^ k) (fun _ => by positivity) w.α_pos hK
  filter_upwards [ae_all_iff.mpr w.conserved, ae_all_iff.mpr htail] with ω hc ht
  exact ⟨{ p := ⌈3 / w.α⌉₊, U := fun L => w.U L ω, conserved := hc, tail_bound := ht }⟩

end MBL
