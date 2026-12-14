/-
Operator-growth definitions of many-body localization: a logarithmic light cone.

* `MBL.IsGrowthLocalized`         ensemble;
* `MBL.IsGrowthLocalizedSample`   single sequence of Hamiltonians.

Informal statement of the ensemble predicate. Let `σ^a_i(t) = e^{itH} σ^a_i e^{-itH}` be
the Heisenberg evolution of a physical Pauli operator under the random Hamiltonian
`H_L(ω)` on a chain of `L` spins-1/2. There are constants `ξ, α > 0`, `K` and `q`
(independent of `L`) such that

    sup_L sup_i P(C_i > M) ≤ K * M^(-α),
    C_i = max_a sup_r sup_t e^{r/ξ} (1 + |t|)^(-q) ‖σ^a_i(t) - Π_{i,r} σ^a_i(t)‖.

So the weight of `σ^a_i(t)` beyond distance `r` is at most `C_i (1 + |t|)^q e^{-r/ξ}`, at
all times: the operator reaches distance `r` no earlier than `t ~ e^{r/(qξ)}`. For `q = 0`
this is a zero-velocity Lieb–Robinson bound (no spreading at all, as in an Anderson
insulator); `q = 1` is the dephasing light cone of an l-bit Hamiltonian with exponentially
decaying couplings. A ballistic, diffusive or Griffiths (`r ~ t^{1/z}`) front violates the
bound for every `q`, because the constants do not depend on `L`.

Unlike the LIOM predicates of `Definitions.lean`, nothing is quantified existentially
except the constants: there is no dressing unitary to choose, and the predicate is
sensitive to the spatial locality of `H` (see `properties/light_cone/Basic.lean`).
-/
import imbrie.ext.Definitions

open MeasureTheory Matrix

noncomputable section

namespace MBL

/-- Heisenberg evolution `A(t) = e^{itH} A e^{-itH}`. -/
def evolve {L : ℕ} (H : Op L) (t : ℝ) (A : Op L) : Op L :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
    NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)

/-- Weight of `σ^a_i(t)` beyond distance `r` from `i`. -/
def spread {L : ℕ} (H : Op L) (i : Fin L) (a : Fin 3) (t : ℝ) (r : ℕ) : ℝ :=
  opNorm (evolve H t (siteOp i (pauli a)) -
    localize (ball i r) (evolve H t (siteOp i (pauli a))))

/-- Data witnessing a logarithmic light cone for the ensemble `H`.

* `C_i > M` is expressed as `∃ a r t, M * (1 + |t|)^q < e^{r/ξ} * spread`, which avoids
  taking a supremum in `ℝ`.
* No measurability of `ω ↦ H L ω` is assumed: `μ` is applied to an arbitrary set, i.e.
  the bound is on the outer measure of the bad event.
* `H L ω` is not required to be Hermitian. -/
structure GrowthWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- spatial decay length of the operator front -/
  ξ : ℝ
  /-- prefactor of the tail bound -/
  K : ℝ
  /-- tail exponent: `P(C_i > M) ≤ K * M^(-α)` -/
  α : ℝ
  /-- time exponent: the front reaches distance `r` at `t ~ e^{r/(qξ)}` -/
  q : ℕ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  /-- power-law tail of the light-cone constant, uniform in `L` and `i` -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ) (t : ℝ),
        M * (1 + |t|) ^ q < Real.exp ((r : ℝ) / ξ) * spread (H L ω) i a t r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Localization of an ensemble in the sense of operator growth. -/
def IsGrowthLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (GrowthWitness μ H)

/-- Data witnessing a logarithmic light cone for a single sequence `H L` of Hamiltonians.
As in `LIOMSampleWitness`, the light-cone constant may grow polynomially with the length
of the chain, `C_i ≤ K * L^p` for all sites `i` of the chain of length `L`. -/
structure GrowthSampleWitness (H : (L : ℕ) → Op L) where
  /-- spatial decay length of the operator front -/
  ξ : ℝ
  /-- prefactor of the polynomial bound -/
  K : ℝ
  /-- exponent of the polynomial bound: `C_i ≤ K * L^p` -/
  p : ℕ
  /-- time exponent -/
  q : ℕ
  ξ_pos : 0 < ξ
  /-- polynomial bound on the light-cone constant, for all sites and times at once -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ) (t : ℝ),
    Real.exp ((r : ℝ) / ξ) * spread (H L) i a t r ≤ K * (L : ℝ) ^ p * (1 + |t|) ^ q

/-- Single-sample version of `IsGrowthLocalized`. -/
def IsGrowthLocalizedSample (H : (L : ℕ) → Op L) : Prop :=
  Nonempty (GrowthSampleWitness H)

/-! ### Stretched light cones

The same definitions with a stretched exponential `e^{(r/ξ)^β}`, `0 < β ≤ 1`, in place of
`e^{r/ξ}`: the front reaches distance `r` no earlier than `t ~ e^{(r/ξ)^β / q}`, that is
`r ~ ξ (q log t)^{1/β}`. For `β = 1` they are the definitions above. This is the light
cone of pseudo-local integrals of motion (`IsPLIOMLocalized`). -/

/-- Data witnessing a stretched light cone for the ensemble `H`: as `GrowthWitness`, with
`C_i = max_a sup_r sup_t e^{(r/ξ)^β} (1 + |t|)^(-q) ‖σ^a_i(t) - Π_{i,r} σ^a_i(t)‖`. -/
structure StretchedGrowthWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- spatial decay length of the operator front -/
  ξ : ℝ
  /-- prefactor of the tail bound -/
  K : ℝ
  /-- tail exponent: `P(C_i > M) ≤ K * M^(-α)` -/
  α : ℝ
  /-- stretching exponent -/
  β : ℝ
  /-- time exponent -/
  q : ℕ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  β_pos : 0 < β
  β_le_one : β ≤ 1
  /-- power-law tail of the light-cone constant, uniform in `L` and `i` -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ) (t : ℝ),
        M * (1 + |t|) ^ q < Real.exp (((r : ℝ) / ξ) ^ β) * spread (H L ω) i a t r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

/-- Localization of an ensemble in the sense of operator growth, with a stretched
light cone. -/
def IsStretchedGrowthLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (StretchedGrowthWitness μ H)

/-- Data witnessing a stretched light cone for a single sequence `H L` of Hamiltonians:
as `GrowthSampleWitness`, with a stretched exponential. -/
structure StretchedGrowthSampleWitness (H : (L : ℕ) → Op L) where
  /-- spatial decay length of the operator front -/
  ξ : ℝ
  /-- prefactor of the polynomial bound -/
  K : ℝ
  /-- exponent of the polynomial bound: `C_i ≤ K * L^p` -/
  p : ℕ
  /-- stretching exponent -/
  β : ℝ
  /-- time exponent -/
  q : ℕ
  ξ_pos : 0 < ξ
  β_pos : 0 < β
  β_le_one : β ≤ 1
  /-- polynomial bound on the light-cone constant, for all sites and times at once -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ) (t : ℝ),
    Real.exp (((r : ℝ) / ξ) ^ β) * spread (H L) i a t r ≤ K * (L : ℝ) ^ p * (1 + |t|) ^ q

/-- Single-sample version of `IsStretchedGrowthLocalized`. -/
def IsStretchedGrowthLocalizedSample (H : (L : ℕ) → Op L) : Prop :=
  Nonempty (StretchedGrowthSampleWitness H)

/-- A local Hamiltonian: `H` is Hermitian and a sum of terms `h k`, one for each site,
with `h k` supported in the ball of radius `R₀` about `k` and of norm at most `J`. The
terms themselves need not be Hermitian. -/
def IsLocalHam {L : ℕ} (H : Op L) (J : ℝ) (R₀ : ℕ) : Prop :=
  H.IsHermitian ∧ ∃ h : Fin L → Op L, H = ∑ k, h k ∧
    ∀ k, localize (ball k R₀) (h k) = h k ∧ opNorm (h k) ≤ J

end MBL
