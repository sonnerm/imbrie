/-
LIOM definitions of many-body localization. The localization predicates are

* `MBL.IsLIOMLocalized`         ensemble, exponential tails `e^{-r/ξ}`;
* `MBL.IsLIOMLocalizedSample`   single sequence of Hamiltonians, exponential tails;
* `MBL.lmLIOM`                  ensemble, exponential tails with all positive logarithmic moments;
* `MBL.IsPLIOMLocalized`        ensemble, stretched-exponential tails `e^{-(r/ξ)^β}`;
* `MBL.IsPLIOMLocalizedSample`  single sequence, stretched-exponential tails `e^{-(r/ξ)^β}`;
* `MBL.IsALIOMLocalized`        ensemble, stretched-exponential tails at every `0 < β < 1`.

All require exact conservation of the l-bits.
Implications between the predicates are in `relations/`.

Informal statement of the ensemble predicate. For a random Hamiltonian `H_L(ω)` on a
chain of `L` spins-1/2 there are constants `ξ, α > 0`, `K` (independent of `L`) and
unitaries `U_L(ω)` such that, with `τ^a_i = U† σ^a_i U`:

* conservation:  `[H_L, τ^z_i] = 0` for all sites `i` (a.s.);
* tails:         `sup_L sup_i P(C_i > M) ≤ K * M^(-α)`, where
                 `C_i = max_a sup_r e^{r/ξ} ‖τ^a_i - Π_{i,r} τ^a_i‖`.

For `MBL.lmLIOM` the spatial decay remains exponential, and a measurable nonnegative
cap `C_i` satisfies `sup_L sup_i E[(log(e+C_i))^p] ≤ K_p` for every real `p > 0`.
The same unitary and site cap control all three Pauli axes and all radii.

Conservation is exact diagonalisation: `U H U†` is diagonal iff `H` commutes with
all `τ^z_i`.
-/
import Mathlib

open MeasureTheory Matrix

noncomputable section

namespace MBL

/-- Spin configurations of a chain of `L` sites. -/
abbrev Config (L : ℕ) := Fin L → Fin 2

/-- Operators on `(ℂ²)^{⊗L}`, as matrices in the computational basis. -/
abbrev Op (L : ℕ) := Matrix (Config L) (Config L) ℂ

/-- Pauli matrices `σ^x, σ^y, σ^z`, indexed by `0, 1, 2`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The single-site operator `A` acting on site `i`, identity elsewhere. -/
def siteOp {L : ℕ} (i : Fin L) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op L :=
  Matrix.of fun s t => if ∀ j, j ≠ i → s j = t j then A (s i) (t i) else 0

/-- Sites within distance `r` of `i` (open chain). -/
def ball {L : ℕ} (i : Fin L) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun j => (i : ℕ) ≤ (j : ℕ) + r ∧ (j : ℕ) ≤ (i : ℕ) + r

/-- The configuration equal to `s` on `S` and to `w` off `S`. -/
def splice {L : ℕ} (S : Finset (Fin L)) (s w : Config L) : Config L :=
  fun j => if j ∈ S then s j else w j

/-- `Π_S`: normalised partial trace over the complement of `S`, tensored with
the identity there. The sum runs over all of `Config L`; each configuration of
the complement is counted `2^|S|` times, hence the normalisation `2^(-L)`. -/
def localize {L : ℕ} (S : Finset (Fin L)) (A : Op L) : Op L :=
  Matrix.of fun s t =>
    if ∀ j, j ∉ S → s j = t j then
      (2 : ℂ)⁻¹ ^ L * ∑ w : Config L, A (splice S s w) (splice S t w)
    else 0

/-- Operator (spectral) norm, via the action on `EuclideanSpace`. -/
def opNorm {L : ℕ} (A : Op L) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) A‖

/-- Dressed Pauli operator `τ^a_i = U† σ^a_i U`. For `a = 2` this is the l-bit. -/
def lbit {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) (a : Fin 3) : Op L :=
  star (U : Op L) * siteOp i (pauli a) * (U : Op L)

/-- Weight of `τ^a_i` beyond distance `r` from `i`. -/
def tail {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) (a : Fin 3) (r : ℕ) : ℝ :=
  opNorm (lbit U i a - localize (ball i r) (lbit U i a))

/-- Data witnessing LIOM localization of the ensemble `H`.

* `C_i > M` is expressed as `∃ a r, M < e^{r/ξ} * tail`, which avoids taking
  a supremum in `ℝ`.
* No measurability of `ω ↦ U L ω` is assumed: `μ` is applied to an arbitrary
  set, i.e. the bound is on the outer measure of the bad event.
* Only the forward dressing `U† σ U` is constrained, not `U σ U†`. -/
structure LIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- localization length -/
  ξ : ℝ
  /-- prefactor of the tail bound -/
  K : ℝ
  /-- tail exponent: `P(C_i > M) ≤ K * M^(-α)` -/
  α : ℝ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  /-- the dressing unitaries -/
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L, Commute (H L ω) (lbit (U L ω) i 2)
  /-- power-law tail of the localization constant, uniform in `L` and `i` -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < Real.exp ((r : ℝ) / ξ) * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- LIOM localization of an ensemble. -/
def IsLIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (LIOMWitness μ H)

/-- Data witnessing LIOM localization of a single sequence `H L` of
Hamiltonians. There is no probability space.

The localization constant `C_i = max_a sup_r e^{r/ξ} * tail` is not required
to be bounded: it may grow polynomially with the length of the chain,
`C_i ≤ K * L^p` for all sites `i` of the chain of length `L`. A bounded
constant would exclude typical disordered samples, in which a chain of length
`L` contains nearly clean stretches of length of order `log L`. -/
structure LIOMSampleWitness (H : (L : ℕ) → Op L) where
  /-- localization length -/
  ξ : ℝ
  /-- prefactor of the polynomial bound -/
  K : ℝ
  /-- exponent of the polynomial bound: `C_i ≤ K * L^p` -/
  p : ℕ
  ξ_pos : 0 < ξ
  /-- the dressing unitaries -/
  U : (L : ℕ) → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ (L : ℕ) (i : Fin L), Commute (H L) (lbit (U L) i 2)
  /-- polynomial bound on the localization constant, for all sites at once -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
    Real.exp ((r : ℝ) / ξ) * tail (U L) i a r ≤ K * (L : ℝ) ^ p

/-- Single-sample version of `IsLIOMLocalized`. -/
def IsLIOMLocalizedSample (H : (L : ℕ) → Op L) : Prop :=
  Nonempty (LIOMSampleWitness H)

/-! ### Pseudo-local integrals of motion

The same definitions with a stretched exponential `e^{(r/ξ)^β}`, `0 < β ≤ 1`, in
place of `e^{r/ξ}`. For `β = 1` they are the definitions above. -/

/-- Data witnessing localization by pseudo-local integrals of motion (PLIOM)
of the ensemble `H`: as `LIOMWitness`, with
`C_i = max_a sup_r e^{(r/ξ)^β} ‖τ^a_i - Π_{i,r} τ^a_i‖`. -/
structure PLIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- localization length -/
  ξ : ℝ
  /-- prefactor of the tail bound -/
  K : ℝ
  /-- tail exponent: `P(C_i > M) ≤ K * M^(-α)` -/
  α : ℝ
  /-- stretching exponent -/
  β : ℝ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  β_pos : 0 < β
  β_le_one : β ≤ 1
  /-- the dressing unitaries -/
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L, Commute (H L ω) (lbit (U L ω) i 2)
  /-- power-law tail of the localization constant, uniform in `L` and `i` -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < Real.exp (((r : ℝ) / ξ) ^ β) * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

/-- Ensemble PLIOM localization with stretching exponent `β`. -/
def IsPLIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) (β : ℝ) : Prop :=
  ∃ w : PLIOMWitness μ H, w.β = β

/-- Almost-exponential ensemble localization. Each stretching exponent may have its own witness. -/
def IsALIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ] (H : (L : ℕ) → Ω → Op L) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → IsPLIOMLocalized μ H β

/-- Data witnessing PLIOM localization of a single sequence `H L` of
Hamiltonians: as `LIOMSampleWitness`, with a stretched exponential. -/
structure PLIOMSampleWitness (H : (L : ℕ) → Op L) where
  /-- localization length -/
  ξ : ℝ
  /-- prefactor of the polynomial bound -/
  K : ℝ
  /-- exponent of the polynomial bound: `C_i ≤ K * L^p` -/
  p : ℕ
  /-- stretching exponent -/
  β : ℝ
  ξ_pos : 0 < ξ
  β_pos : 0 < β
  β_le_one : β ≤ 1
  /-- the dressing unitaries -/
  U : (L : ℕ) → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ (L : ℕ) (i : Fin L), Commute (H L) (lbit (U L) i 2)
  /-- polynomial bound on the localization constant, for all sites at once -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
    Real.exp (((r : ℝ) / ξ) ^ β) * tail (U L) i a r ≤ K * (L : ℝ) ^ p

/-- Single-sample PLIOM localization with stretching exponent `β`. -/
def IsPLIOMLocalizedSample (H : (L : ℕ) → Op L) (β : ℝ) : Prop :=
  ∃ w : PLIOMSampleWitness H, w.β = β

/-! ### Exponential LIOMs with logarithmic moments -/

/-- The nonnegative logarithmic cap. On nonnegative caps it is log(e+C). -/
def logCap (x : ℝ) : ℝ := Real.log (Real.exp 1 + max 0 x)

/-- Exact exponential LIOM localization with all positive logarithmic moments.
One common unitary dresses every site and every Pauli axis. One measurable
cap per site controls every axis and every radius. The frame itself need not
be measurable: exceptional events are interpreted with the measure's outer
measure, exactly as in the original LIOMWitness. The caps are measurable, so
the moment inequalities are ordinary integrals, not conditional laws.

The site requirements for an empty chain are vacuous because Fin 0 is empty. A single
localization length and momentBound work for every chain length and site.
Neither a cap uniform over all lengths on each sample nor a polynomial tail
for the cap itself is included. Exact conservation is for the dressed Z's.
-/
structure LmLIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  ξ : ℝ
  ξ_pos : 0 < ξ
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  cap : (L : ℕ) → Fin L → Ω → ℝ
  cap_nonneg : ∀ L i ω, 0 ≤ cap L i ω
  cap_measurable : ∀ L i, Measurable (cap L i)
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L,
    Commute (H L ω) (lbit (U L ω) i 2)
  spatial : ∀ L, ∀ᵐ ω ∂μ, ∀ (i : Fin L) (a : Fin 3) (r : ℕ),
    Real.exp ((r : ℝ) / ξ) * tail (U L ω) i a r ≤ cap L i ω
  momentBound : ℝ → ℝ
  momentBound_nonneg : ∀ p : ℝ, 0 < p → 0 ≤ momentBound p
  log_integrable : ∀ (L : ℕ) (i : Fin L) (p : ℝ), 0 < p →
    Integrable (fun ω => logCap (cap L i ω) ^ p) μ
  log_moment : ∀ (L : ℕ) (i : Fin L) (p : ℝ), 0 < p →
    (∫ ω, logCap (cap L i ω) ^ p ∂μ) ≤ momentBound p

/-- Finite-ensemble lmLIOM localization, on the original Definitions.lean API. -/
def IsLmLIOMLocalized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (LmLIOMWitness μ H)

/-- Short requested name for IsLmLIOMLocalized; literally the same predicate. -/
abbrev lmLIOM {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  IsLmLIOMLocalized μ H

end MBL
