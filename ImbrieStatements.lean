import Mathlib

/-!
# Local integrals of motion in Imbrie's spin chain

## What the theorems say

Consider a finite chain of spin-½ particles with random fields and nearest-neighbor
interactions. At zero transverse coupling, each spin's Z component is conserved.
What survives when we turn on a small transverse coupling `γ`?

Draw the fields `hᵢ`, transverse amplitudes `Γᵢ` and bonds `Jᵢ` independently
and uniformly from `[−1, 1]`. Fix level-spacing parameters `ν > 0` and `C`.
For both results we can take the same coupling threshold at every length.

    D(ν,C) = 434936 ν + 24506 log(max(C,1)) + λ + log 6
    γ₀(ν,C) = ½ min(γfixed, exp(−64800000 D(ν,C) / ν))

Section 7 defines the fixed numbers `γfixed` and `λ` (called `lambda` in Lean).
Whenever `|γ| ≤ γ₀(ν,C)` and limited level attraction (LLA) holds at this
coupling, we can dress the spins so that each dressed Z spin is exactly
conserved almost surely.

The key point is locality. For each length and disorder sample, one unitary
`U` transforms every Pauli spin `σᵃᵢ` into a dressed spin `τᵃᵢ = U† σᵃᵢ U`.
How much of this operator lies within distance `r` of site `i`? Its tail
`Tᵃᵢ(r)` is the operator norm of the error we make by averaging out the
spins beyond that distance. The two results control this error in different ways.

### lmLIOM · Exponential decay with logarithmic moments

At each site, one measurable random prefactor `Bᵢ` controls all axes and radii.

    Tᵃᵢ(r) ≤ Bᵢ exp(−r/ξ)         almost surely
    E[(log(e + Bᵢ))^p] ≤ K(p)     for every real p > 0

We can take `ξ = 2` and use the same function `K` for every eligible coupling.

### QLIOM · Quasi-polynomial decay with a probability bound

With probability one, `U H U†` is diagonal. Fix a site and allow a prefactor
`M`. The probability of exceeding it at even one axis and radius obeys

    Pr*(∃ a, r such that Tᵃᵢ(r) > M exp(−κ log²(1 + r))) ≤ K M^(−α)     for M > 0

Here `κ, α > 0`, `K ≥ 0` and `Pr*` denotes outer probability. In both results
the bounds are uniform in the chain length and site.

The statements in section 8 need only Mathlib. `ImbrieStatementsCheck.lean`
derives them from the proofs in `imbrie/`.
-/

set_option autoImplicit false
noncomputable section

namespace ImbrieStatements

open MeasureTheory Matrix
open scoped ENNReal

/-! ## 1. A chain of L spins

`Fin L` labels the sites from 0 to L − 1. A basis state specifies one of two
spin values at each site. We use 0 for spin up and 1 for spin down.
-/

abbrev Config (L : ℕ) := Fin L → Fin 2

/-- A linear operator on the chain, written in the spin configuration basis. -/
abbrev Op (L : ℕ) := Matrix (Config L) (Config L) ℂ

/-- A unitary change of basis for the whole chain. -/
abbrev SpinFrame (L : ℕ) := Matrix.unitaryGroup (Config L) ℂ

/-- The Pauli matrices in the order X, Y, Z. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0],
    !![0, -Complex.I; Complex.I, 0],
    !![1, 0; 0, -1]]

/-- Apply `A` at site `i` and the identity at all other sites. -/
def siteOp {L : ℕ} (i : Fin L) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op L :=
  Matrix.of fun s t =>
    if ∀ j, j ≠ i → s j = t j then A (s i) (t i) else 0

/-! ## 2. Uniform disorder

A sample `ω = (h, Γ, J)` consists of three sequences indexed by the integers.

* `h x` is the longitudinal field at site `x`.
* `Γ x` is the transverse amplitude at site `x`.
* `J x` couples sites `x` and `x + 1`.

Every entry in all three sequences is an independent draw from `[−1, 1]`.
We use the same sample for every box and chain length.
-/

abbrev Sequence := ℤ → ℝ
abbrev Sample := Sequence × Sequence × Sequence

/-- One uniform draw from [−1, 1]. -/
def uniformDraw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1) 1)

/-- One independent draw per site. -/
abbrev sequenceLaw : Measure Sequence :=
  Measure.infinitePi fun _ : ℤ => uniformDraw

/-- Three independent sequences, one each for `h`, `Γ` and `J`. -/
abbrev μ : Measure Sample :=
  sequenceLaw.prod (sequenceLaw.prod sequenceLaw)

/-- Probability under the uniform disorder, using outer probability for
events that may not be measurable. -/
def Pr (event : Set Sample) : ℝ := μ.real event

/-! ## 3. The Hamiltonian

In a box of length `L` starting at `o`, the Hamiltonian is

    H = ∑ₓ hₓ Zₓ  +  ∑ₓ Jₓ Zₓ Zₓ₊₁  +  γ ∑ₓ Γₓ Xₓ.

The field sums run over the L sites. The bond sum includes both boundary
bonds, with the two exterior spins fixed at +1. For example, a single spin
at the origin has Hamiltonian `(h₀ + J₋₁ + J₀) Z₀ + γ Γ₀ X₀`.
-/

/-- Z eigenvalues of spin up and spin down. -/
def spinSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- Bond 0 has a fixed left neighbor. -/
def leftSpin {L : ℕ} (s : Config L) : Fin (L + 1) → ℝ :=
  Fin.cases 1 (fun i => spinSign (s i))

/-- Bond L has a fixed right neighbor. -/
def rightSpin {L : ℕ} (s : Config L) : Fin (L + 1) → ℝ :=
  Fin.lastCases 1 (fun i => spinSign (s i))

/-- The Hamiltonian for fixed values of the three sequences. -/
def hamiltonian (h Γ J : Sequence) (γ : ℝ) (o : ℤ) (L : ℕ) : Op L :=
  let energy (s : Config L) : ℝ :=
    (∑ i : Fin L, h (o + i.val) * spinSign (s i)) +
      ∑ k : Fin (L + 1), J (o + k.val - 1) * leftSpin s k * rightSpin s k
  let flip (i : Fin L) : Op L :=
    ((γ * Γ (o + i.val) : ℝ) : ℂ) • siteOp i (pauli 0)
  diagonal (fun s => (energy s : ℂ)) + ∑ i : Fin L, flip i

/-- A family of random Hamiltonians, one for each chain length. -/
abbrev Ensemble := (L : ℕ) → Sample → Op L

/-- `chain γ o` collects the boxes starting at site `o`. -/
def chain (γ : ℝ) (o : ℤ) : Ensemble := fun L ω =>
  let (h, Γ, J) := ω
  hamiltonian h Γ J γ o L

/-! ## 4. The hypothesis of limited level attraction (LLA)

For every box of length `n`, at every integer origin `o`, the assumption is

    Pr(two energy levels are less than δ apart) ≤ max(0, δ^ν C^n)    for all δ > 0.

Levels are counted with multiplicity, so a repeated eigenvalue gives gap zero.
For `C ≥ 0` the right side is simply `δ^ν C^n`.
-/

/-- Every pair of distinct indices in the eigenvalue list has spacing at least `δ`. -/
def HasGap {n : ℕ} (H : Op n) (δ : ℝ) : Prop :=
  ∃ h : H.IsHermitian, ∀ i j, i ≠ j →
    δ ≤ |h.eigenvalues i - h.eigenvalues j|

def LLA (γ ν C : ℝ) : Prop :=
  ∀ (o : ℤ) (n : ℕ) (δ : ℝ), 0 < δ →
    Pr {ω | ¬ HasGap (chain γ o n ω) δ} ≤ max 0 (δ ^ ν * C ^ n)

/-! ## 5. How local is a dressed spin?

We use the convention that `U H U†` is diagonal. Then `τᶻᵢ = U† Zᵢ U`
commutes with `H`, since `Zᵢ` commutes with any diagonal matrix. This makes
`τᶻᵢ` an integral of motion. We measure locality for all three axes.
-/

def inEigenbasis {L : ℕ} (U : SpinFrame L) (A : Op L) : Op L :=
  (U : Op L) * A * star (U : Op L)

/-- The dressed spin `τᵃᵢ`. Axis 2 gives the conserved Z spin. -/
def lbit {L : ℕ} (U : SpinFrame L) (i : Fin L) (a : Fin 3) : Op L :=
  star (U : Op L) * siteOp i (pauli a) * (U : Op L)

/-- All sites at distance at most `r` from `i`, clipped to the chain. -/
def ball {L : ℕ} (i : Fin L) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun j => (i : ℕ) ≤ (j : ℕ) + r ∧ (j : ℕ) ≤ (i : ℕ) + r

/-- Use configuration `s` on `S` and `w` outside `S`. -/
def splice {L : ℕ} (S : Finset (Fin L)) (s w : Config L) : Config L :=
  fun j => if j ∈ S then s j else w j

/-- Average out the spins outside `S` by taking the normalized partial trace,
then tensor with the identity there. Summing over all `2^L` configurations
counts each exterior configuration equally often. -/
def localize {L : ℕ} (S : Finset (Fin L)) (A : Op L) : Op L :=
  Matrix.of fun s t =>
    if ∀ j, j ∉ S → s j = t j then
      (2 : ℂ)⁻¹ ^ L * ∑ w : Config L, A (splice S s w) (splice S t w)
    else 0

/-- Operator norm on the Hilbert space of the chain. -/
def opNorm {L : ℕ} (A : Op L) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) A‖

/-- The tail `Tᵃᵢ(r)` vanishes if the dressed spin acts only inside the ball. -/
def tail {L : ℕ} (U : SpinFrame L) (i : Fin L) (a : Fin 3) (r : ℕ) : ℝ :=
  let τ := lbit U i a
  opNorm (τ - localize (ball i r) τ)

/-! ## 6. Two ways to quantify localization

A witness collects the choices of constants and unitaries together with the
estimates they satisfy. `Nonempty` says that such a witness exists. Each witness
uses one unitary per length and sample for every site, axis and radius.

The choice of unitary need not be measurable. The notation `∀ᵐ ω ∂μ` means
“for almost every sample ω under μ”.
-/

/-! ### lmLIOM · Exponential decay with logarithmic moments -/

/-- On the nonnegative prefactors used below this is `log(e + B)`. -/
def logCap (B : ℝ) : ℝ := Real.log (Real.exp 1 + max 0 B)

structure LmLIOMWitness (H : Ensemble) where
  /-- One localization length works for all chain lengths. -/
  ξ : ℝ
  ξ_pos : 0 < ξ
  U : (L : ℕ) → Sample → SpinFrame L

  /-- The measurable prefactor `Bᵢ(ω)` for the chain of length `L`. -/
  cap : (L : ℕ) → Fin L → Sample → ℝ
  cap_nonneg : ∀ L i ω, 0 ≤ cap L i ω
  cap_measurable : ∀ L i, Measurable (cap L i)

  /-- Almost surely, every dressed Z spin commutes with the Hamiltonian. -/
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L,
    Commute (H L ω) (lbit (U L ω) i 2)

  /-- The same prefactor bounds `exp(r/ξ) Tᵃᵢ(r)` for every axis and radius. -/
  spatial : ∀ L, ∀ᵐ ω ∂μ, ∀ (i : Fin L) (a : Fin 3) (r : ℕ),
    Real.exp ((r : ℝ) / ξ) * tail (U L ω) i a r ≤ cap L i ω

  /-- The bound `K(p)` may depend on the moment order `p`. -/
  momentBound : ℝ → ℝ
  momentBound_nonneg : ∀ p : ℝ, 0 < p → 0 ≤ momentBound p
  log_integrable : ∀ (L : ℕ) (i : Fin L) (p : ℝ), 0 < p →
    Integrable (fun ω => logCap (cap L i ω) ^ p) μ
  log_moment : ∀ (L : ℕ) (i : Fin L) (p : ℝ), 0 < p →
    (∫ ω, logCap (cap L i ω) ^ p ∂μ) ≤ momentBound p

/-- Exponential localization with all positive logarithmic moments. -/
def lmLIOM (H : Ensemble) : Prop :=
  Nonempty (LmLIOMWitness H)

/-! ### QLIOM · Exact diagonalization and quasi-polynomial decay -/

/-- This weight grows faster than any power of `r` and slower than an
exponential in `r` when `κ > 0`. -/
def quasiWeight (κ : ℝ) (r : ℕ) : ℝ :=
  Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2)

structure ExactQLIOMWitness (H : Ensemble) where
  /-- Spatial decay rate. -/
  κ : ℝ
  /-- Prefactor in the probability estimate. -/
  K : ℝ
  /-- Exponent in the probability estimate. -/
  α : ℝ
  κ_pos : 0 < κ
  K_nonneg : 0 ≤ K
  α_pos : 0 < α
  U : (L : ℕ) → Sample → SpinFrame L

  /-- For each length, `U H U†` is diagonal almost surely. -/
  diagonalizes : ∀ L, ∀ᵐ ω ∂μ,
    (inEigenbasis (U L ω) (H L ω)).IsDiag

  /-- Fix a site. A violation at even one axis and radius counts as a bad sample.
  We use outer probability because the choice of `U` need not be measurable. -/
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    Pr {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (U L ω) i a r}
      ≤ K * M ^ (-α)

/-- Exact localization with quasi-polynomial spatial decay. -/
def QLIOM (H : Ensemble) : Prop :=
  Nonempty (ExactQLIOMWitness H)

/-! ## 7. Explicit coupling range

The proof first bounds ε = |γ|^(1/162). The counting and convergence
estimates below give the fixed bound `γfixed` on |γ|. The level-spacing
estimate gives a second bound that depends on ν and C. Section 8 takes
half the smaller bound so both endpoints satisfy the strict inequalities
in the proof.

How small is this range? Even the Type I estimate alone forces the cutoff
below exp(−10^30), as proved in `ImbrieStatements.Check.cutoff_size`.
This describes the proof's guarantee. It gives no bound on where
localization might break down.

All the constants below are independent of ν, C and chain length.
Skip to section 8 for the theorem.
-/

namespace Coupling

open Real
open scoped FourierTransform NNReal

/-! ### Counting the possible resonances -/

def p : ℝ := 13 / 10
def q : ℝ := 17 / 10
def A : ℝ := 10 ^ 16
def G : ℝ := 216

/-- Geometric bound on the size of an enlarged interval. -/
def geometry : ℝ :=
  let H := (A + G + 2) / (1 - q ^ (-p))
  let d : ℝ := (27 - 1 - 2 * 8 - 4) / 2
  max (max A (H * (1 + (G + 2) / d))) ((19 / 10 : ℝ) ^ p * (A + 2 * G + H + 10))

/-- Exponent used to compensate for the number of resonance patterns. -/
def lambda : ℝ :=
  let α := logb 2 p
  let B := 411 * geometry + 216 * (411 - 1)
  let s := max ((1 - α) / α)
    (log (B + 2) / (p - 1) + log (411 * 559831) + 1 / (α * exp 1))
  let c := log 676 + 8 * log 559831 + 8 + log 25 + 4 * s +
    log (5 + 2 * geometry + G) + p * s + s / log q + 1
  let u := (c + 3) ^ 2 + c + 3
  let code := 3 * u + u / (2 - (2 : ℝ) ^ (2 * α)) + 2 + log 128
  let H : ℝ := 207425
  let d : ℝ := 144979
  let count := 1 + G / q + G * (p / (p - 1)) * (d + 2 * H) / A
  let owners : ℝ := 16 * 32 ^ (⌈d⌉₊ + 2 * ⌈H⌉₊ + 1)
  2 * ((code + s + log 2 + 1) * ⌈count⌉₊ + log owners + log 2) + 5

/-! ### Fourier integrals of the fixed smooth cutoff -/

def bump (x : ℝ) : ℂ := (1 - smoothTransition (x ^ 2 - 1) : ℝ)

def kernel (t : ℝ) : ℂ :=
  let ψ := 𝓕 (fun x : ℝ => bump (2 * π * x))
  ∫ s : ℝ, ψ s * (-Complex.I *
    ((Set.Ioc 0 s).indicator 1 t - (Set.Ioc s 0).indicator 1 t))

def c₀ : ℝ := ∫ t, ‖kernel t‖
def c₁ : ℝ := ∫ t, |t| * ‖kernel t‖
def c₂ : ℝ := ∫ t, t ^ 2 * ‖kernel t‖
def c₃ : ℝ := ∫ t, |t| ^ 3 * ‖kernel t‖
def K : ℝ := max c₀ (max (8 * c₁) (8 * c₂))
def residual : ℝ := (∫ t : ℝ, ‖𝓕 bump t‖) / 16

/-! ### Scale sequence and convergence estimates -/

def scale : ℕ → ℕ
  | 0 => 22
  | 1 => 40
  | n + 2 => 9 * scale (n + 1) / 5

def scaleSum : ℝ :=
  let a := fun k => if k = 0 then scale 0 else ⌊(39 / 40 : ℝ) * scale k⌋₊
  ∑' k : ℕ, log (exp 1 * a k) / a k

def θ : ℝ :=
  let M := max (4 + 128 * 27 * 183 ^ 3 * K) residual
  min (min (1 / 10 ^ 12) (1 / (32 * K * M))) (1 / (1024 * K * 27 * 183 ^ 3))

def loss : ℝ :=
  let X := ∑' j : ℕ × ℕ, (1 + (j.1 : ℝ) + j.2) ^ 5 * θ ^ (j.1 + j.2)
  let Y := 2 * K * 27 * 183 ^ 3 * X
  let Z := ∑' j : ℕ, (1 + 2 * 183 * ((j : ℝ) + 1)) * θ ^ (j + 1)
  let R := max (4 + 2 * Y * (6 + 2 * Z)) residual
  let N := 5760 * exp 1 ^ 2 * 3 * (2 * K) * 27 * 183 ^ 3
  max (max 15 (11 + log (33 * (3 + R) * N))) 200 * scaleSum

def δ : ℝ := θ * exp (-loss)
def E : ℝ := exp (-(lambda + 3) * 40)

/-- An upper bound on the uniform density 1/2 used in the estimates.
Increasing this bound leaves the distribution of the samples unchanged. -/
def ρ : ℝ≥0 :=
  let M := max c₀ (2 * (∫ t : ℝ, |t| * ‖𝓕 bump t‖) * (2 * π))
  let t := min (min δ (1 / (10 ^ 12 * (1 + (K + c₃))))) (1 / (1 + |M|))
  max (1 / 2) (E / t).toNNReal

def τ : ℝ := E / (4 * ((ρ : ℝ) + 1))
def κ : ℝ := 5 / 10 ^ 6
def growth : ℝ := 8 * exp (12 * 1)
def seriesCost : ℝ := 54 * 366 ^ 3 * K

/-! ### Separate restrictions on ε = |γ|^(1/162) -/

def basic : ℝ :=
  let first := (τ / (8 * growth ^ 40)) ^ 2
  let frame := τ / (936 * exp 41 * growth ^ 38)
  let weak := 1 / (8192 * seriesCost * exp 183) * exp (-loss)
  min (min (min δ first) (min (τ ^ 2) frame)) (min weak (1 / 2))

def initial : ℝ :=
  let N := ∑ j ∈ Finset.range (40 - 1), (j + 3) * 4 ^ (j + 2)
  (E / (44 * ((N : ℝ) + 1) * ((ρ : ℝ) + 1))) ^ κ⁻¹

def history : ℝ :=
  144978 / (A * (1 - q ^ (1 - p))) + (2 * G / A + 1) * (q / (q - 1))

def typeI : ℝ :=
  let count := log 4 * history + (144978 + 1) * (G + 1) ^ 6 * (720 / log 2 ^ 6) +
    3 * log 2 * 144978 + log 2 * 144978
  let cost := 3 * (144978 + 1) * (1 + log (max 1 (2 * (ρ : ℝ)))) +
    4 * (434935 + 1) / (1 - 1 / 5)
  exp (-(count + cost + lambda + log 12) / (κ - κ / 2 / q))

def typeII : ℝ :=
  let H : ℝ := 144978 + 2 * 216
  let cp := 4 + 2 / (1 - (2 : ℝ) ^ (1 - p))
  let T := (10 / 17 + cp * H / A) / (1 - (10 / 17 + 216 * cp / A))
  let shape := (144978 + H + 1) * log 2 + (12 * 216 + (216 + 8) * log 2) * T
  let B := (20 + 3 + 5 * G) * history + 20 +
    (2 * 144978 + 4 * G + 2 * 144978 / (1 - q⁻¹) + 4 * G) / 2 ^ 20
  let bits := 60 + 3 * 144978 + 40 * history + 2 * B + 20 * 20000 + 2 * 50000 + 3 * 70000
  let encoding := max 0 ((bits + 1) * log 2)
  let V : ℝ := 317 / 266
  let cost := (3 * 144978 + 3) * log (max 1 (2 * (ρ : ℝ))) +
    1 / (2 * 77760) * (10 ^ 6 + V * (-log τ) +
      V * log (max 1 ((3 * 60248 + 1) / (4 / 5))) + 45742) +
    V * log (2 + 6 * (2 / (1 - 3 / 4)))
  let η := (1 - 9 / 25 - κ * 38299 - κ / 2 * 45742) / (2 * 77760)
  exp (-(shape + encoding + cost + lambda + log 12) / η)

def rate : ℝ :=
  let norm := max (max (4 * exp loss) (exp loss ^ 4)) 2
  let remainder : ℝ := 4 / 3 + 4 * (60 * 216 / 12145) / 9
  let X := 4 * (remainder * 24506 + 128 * exp (4 * 1) * (300 + 1))
  let interaction := min (min (exp (-(10 * (2 * 1 + 1)))) (1 / norm)) (1 / X)
  min interaction (min (min (1 / norm) (1 / 128)) (min (1 / (512 * seriesCost))
    (min (τ / growth ^ 38) (1 * τ / (234 * growth ^ 38)))))

def extra : ℝ :=
  let shift := min (exp (-(1 / 1))) (((15 * 254873 + 1 : ℝ)⁻¹) ^ (1 / 1 : ℝ))
  min (min typeII rate) (min typeI shift)

/-- Convert the fixed bounds on ε back to the physical coupling. -/
def γfixed : ℝ := min (basic ^ (162 : ℝ)) (min initial extra ^ (162 : ℝ))

end Coupling

/-! ## 8. The theorem

Fix the level-spacing parameters `ν > 0` and `C`. Assume LLA on every
translated box at the coupling `γ` under consideration. The conclusion
concerns chains starting at 0 and holds for all lengths.
-/

/-- A sufficient bound on the absolute transverse coupling for both theorems. -/
def γ₀ (ν C : ℝ) : ℝ :=
  let gap := 434936 * ν + 24506 * Real.log (max C 1) + Coupling.lambda + Real.log 6
  min Coupling.γfixed (Real.exp (-(64800000 * gap / ν))) / 2

def AtSmallCoupling (conclusion : Ensemble → Prop) : Prop :=
  ∀ ν C : ℝ, 0 < ν →
    0 < γ₀ ν C ∧ ∀ γ : ℝ, |γ| ≤ γ₀ ν C → LLA γ ν C → conclusion (chain γ 0)

/-- Both localization estimates hold below one common threshold. -/
def imbrieStatement : Prop :=
  AtSmallCoupling fun H => lmLIOM H ∧ QLIOM H

/-- The log-moment conclusion on its own. -/
def lmLIOMStatement : Prop := AtSmallCoupling lmLIOM

/-- The quasi-polynomial conclusion on its own. -/
def QLIOMStatement : Prop := AtSmallCoupling QLIOM

/-- The localization length can be fixed at 2. A single function bounds the
logarithmic moments for every choice of LLA parameters and eligible coupling. -/
def uniformLmLIOMStatement : Prop :=
  ∃ K : ℝ → ℝ, AtSmallCoupling fun H =>
    ∃ w : LmLIOMWitness H, w.ξ = 2 ∧ w.momentBound = K

/-! ## Normalization

The interval has length 2. Mathlib propagates the normalization of one
draw to the full product of independent draws.
-/

instance : IsProbabilityMeasure uniformDraw where
  measure_univ := by
    norm_num [uniformDraw, Measure.smul_apply, Real.volume_Icc, ENNReal.inv_mul_cancel]

example : IsProbabilityMeasure μ := inferInstance

end ImbrieStatements
