import imbrie.IntervalAverage
import imbrie.LLABridge
import imbrie.FrozenSector
import imbrie.ext.bounded_mbl.FrameProduct

/-! # Statements for the deterministic LLA comparison step (not proved here)

Every `def … : Prop` below is a *statement*, reviewed in
`imbrie/locality_statements_review.md` (cited as "review §n").  Nothing is proved in this file:
there is no theorem, no `sorry` and no `axiom`.  Each docstring gives the status from the review.

Conventions.
* Everything about locality lives in `Op L` with `MBL.localize` and `MFI.SupportedOn`, as in
  `imbrie/IntervalAverage.lean`.
* `heis A n O` is the Heisenberg conjugation of `O` by the first `n` rotations `exp (A j).total`,
  written with `exp (-A)` and `exp A` instead of `star`; no skew-adjointness is needed to state
  or prove the locality estimates.  `HeisEqFrameProduct` identifies it with
  `star (frameProduct U n) * O * frameProduct U n` when the totals are skew.
* The identification of `Op n` with the operators of `Op L` supported in a subinterval is
  `embed`; it did not exist in the repository and is defined here.
-/

open Matrix MBL MFI NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction frameProduct)
open ImbrieModel.IntervalAverage (restrictTo)
open ImbrieModel.FrozenSector (Interval)

variable {L n : ℕ}

/-! ### Definitions -/

/-- Heisenberg conjugation by the first `n` rotations; rotation `n-1` acts on `O` first.
With skew totals this is `star F * O * F` for `F = frameProduct U n`, `U j = exp (A j).total`. -/
def heis {κ : ℕ → Type} [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j)) :
    ℕ → Op L → Op L
  | 0, O => O
  | n+1, O => heis A n (exp (-(A n).total) * O * exp (A n).total)

/-- Every generator restricted to the terms whose declared region lies in `Y`. -/
def restrictFamily {κ : ℕ → Type} (A : (j : ℕ) → Interaction L (κ j)) (Y : Finset (Fin L)) :
    (j : ℕ) → Interaction L (κ j) := fun j => restrictTo (A j) Y

/-- A set of sites containing everything between any two of its sites. -/
def IsInterval (I : Finset (Fin L)) : Prop := ∀ j ∈ I, ∀ k ∈ I, Finset.Icc j k ⊆ I

/-- Every site of `I` is at distance at least `d` from every site outside `Y`.
Vacuous (any `d`) when `Y` is everything or `I` is empty. -/
def Far (I Y : Finset (Fin L)) (d : ℕ) : Prop :=
  ∀ x ∈ I, ∀ y, y ∉ Y → d ≤ Nat.dist x.val y.val

/-- One interval expansion `B` that represents `X`, and whose restriction to `Y` represents
`X'`.  Every nonzero term contains all of `I`.  This is `Interaction.ObservableExpansion` with
the second operator tracked. -/
def PairExpansion (Y I : Finset (Fin L)) (μ b : ℝ) (X X' : Op L) : Prop :=
  ∃ B : Interaction L (Finset (Fin L)), B.total = X ∧ (restrictTo B Y).total = X' ∧
    B.Intervals ∧ (∀ i ∈ I, B.Anchored i) ∧ B.totalMass μ ≤ b

/-- The sites of a subinterval. -/
def sites (I : Interval L n) : Finset (Fin L) :=
  Finset.univ.filter fun j => I.start ≤ j.val ∧ j.val < I.start + n

/-- `A ⊗ 1`: the operator of the box that acts as `A` on the subinterval and trivially
outside. -/
def embed (I : Interval L n) (A : Op n) : Op L :=
  Matrix.of fun s t =>
    if ∀ j, j ∉ sites I → s j = t j then A (fun i => s (I.site i)) (fun i => t (I.site i)) else 0

/-- The sites of the subinterval within `b` sites of an artificial cut.  An end of the
subinterval that is an end of the box contributes nothing. -/
def strip (I : Interval L n) (b : ℕ) : Finset (Fin L) :=
  (sites I).filter fun j =>
    (0 < I.start ∧ j.val < I.start + b) ∨ (I.start + n < L ∧ I.start + n ≤ j.val + b)

/-! ### P1: the product comparison -/

/-- Status: proved on paper in the review note §2, Lemma 1 (routine).  Restriction commutes
with the commutator of interactions: a pair has both regions in `Y` iff its union is in `Y`,
and otherwise one factor of the restricted commutator is zero. -/
def BracketRestrict : Prop :=
  ∀ (L : ℕ) (ι κ : Type) (A : Interaction L ι) (B : Interaction L κ) (Y : Finset (Fin L)),
    (restrictTo A Y).bracket (restrictTo B Y) = restrictTo (A.bracket B) Y

/-- Status: proved on paper in the review note §2, Lemma 2 (routine; induction on `n` from
`BracketRestrict`).  This is the whole "matching of commutator words". -/
def NestedRestrict : Prop :=
  ∀ (L : ℕ) (ι κ : Type) (A : Interaction L ι) (B : Interaction L κ) (Y : Finset (Fin L))
    (n : ℕ),
    Interaction.nested (restrictTo A Y) (restrictTo B Y) n
      = restrictTo (Interaction.nested A B n) Y

/-- Status: proved on paper in the review note §2, Lemma 3 (routine; copy
`Interaction.observableExpansion_ball` with the region `I`). -/
def PairExpansionRoot : Prop :=
  ∀ (L : ℕ) (Y I : Finset (Fin L)) (O : Op L) (μ : ℝ),
    IsInterval I → I ⊆ Y → SupportedOn I O →
    PairExpansion Y I μ (Real.exp (μ * I.card) * ‖O‖) O O

/-- Status: proved on paper in the review note §2, Lemma 4 (needs care; follow the proof of
`Interaction.ObservableExpansion.rotate`, with `Interaction.resum_local` in place of
`Interaction.resum`, and `NestedRestrict`).  One rotation, both operators at once. -/
def PairExpansionRotate : Prop :=
  ∀ (L : ℕ) (ι : Type) [Fintype ι] (Y I : Finset (Fin L)) (μ b a : ℝ) (X X' : Op L)
    (A : Interaction L ι),
    I.Nonempty → PairExpansion Y I μ b X X' → A.Intervals → 0 ≤ a → 2 * a ≤ μ →
    A.Bounded μ a →
    PairExpansion Y I (μ - 2 * a) b (exp A.total * X * exp (-A.total))
      (exp (restrictTo A Y).total * X' * exp (-(restrictTo A Y).total))

/-- Status: proved on paper in the review note §2, Lemma 5 (routine; the induction of
`BoundedMBL.frameProduct_expansion`, without the hypotheses `frame` and `skew`). -/
def PairExpansionHeis : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (n : ℕ) (Y I : Finset (Fin L)) (μ b : ℝ) (X X' : Op L),
    I.Nonempty → PairExpansion Y I μ b X X' →
    (∀ j < n, (A j).Intervals) → (∀ j < n, 0 ≤ a j) → (∀ j < n, (A j).Bounded μ (a j)) →
    2 * ∑ j ∈ Finset.range n, a j ≤ μ →
    PairExpansion Y I (μ - 2 * ∑ j ∈ Finset.range n, a j) b
      (heis A n X) (heis (restrictFamily A Y) n X')

/-- Status: proved on paper in the review note §2, Lemma 6 (needs care: a cardinality count
in `Fin L`).  The terms of the difference leave `Y`, contain `I` and are intervals, so they
have at least `d + |I|` sites. -/
def PairExpansionGap : Prop :=
  ∀ (L : ℕ) (Y I : Finset (Fin L)) (ν b : ℝ) (X X' : Op L) (d : ℕ),
    I.Nonempty → IsInterval I → I ⊆ Y → Far I Y d → 0 ≤ ν → PairExpansion Y I ν b X X' →
    ‖X - X'‖ ≤ Real.exp (-ν * (d + I.card)) * b

/-- **P1, sharp form.**  Status: proved on paper in the review note §2, Theorem A (assembly
of `PairExpansionRoot`, `PairExpansionHeis`, `PairExpansionGap`).  The bound is
`exp (2 T |I| - ν d) ‖O‖` with `T = ∑ a j`, `ν = μ - 2 T`; it does not depend on the number
of factors except through `T`, and needs no smallness beyond `2 T ≤ μ`. -/
def RestrictionBoundSharp : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (n : ℕ) (μ : ℝ) (Y I : Finset (Fin L)) (O : Op L) (d : ℕ),
    I.Nonempty → IsInterval I → I ⊆ Y → SupportedOn I O → Far I Y d →
    (∀ j < n, (A j).Intervals) → (∀ j < n, 0 ≤ a j) → (∀ j < n, (A j).Bounded μ (a j)) →
    2 * ∑ j ∈ Finset.range n, a j ≤ μ →
    ‖heis A n O - heis (restrictFamily A Y) n O‖
      ≤ Real.exp (-(μ - 2 * ∑ j ∈ Finset.range n, a j) * (d + I.card))
          * (Real.exp (μ * I.card) * ‖O‖)

/-- **P1, the bound proposed in the notes** (`L_prod`, constant one).  Status: proved on paper
in the review note §2, Corollary B (from `RestrictionBoundSharp`; for empty `I` the operator
is a scalar and both sides of the difference agree). -/
def RestrictionBound : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (n : ℕ) (μ : ℝ) (Y I : Finset (Fin L)) (O : Op L) (d : ℕ),
    IsInterval I → I ⊆ Y → SupportedOn I O → Far I Y d →
    (∀ j < n, (A j).Intervals) → (∀ j < n, 0 ≤ a j) → (∀ j < n, (A j).Bounded μ (a j)) →
    2 * ∑ j ∈ Finset.range n, a j ≤ μ →
    ‖heis A n O - heis (restrictFamily A Y) n O‖
      ≤ Real.exp (-(μ - 2 * ∑ j ∈ Finset.range n, a j) * d) * Real.exp (μ * I.card) * ‖O‖

/-- Status: follows from `star_exp` and `frameProduct` by induction (routine).  The link
between `heis` and the unitary product of `bounded_mbl/FrameProduct.lean`. -/
def HeisEqFrameProduct : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (U : ℕ → unitaryGroup (Config L) ℂ) (n : ℕ),
    (∀ j < n, (U j : Op L) = exp (A j).total) →
    (∀ j < n, star (A j).total = -(A j).total) →
    ∀ O : Op L, heis A n O
      = star (frameProduct U n : Op L) * O * (frameProduct U n : Op L)

/-- Status: follows from `star_sum` (routine).  Skew *terms* give skew restricted totals.
Skewness of `A.total` alone does not: see the review note §3, item 1. -/
def RestrictSkew : Prop :=
  ∀ (L : ℕ) (ι : Type) [Fintype ι] (A : Interaction L ι) (Y : Finset (Fin L)),
    (∀ x, star (A.term x) = -A.term x) →
    star (restrictTo A Y).total = -(restrictTo A Y).total

/-- **P1 in the form of the scouting note**, with the two unitary products.  Status: follows
from `RestrictionBound` and `HeisEqFrameProduct` (routine).  The scout's statement omitted
`IsInterval I`, and the hypotheses `frame'`, `skew'` on the restricted product; with `star`
and without `skew'` the statement is false (review note §3, item 1). -/
def RestrictionBoundUnitary : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (U U' : ℕ → unitaryGroup (Config L) ℂ)
    (a : ℕ → ℝ) (n : ℕ) (μ : ℝ) (Y I : Finset (Fin L)) (O : Op L) (d : ℕ),
    IsInterval I → I ⊆ Y → SupportedOn I O → Far I Y d →
    (∀ j < n, (A j).Intervals) → (∀ j < n, 0 ≤ a j) → (∀ j < n, (A j).Bounded μ (a j)) →
    (∀ j < n, (U j : Op L) = exp (A j).total) →
    (∀ j < n, star (A j).total = -(A j).total) →
    (∀ j < n, (U' j : Op L) = exp (restrictTo (A j) Y).total) →
    (∀ j < n, star (restrictTo (A j) Y).total = -(restrictTo (A j) Y).total) →
    2 * ∑ j ∈ Finset.range n, a j ≤ μ →
    ‖star (frameProduct U n : Op L) * O * (frameProduct U n : Op L)
        - star (frameProduct U' n : Op L) * O * (frameProduct U' n : Op L)‖
      ≤ Real.exp (-(μ - 2 * ∑ j ∈ Finset.range n, a j) * d) * Real.exp (μ * I.card) * ‖O‖

/-! ### P2: the conditional bound -/

/-- Status: follows from Mathlib's `Commute.exp_right` (routine). -/
def SupportedOnExp : Prop :=
  ∀ (L : ℕ) (S : Finset (Fin L)) (A : Op L), SupportedOn S A → SupportedOn S (exp A)

/-- Status: follows from `SupportedOnExp`, `IntervalAverage.supportedOn_total_restrictTo`,
`IntervalAverage.SupportedOn.mul'` by induction (routine). -/
def SupportedOnHeisRestrict : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (n : ℕ) (Y : Finset (Fin L)) (O : Op L),
    SupportedOn Y O → SupportedOn Y (heis (restrictFamily A Y) n O)

/-- **P2.**  Status: follows from `RestrictionBound`, `SupportedOnHeisRestrict` and
`IntervalAverage.norm_sub_localize_le_two` (routine). -/
def ConditionalBound : Prop :=
  ∀ (L : ℕ) (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (n : ℕ) (μ : ℝ) (Y I : Finset (Fin L)) (O : Op L) (d : ℕ),
    IsInterval I → I ⊆ Y → SupportedOn I O → Far I Y d →
    (∀ j < n, (A j).Intervals) → (∀ j < n, 0 ≤ a j) → (∀ j < n, (A j).Bounded μ (a j)) →
    2 * ∑ j ∈ Finset.range n, a j ≤ μ →
    ‖heis A n O - localize Y (heis A n O)‖
      ≤ 2 * (Real.exp (-(μ - 2 * ∑ j ∈ Finset.range n, a j) * d)
          * Real.exp (μ * I.card) * ‖O‖)

/-! ### The identification of `Op n` with the operators supported in a subinterval -/

/-- Status: open, routine but fiddly (index sums over `Config L` split along `sites I`).
`embed` is a unital star-algebra homomorphism. -/
def EmbedHom : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (A B : Op n) (c : ℂ),
    embed I (A * B) = embed I A * embed I B ∧ embed I (A + B) = embed I A + embed I B ∧
    embed I (c • A) = c • embed I A ∧ embed I (star A) = star (embed I A) ∧
    embed I (1 : Op n) = 1

/-- Status: open, needs care (`A ⊗ 1` has the norm of `A`; injectivity is the easy half). -/
def EmbedNorm : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (A : Op n), ‖embed I A‖ = ‖A‖

/-- Status: open, routine. -/
def EmbedSupported : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (A : Op n), SupportedOn (sites I) (embed I A)

/-- Status: open, needs care (take `A s t = X (I.fill w s) (I.fill w t)` for a fixed `w`, and
use `IntervalAverage.localize_eq_of_supported`). -/
def EmbedSurjective : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (X : Op L), SupportedOn (sites I) X → ∃ A : Op n, embed I A = X

/-- Status: open, routine given `EmbedHom` and continuity (`NormedSpace.map_exp`). -/
def EmbedExp : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (A : Op n), embed I (exp A) = exp (embed I A)

/-- The Hamiltonian of the subinterval, with its own frozen end bonds and the disorder at the
shifted offset, against the average of the box Hamiltonian: they differ exactly by the frozen
bond at each artificial cut (the crossing bond averages to zero), and agree at an end shared
with the box.  Status: checked by hand against `bareEnergy` (review note §4a), not proved;
routine but fiddly. -/
def CutIdentity : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (hn : 0 < n) (γ : ℝ) (ω : Disorder) (o : ℤ),
    localize (sites I) (boxHam γ ω o L)
      + (if 0 < I.start then
          ((bond ω (o + (I.start : ℤ) - 1) : ℝ) : ℂ) • siteOp (I.site ⟨0, hn⟩) (pauli 2)
        else 0)
      + (if I.start + n < L then
          ((bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) : ℝ) : ℂ)
            • siteOp (I.site ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (pauli 2)
        else 0)
      = embed I (boxHam γ ω (o + (I.start : ℤ)) n)

/-- The restricted product is a unitary conjugation on the subinterval.  Status: open, needs
care; follows from `RestrictSkew`, `EmbedSurjective`, `EmbedHom`, `EmbedExp`,
`IntervalAverage.supportedOn_total_restrictTo`. -/
def ExistsIntervalFrame : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (κ : ℕ → Type) [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (m : ℕ),
    (∀ j < m, ∀ x, star ((A j).term x) = -(A j).term x) →
    ∃ V : unitaryGroup (Config n) ℂ, ∀ O : Op n,
      heis (restrictFamily A (sites I)) m (embed I O)
        = embed I (star (V : Op n) * O * (V : Op n))

/-! ### P3: the boundary comparison -/

/-- **P3.**  Status: follows from `RestrictionBound` (used three ways), `IntervalAverage`
(`localize_localize`, `localize_eq_scalar`, `localize_star`), `CutIdentity` and the `Embed…`
statements; decomposition and term counts checked by hand in the review note §4 (needs care,
mostly index bookkeeping).  Differences from the notes: stated in `Op L`; bounded disorder,
skew terms and `0 < ν` are hypotheses; the rate hypothesis is on `ν`, not `μ`. -/
def BoundaryComparison : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (m : ℕ) (μ ν : ℝ) (b : ℕ),
    2 ≤ b → 0 < ν →
    (∀ x : ℤ, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1) →
    (∀ j < m, (A j).Intervals) → (∀ j < m, 0 ≤ a j) → (∀ j < m, (A j).Bounded μ (a j)) →
    (∀ j < m, ∀ x, star ((A j).term x) = -(A j).term x) →
    2 * (∑ j ∈ Finset.range m, a j) + ν ≤ μ →
    ∃ (c : ℝ) (B E : Op L),
      SupportedOn (strip I b) B ∧ B.IsHermitian ∧ E.IsHermitian ∧
      localize (sites I) (heis A m (boxHam γ ω o L))
          - heis (restrictFamily A (sites I)) m (embed I (boxHam γ ω (o + (I.start : ℤ)) n))
        = (c : ℂ) • (1 : Op L) + B + E ∧
      ‖E‖ ≤ max 1 |γ| * (64 * ((b : ℝ) + 1) + 32 / (1 - Real.exp (-ν)))
              * Real.exp (2 * μ - ν * ((b / 2 : ℕ) : ℝ)) ∧
      (I.start = 0 → n = L → c = 0 ∧ B = 0 ∧ E = 0)

/-! ### P4: the assembly -/

/-- Status: follows from `LLABridge.boxHam_block_gap` and unitary invariance of the norm
(routine).  The bridge with the form given in the frame of the restricted product `V`:
`star V * H * V = S * ideal * star S + E'`, physical frame `V * S`. -/
def AssemblyGap : Prop :=
  ∀ (n : ℕ) (γ : ℝ) (ω : Disorder) (o' : ℤ) (β ρ σ : Type) [Fintype β] [DecidableEq β]
    [Fintype ρ] [DecidableEq ρ] (e : Config n ≃ β × ρ) (V S : unitaryGroup (Config n) ℂ)
    (lam : β → σ → ℝ) (ctl : ρ → σ) (R : Matrix ρ ρ ℂ) (E' : Op n) (r δ : ℝ),
    R.IsHermitian → (∀ x y, ctl x ≠ ctl y → R x y = 0) →
    star (V : Op n) * boxHam γ ω o' n * (V : Op n)
      = (S : Op n) * (LLABridge.idealHam lam ctl R).submatrix e e * star (S : Op n) + E' →
    ‖E'‖ ≤ r → HeavyTail.HasGap (boxHam γ ω o' n) δ →
    ∀ b b' : β, b ≠ b' → ∀ x : ρ, δ - 2 * r ≤ |lam b (ctl x) - lam b' (ctl x)|

/-- Support gives the sector hypothesis `hsec`, for labels that are site coordinates: an
operator supported off the newborn sites `N` and the controller sites `C` is `1 ⊗ R` in the
splitting `Config n ≃ (N → Fin 2) × (Nᶜ → Fin 2)`, and `R` has no entry between rest
configurations that differ at a site of `C`.  Status: open, needs care (true by
`IntervalAverage.localize_eq_of_supported`; index bookkeeping).  Whether the manuscript's
labels are of this form after the diagonalizer is not settled: review note §4b. -/
def SectorOfSupport : Prop :=
  ∀ (n : ℕ) (N C : Finset (Fin n)) (X : Op n), SupportedOn (N ∪ C)ᶜ X →
    ∃ R : Matrix ({j : Fin n // ¬ j ∈ N} → Fin 2) ({j : Fin n // ¬ j ∈ N} → Fin 2) ℂ,
      X.submatrix (Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ N) (fun _ => Fin 2)).symm
          (Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ N) (fun _ => Fin 2)).symm
        = (1 : Matrix ({j : Fin n // j ∈ N} → Fin 2) ({j : Fin n // j ∈ N} → Fin 2) ℂ) ⊗ₖ R ∧
      (X.IsHermitian → R.IsHermitian) ∧
      ∀ x y, (∃ j : {j : Fin n // ¬ j ∈ N}, j.val ∈ C ∧ x j ≠ y j) → R x y = 0

/-- **P4.**  The newborn gap inequality from: the output `c, B₀, E₀` of `BoundaryComparison`;
the frame `V` of `ExistsIntervalFrame`; and three items the construction must supply — the
decomposition `hideal` of the averaged conjugated Hamiltonian into ideal part, scalar,
boundary operator `B₁` and remainder `M`; the factorization `hbdry` of the boundary operator
`B₁ - B₀` as `1 ⊗ R₂` in the label basis after `S`; and the sector properties of `R₁`, `R₂`.
Status: the implication follows from `AssemblyGap` and the `Embed…` statements (routine).
Open: needs `hideal`, `hbdry`, `hsec₂` from the construction, which is not in Lean; `hsec₂`
is not what the manuscript states (it states a support property), see review note §4b. -/
def NewbornGap : Prop :=
  ∀ (L n : ℕ) (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (κ : ℕ → Type) [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j)) (m : ℕ)
    (β ρ σ : Type) [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]
    (e : Config n ≃ β × ρ) (V S : unitaryGroup (Config n) ℂ)
    (lam : β → σ → ℝ) (ctl : ρ → σ) (R₁ R₂ : Matrix ρ ρ ℂ)
    (c c₁ : ℝ) (B₀ E₀ B₁ M : Op L) (r₀ r₁ δ : ℝ),
    -- the frame of the restricted product
    (∀ O : Op n, heis (restrictFamily A (sites I)) m (embed I O)
        = embed I (star (V : Op n) * O * (V : Op n))) →
    -- the boundary comparison
    localize (sites I) (heis A m (boxHam γ ω o L))
        - heis (restrictFamily A (sites I)) m (embed I (boxHam γ ω (o + (I.start : ℤ)) n))
      = (c : ℂ) • (1 : Op L) + B₀ + E₀ →
    ‖E₀‖ ≤ r₀ →
    -- supplied by the construction (`hideal`, `hbdry`, sector properties)
    localize (sites I) (heis A m (boxHam γ ω o L))
      = embed I ((S : Op n) * (LLABridge.idealHam lam ctl R₁).submatrix e e * star (S : Op n))
          + (c₁ : ℂ) • (1 : Op L) + B₁ + M →
    ‖M‖ ≤ r₁ →
    B₁ - B₀ = embed I ((S : Op n) * ((1 : Matrix β β ℂ) ⊗ₖ R₂).submatrix e e
        * star (S : Op n)) →
    R₁.IsHermitian → R₂.IsHermitian →
    (∀ x y, ctl x ≠ ctl y → R₁ x y = 0) → (∀ x y, ctl x ≠ ctl y → R₂ x y = 0) →
    HeavyTail.HasGap (boxHam γ ω (o + (I.start : ℤ)) n) δ →
    ∀ b b' : β, b ≠ b' → ∀ x : ρ, δ - 2 * (r₀ + r₁) ≤ |lam b (ctl x) - lam b' (ctl x)|

end ImbrieModel.LLAStep
