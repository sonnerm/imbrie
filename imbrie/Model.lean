import imbrie.ext.bounded_mbl.Approximate
import imbrie.ext.heavy_tail.LLA
import imbrie.ext.properties.light_cone.Basic

/-!
# Imbrie's random-field spin chain

The finite Hamiltonian is (1.1) of Imbrie, arXiv:1403.7837, with the two
exterior spins frozen at +1. Coordinates are integers to allow all translates
of a finite interval and nonstationary disorder. The working localization
target uses the approximate spin-frame predicate of `bounded_mbl`.
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal NNReal BigOperators

namespace ImbrieModel

abbrev Stream := ℤ → ℝ
abbrev Disorder := Stream × (Stream × Stream)

/-- Site and channel dependent probability laws. Domination by a constant
times Lebesgue measure gives exactly the bounded-density condition. -/
structure DisorderLaw where
  marginal : ℤ × Fin 3 → Measure ℝ
  probability : ∀ k, IsProbabilityMeasure (marginal k)
  supported : ∀ k, ∀ᵐ t ∂marginal k, |t| ≤ 1
  densityBound : ℝ≥0
  dominated : ∀ k, marginal k ≤ (densityBound : ℝ≥0∞) • volume

attribute [instance] DisorderLaw.probability

def streamLaw (P : DisorderLaw) (a : Fin 3) : Measure Stream :=
  Measure.infinitePi (fun x : ℤ => P.marginal (x, a))

instance (P : DisorderLaw) (a : Fin 3) : IsProbabilityMeasure (streamLaw P a) := by
  unfold streamLaw
  infer_instance

/-- Independent longitudinal fields, transverse amplitudes and bonds. -/
def law (P : DisorderLaw) : Measure Disorder :=
  (streamLaw P 0).prod ((streamLaw P 1).prod (streamLaw P 2))

instance (P : DisorderLaw) : IsProbabilityMeasure (law P) := by
  unfold law
  infer_instance

def field (ω : Disorder) (x : ℤ) := ω.1 x
def transverse (ω : Disorder) (x : ℤ) := ω.2.1 x
def bond (ω : Disorder) (x : ℤ) := ω.2.2 x

def spinSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- The spin at the left endpoint of the bond indexed by `k`. -/
def leftSpin {L : ℕ} (s : Config L) : Fin (L+1) → ℝ :=
  Fin.cases 1 (fun i => spinSign (s i))

/-- The spin at the right endpoint of the bond indexed by `k`. -/
def rightSpin {L : ℕ} (s : Config L) : Fin (L+1) → ℝ :=
  Fin.lastCases 1 (fun i => spinSign (s i))

/-- Unperturbed energy of the box starting at `o`, including both end
bonds. For the empty box this convention leaves a scalar frozen bond. -/
def bareEnergy (ω : Disorder) (o : ℤ) {L : ℕ} (s : Config L) : ℝ :=
  (∑ i : Fin L, field ω (o + (i.val : ℤ)) * spinSign (s i)) +
    ∑ k : Fin (L+1), bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k

def bareDiagonal (ω : Disorder) (o : ℤ) (L : ℕ) : Op L :=
  diagonal (fun s => (bareEnergy ω o s : ℂ))

def flipTerm (γ : ℝ) (ω : Disorder) (o : ℤ) {L : ℕ} (i : Fin L) : Op L :=
  ((γ * transverse ω (o + (i.val : ℤ)) : ℝ) : ℂ) • siteOp i (pauli 0)

def boxHam (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) : Op L :=
  bareDiagonal ω o L + ∑ i : Fin L, flipTerm γ ω o i

def hamiltonian (γ : ℝ) (L : ℕ) (ω : Disorder) : Op L := boxHam γ ω 0 L

theorem bareDiagonal_isHermitian (ω : Disorder) (o : ℤ) (L : ℕ) :
    (bareDiagonal ω o L).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext s
  simp [Pi.star_apply]

theorem flipTerm_isHermitian (γ : ℝ) (ω : Disorder) (o : ℤ) {L : ℕ} (i : Fin L) :
    (flipTerm γ ω o i).IsHermitian :=
  BoundedMBL.isHermitian_real_smul _ (BoundedMBL.isHermitian_siteOp_pauli i 0)

theorem boxHam_isHermitian (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    (boxHam γ ω o L).IsHermitian := by
  apply (bareDiagonal_isHermitian ω o L).add
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (flipTerm_isHermitian γ ω o i).eq

theorem boxHam_zero (ω : Disorder) (o : ℤ) (L : ℕ) :
    boxHam 0 ω o L = bareDiagonal ω o L := by simp [boxHam, flipTerm]

/-- Equation (1.3), using the physical box spacing predicate with
multiplicity. The outer measure bounds the strict small-gap event. -/
def LLA (P : DisorderLaw) (γ ν C : ℝ) : Prop :=
  ∀ (o : ℤ) (n : ℕ) (δ : ℝ), 0 < δ →
    law P {ω | ¬ HeavyTail.HasGap (boxHam γ ω o n) δ} ≤ ENNReal.ofReal (δ ^ ν * C ^ n)

/-- Choosing the physical gap scale gives any prescribed geometric price
`q^n` for a box of width `n`. -/
theorem LLA.law_small_gap {P : DisorderLaw} {γ ν C q : ℝ}
    (h : LLA P γ ν C) (hν : 0 < ν) (hC : 0 < C) (hq : 0 < q) (o : ℤ) (n : ℕ) :
    law P {ω | ¬ HeavyTail.HasGap (boxHam γ ω o n) ((q / C) ^ ((n : ℝ) / ν))} ≤
      ENNReal.ofReal (q ^ n) := by
  have hbase : 0 < q / C := div_pos hq hC
  refine (h o n _ (Real.rpow_pos_of_pos hbase _)).trans_eq ?_
  rw [← Real.rpow_mul hbase.le, div_mul_cancel₀ _ hν.ne', Real.rpow_natCast,
    ← mul_pow, div_mul_cancel₀ _ hC.ne']

/-- At zero transverse coupling the identity frame is exact, with vanishing
tails at every radius and no level-attraction hypothesis. -/
theorem isPLAIOMLocalized_zero (P : DisorderLaw) :
    IsPLAIOMLocalized (law P) (hamiltonian 0) 1 := by
  refine ⟨{ ξ := 1, K := 0, α := 1, β := 1, ξ_pos := one_pos, α_pos := one_pos,
            β_pos := one_pos, β_le_one := le_rfl, U := fun _ _ => 1,
            D := fun L ω => bareDiagonal ω 0 L, diagonal := fun _ _ => isDiag_diagonal _,
            ε := fun _ => 0, ε_tendsto := tendsto_const_nhds,
            approx := ?_, tail_bound := ?_ }, rfl⟩
  · intro L
    apply Filter.Eventually.of_forall
    intro ω
    simp [hamiltonian, boxHam_zero, Imbrie.inEigenbasis, opNorm]
  · intro L i M hM
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro ω ⟨a, r, hlt⟩
    rw [tail_one, mul_zero] at hlt
    exact (not_lt.mpr hM.le hlt).elim

/-- Stronger stretched-exponential target. The working target is QAStatement in Quasi.lean. -/
def PAStatement (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ →
    LLA P γ ν C → ∃ β, IsPLAIOMLocalized (law P) (hamiltonian γ) β

end ImbrieModel
