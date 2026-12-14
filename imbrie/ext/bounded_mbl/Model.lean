import imbrie.ext.Definitions
import imbrie.ext.weak_link.Model
import imbrie.ext.anderson.Majorana
import imbrie.ext.common.SiteOps

/-!
# Interacting chain with bounded on-site disorder and constant hopping

Open chain of `L` spins-1/2, sites `0, …, L-1`:

  `H_L = ∑_i h_i σ^z_i + ∑_i [ J (σ^x_i σ^x_{i+1} + σ^y_i σ^y_{i+1}) + Δ σ^z_i σ^z_{i+1} ]`

with `h_i` independent and uniform on `[-1, 1]`, and constants `J` (hopping) and `Δ`
(interaction). In fermion language this is the Anderson chain with hopping `2J` and a
nearest-neighbour density interaction; `Δ = 0` is the free Anderson chain of `anderson/`.

This file states

* `BoundedMBL.LLA`: the level-spacing hypothesis "limited level attraction" for the
  Hamiltonians of all intervals of the chain;
* `BoundedMBL.Statement`: the target, localization at small hopping conditional on `LLA`.

`Statement` is not proved. See `bounded_mbl/README.md` for the plan and its status.
-/

open MeasureTheory MBL
open scoped ENNReal

noncomputable section

namespace BoundedMBL

/-- One uniform variable per site: the field. -/
abbrev Disorder := ℕ → ℝ

/-- The law of the disorder: independent fields, uniform on `[-1, 1]`. -/
def law : Measure Disorder := Measure.infinitePi (fun _ : ℕ => WeakLink.unif)

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => WeakLink.unif)))

/-- Hopping on the pair `(i, j)`: `σ^x_i σ^x_j + σ^y_i σ^y_j`. -/
def hop {m : ℕ} (i j : Fin m) : Op m :=
  siteOp i (pauli 0) * siteOp j (pauli 0) + siteOp i (pauli 1) * siteOp j (pauli 1)

/-- Interaction on the pair `(i, j)`: `σ^z_i σ^z_j`. -/
def zz {m : ℕ} (i j : Fin m) : Op m := siteOp i (pauli 2) * siteOp j (pauli 2)

/-- An open chain of `m` sites with fields `h`, hopping `J` and interaction `Δ`. -/
def chainHam (J Δ : ℝ) (m : ℕ) (h : ℕ → ℝ) : Op m :=
  ∑ i : Fin m,
    ((h i.val : ℂ) • siteOp i (pauli 2) +
      if hi : i.val + 1 < m then
        (J : ℂ) • hop i ⟨i.val + 1, hi⟩ + (Δ : ℂ) • zz i ⟨i.val + 1, hi⟩
      else 0)

/-- The Hamiltonian on `L` sites. -/
def hamiltonian (J Δ : ℝ) (L : ℕ) (ω : Disorder) : Op L := chainHam J Δ L ω

/-- The Hamiltonian of the sites `o, …, o+m-1`, with all bonds between them. -/
def boxHam (J Δ : ℝ) (ω : Disorder) (o m : ℕ) : Op m := chainHam J Δ m fun k => ω (o + k)

theorem hamiltonian_eq_boxHam (J Δ : ℝ) (L : ℕ) (ω : Disorder) :
    hamiltonian J Δ L ω = boxHam J Δ ω 0 L := by
  simp [hamiltonian, boxHam]

/-! ### Hermiticity -/

theorem isHermitian_real_smul {m : ℕ} (r : ℝ) {A : Op m} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_siteOp_pauli {m : ℕ} (i : Fin m) (a : Fin 3) :
    (siteOp i (pauli a)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← Matrix.star_eq_conjTranspose, Anderson.star_siteOp, Anderson.star_pauli]

theorem isHermitian_pair {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a : Fin 3) :
    (siteOp i (pauli a) * siteOp j (pauli a)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, (isHermitian_siteOp_pauli i a).eq,
    (isHermitian_siteOp_pauli j a).eq]
  exact (Anderson.siteOp_commute hij _ _).symm

theorem hop_isHermitian {m : ℕ} {i j : Fin m} (hij : i ≠ j) : (hop i j).IsHermitian :=
  (isHermitian_pair hij 0).add (isHermitian_pair hij 1)

theorem zz_isHermitian {m : ℕ} {i j : Fin m} (hij : i ≠ j) : (zz i j).IsHermitian :=
  isHermitian_pair hij 2

theorem chainHam_isHermitian (J Δ : ℝ) (m : ℕ) (h : ℕ → ℝ) :
    (chainHam J Δ m h).IsHermitian := by
  unfold chainHam Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsite := isHermitian_real_smul (h i.val) (isHermitian_siteOp_pauli i 2)
  by_cases hi : i.val + 1 < m
  · have hne : i ≠ (⟨i.val + 1, hi⟩ : Fin m) := by
      intro hij
      have := congrArg Fin.val hij
      simp at this
    simp only [hi, ↓reduceDIte]
    exact (hsite.add ((isHermitian_real_smul J (hop_isHermitian hne)).add
      (isHermitian_real_smul Δ (zz_isHermitian hne)))).eq
  · simp only [hi, ↓reduceDIte]
    exact (hsite.add Matrix.isHermitian_zero).eq

theorem boxHam_isHermitian (J Δ : ℝ) (ω : Disorder) (o m : ℕ) :
    (boxHam J Δ ω o m).IsHermitian :=
  chainHam_isHermitian _ _ _ _

/-! ### Level spacing -/

/-- The eigenvalues of the Hamiltonian of the interval `o, …, o+m-1`, labelled by
configurations through Mathlib's labelling of eigenvalues (with multiplicity). -/
def boxEig (J Δ : ℝ) (ω : Disorder) (o m : ℕ) : Config m → ℝ :=
  (boxHam_isHermitian J Δ ω o m).eigenvalues

/-- All `2^m` levels of the interval `o, …, o+m-1` are at least `δ` apart. -/
def BoxSep (J Δ : ℝ) (ω : Disorder) (o m : ℕ) (δ : ℝ) : Prop :=
  ∀ u u' : Config m, u ≠ u' → δ ≤ |boxEig J Δ ω o m u - boxEig J Δ ω o m u'|

/-- **Limited level attraction** `LLA(ν, C)` (Imbrie): for every interval of `n` sites
and every `δ > 0`, the minimum level spacing is below `δ` with probability at most
`δ^ν C^n`. The measure is applied to the set as it stands (outer measure), so no
measurability is asserted. -/
def LLA (J Δ ν C : ℝ) : Prop :=
  ∀ (o n : ℕ) (δ : ℝ), 0 < δ →
    law {ω | ¬ BoxSep J Δ ω o n δ} ≤ ENNReal.ofReal (δ ^ ν * C ^ n)

/-- **Target (not proved).** For every interaction `Δ` and every `ν > 0`, `C`, there is
`J₀ > 0` such that for hopping `|J| ≤ J₀`, limited level attraction implies exponential
LIOM localization of the ensemble. -/
def Statement : Prop :=
  ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
    LLA J Δ ν C → IsLIOMLocalized law (hamiltonian J Δ)

/-- **Working target (not proved).** As `Statement`, with stretched-exponential tails
`e^{-(r/ξ)^β}` for some `0 < β ≤ 1`. The plan in `bounded_mbl/PROOF.md` aims at this
statement: nested rare resonant regions make a stretched exponential the natural
conclusion, see the section "Why stretched" there. -/
def PStatement : Prop :=
  ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
    LLA J Δ ν C → ∃ β, IsPLIOMLocalized law (hamiltonian J Δ) β

end BoundedMBL
