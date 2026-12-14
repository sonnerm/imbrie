import imbrie.ext.weak_link.Blocks

/-!
Scales and events of the single-scale argument (see `PROOF.md`).

At length `L` a bond is cut when its bond variable is at most `cutLevel L` in absolute
value; such a bond is weaker than `epsLevel L`. The events `E1`, `E2`, `E3` say that
blocks are short, that short intervals have separated spectra, and that the decoupled
chain has a separated spectrum along every composition with short blocks.
-/

open MBL

noncomputable section

namespace WeakLink

/-- Bonds with `|l| ≤ cutLevel L` are cut at length `L`. -/
def cutLevel (L : ℕ) : ℝ := (4 * (Real.log L) ^ (1 / 3 : ℝ))⁻¹

/-- Upper bound for the strength of a cut bond. -/
def epsLevel (L : ℕ) : ℝ := Real.exp (-Real.exp (256 * (Real.log L) ^ (4 / 3 : ℝ)))

/-- The bond `(j, j+1)` is cut at length `L`. -/
def IsCut (L : ℕ) (ω : Disorder) (j : ℕ) : Prop := |bondVar ω j| ≤ cutLevel L

/-- Maximal block length at length `L`. -/
def blockLen (L : ℕ) : ℕ := ⌈16 * (Real.log L) ^ (4 / 3 : ℝ)⌉₊ + 1

/-- Separation of the spectrum of every short interval. -/
def gapLevel (L : ℕ) : ℝ :=
  (((L : ℝ) ^ 5 * 12 * (blockLen L : ℝ) * 2048 ^ blockLen L)⁻¹) ^ (4 ^ blockLen L)

/-- Separation of the spectrum of the decoupled chain. -/
def crossLevel (L : ℕ) : ℝ :=
  gapLevel L / (4 * 64 ^ blockLen L * 8 ^ L * (L : ℝ) ^ 2)

/-- Every window of `blockLen L` consecutive bonds inside the chain contains a cut bond. -/
def E1 (L : ℕ) (ω : Disorder) : Prop :=
  ∀ o : ℕ, o + blockLen L < L → ∃ j, o ≤ j ∧ j < o + blockLen L ∧ IsCut L ω j

/-- Every interval of length at most `blockLen L` has a `gapLevel L`-separated spectrum. -/
def E2 (L : ℕ) (ω : Disorder) : Prop :=
  ∀ o m : ℕ, 1 ≤ m → m ≤ blockLen L → o + m ≤ L → IntervalSep ω o m (gapLevel L)

/-- Along every composition with short blocks, the energies of the decoupled chain are
`crossLevel L`-separated. -/
def E3 (L : ℕ) (ω : Disorder) : Prop :=
  ∀ c : Composition L, (∀ i, c.blocksFun i ≤ blockLen L) →
    ∀ s s' : Config L, s ≠ s' →
      crossLevel L ≤ |blockEnergy c ω s - blockEnergy c ω s'|

/-- All disorder variables lie in `[-1, 1]`. -/
def Bounded (ω : Disorder) : Prop := ∀ j, |ω j| ≤ 1

end WeakLink
