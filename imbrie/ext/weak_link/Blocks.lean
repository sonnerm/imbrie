import imbrie.ext.weak_link.ChainHam
import imbrie.ext.weak_link.ResampleFinset
import imbrie.ext.weak_link.Eigen

/-!
Block energies of the weak-link chain: the eigenvalues of interval Hamiltonians,
their separation, the energies of the decoupled chain along a composition, and the
set of disorder coordinates (fields and internal exchanges) of an interval.
-/

open MBL

noncomputable section

namespace WeakLink

theorem intervalHam_isHermitian (ω : Disorder) (o m : ℕ) : (intervalHam ω o m).IsHermitian :=
  chainHam_isHermitian _ _ _ _

/-- The eigenvalues of the interval Hamiltonian, labelled by configurations of the
interval through Mathlib's labelling of eigenvalues. -/
def intervalEig (ω : Disorder) (o m : ℕ) : Config m → ℝ :=
  (intervalHam_isHermitian ω o m).eigenvalues

/-- All eigenvalues of the interval Hamiltonian are `γ`-separated. -/
def IntervalSep (ω : Disorder) (o m : ℕ) (γ : ℝ) : Prop :=
  ∀ u u' : Config m, u ≠ u' → γ ≤ |intervalEig ω o m u - intervalEig ω o m u'|

/-- The energy of the configuration `s` in the chain decoupled along `c`. -/
def blockEnergy {L : ℕ} (c : Composition L) (ω : Disorder) (s : Config L) : ℝ :=
  ∑ i : Fin c.length, intervalEig ω (c.sizeUpTo i) (c.blocksFun i) (blockRes c i s)

/-- The disorder coordinates of the interval `o, …, o+m-1` that enter its Hamiltonian
linearly: the three field components of each site and the three exchange components of
each internal bond. The bond variables are not included. -/
def intervalCoords (o m : ℕ) : Finset (ℕ × Fin 7) :=
  (Finset.range m ×ˢ ({0, 1, 2} : Finset (Fin 7))).image (fun p => (o + p.1, p.2)) ∪
  (Finset.range (m - 1) ×ˢ ({4, 5, 6} : Finset (Fin 7))).image (fun p => (o + p.1, p.2))

end WeakLink
