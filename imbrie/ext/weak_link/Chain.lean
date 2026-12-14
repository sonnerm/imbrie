import imbrie.ext.weak_link.Model

/-!
Shared definitions for the block decomposition of the weak-link chain:
a chain Hamiltonian with general parameters, the Hamiltonian of an interval of the
chain, and tensor products of block operators along a `Composition`.
-/

open MBL

noncomputable section

namespace WeakLink

/-- An open chain of `m` sites with fields `f`, bond strengths `c` and exchanges `e`. -/
def chainHam (m : ℕ) (f : ℕ → Fin 3 → ℝ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) : Op m :=
  ∑ i : Fin m,
    ((∑ α : Fin 3, (f i.val α : ℂ) • siteOp i (pauli α)) +
      if h : i.val + 1 < m then
        (c i.val : ℂ) •
          ∑ α : Fin 3, (e i.val α : ℂ) •
            (siteOp i (pauli α) * siteOp ⟨i.val + 1, h⟩ (pauli α))
      else 0)

theorem hamiltonian_eq_chainHam (L : ℕ) (ω : Disorder) :
    hamiltonian L ω =
      chainHam L (field ω) (fun i => coupling (bondVar ω i)) (exchange ω) := rfl

/-- The Hamiltonian of the sites `o, …, o+m-1`, with all bonds between them. -/
def intervalHam (ω : Disorder) (o m : ℕ) : Op m :=
  chainHam m (fun k => field ω (o + k)) (fun k => coupling (bondVar ω (o + k)))
    (fun k => exchange ω (o + k))

/-- The term of the bond `(j, j+1)` in a chain of `L` sites (zero if `j+1 ≥ L`). -/
def bondTerm (L : ℕ) (c : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) (j : ℕ) : Op L :=
  if h : j + 1 < L then
    (c j : ℂ) • ∑ α : Fin 3, (e j α : ℂ) •
      (siteOp ⟨j, by omega⟩ (pauli α) * siteOp ⟨j + 1, h⟩ (pauli α))
  else 0

/-- The restriction of a configuration to the `i`-th block of a composition. -/
def blockRes {L : ℕ} (c : Composition L) (i : Fin c.length) (s : Config L) :
    Config (c.blocksFun i) :=
  fun k => s (c.embedding i k)

/-- The tensor product of operators on the blocks of a composition. -/
def tensor {L : ℕ} (c : Composition L) (x : ∀ i : Fin c.length, Op (c.blocksFun i)) : Op L :=
  Matrix.of fun s t => ∏ i, x i (blockRes c i s) (blockRes c i t)

/-- An operator on the `i`-th block, acting as the identity on the other blocks. -/
def blockOp {L : ℕ} (c : Composition L) (i : Fin c.length) (x : Op (c.blocksFun i)) : Op L :=
  tensor c (Function.update (fun j => (1 : Op (c.blocksFun j))) i x)

end WeakLink
