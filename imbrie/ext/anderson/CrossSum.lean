import imbrie.ext.anderson.OneParticle

/-! The deterministic majorant for the spin tails of the Anderson dressing. -/

noncomputable section
namespace Anderson

/-- Total absolute weight of the orbital matrix `W` (rows are sites, columns
are orbitals) that crosses from one side of site `i` to a site at distance
more than `r` on the other side. The first sum collects the sites `j` to the
right of the ball, the second those to its left. -/
def crossSum {L : ℕ} (W : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) (r : ℕ) : ℝ :=
  4 * (∑ j : Fin L, if i.val + r < j.val then
        ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, |W x l| else 0) +
  4 * (∑ j : Fin L, if j.val + r < i.val then
        ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, |W k x| else 0)

end Anderson
