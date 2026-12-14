import Mathlib

/-! Spatial indexing of the one-particle orbitals of an open chain. -/

open Finset
noncomputable section
namespace Anderson

/-- Squared orbital amplitudes. Rows are orbitals and columns are sites. -/
structure OrbitalMass (L : ℕ) where
  weight : Fin L → Fin L → ℝ
  nonneg : ∀ k x, 0 ≤ weight k x
  row : ∀ k, ∑ x, weight k x = 1
  col : ∀ x, ∑ k, weight k x = 1

namespace OrbitalMass
variable {L : ℕ} (p : OrbitalMass L)

def mass (k : Fin L) (s : Finset (Fin L)) : ℝ := ∑ x ∈ s, p.weight k x

theorem mass_nonneg (k : Fin L) (s : Finset (Fin L)) : 0 ≤ p.mass k s :=
  Finset.sum_nonneg fun x _ => p.nonneg k x

theorem mass_mono (k : Fin L) {s t : Finset (Fin L)} (h : s ⊆ t) :
    p.mass k s ≤ p.mass k t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => p.nonneg k x

theorem mass_add_compl (k : Fin L) (s : Finset (Fin L)) :
    p.mass k s + p.mass k sᶜ = 1 := by
  simpa [mass, ← p.row k] using Finset.sum_add_sum_compl s (p.weight k)

theorem sum_mass (s : Finset (Fin L)) : ∑ k, p.mass k s = s.card := by
  simp only [mass, Finset.sum_comm (s := Finset.univ) (t := s), p.col, sum_const, nsmul_eq_mul,
    mul_one]

/-- A cut is a candidate median if at least half the orbital is to its left. -/
private def candidates (k : Fin L) : Finset (Fin L) :=
  univ.filter fun x => 1 / 2 ≤ p.mass k (Iic x)

private theorem candidates_nonempty (k : Fin L) : (p.candidates k).Nonempty := by
  let last : Fin L := ⟨L-1, by have := k.isLt; omega⟩
  have hall : Iic last = univ := by
    ext j
    simp only [mem_Iic, mem_univ, iff_true]
    change j.val ≤ L-1
    have := j.isLt
    omega
  refine ⟨last, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [hall]
  norm_num [mass, p.row]

def median (k : Fin L) : Fin L := (p.candidates k).min' (p.candidates_nonempty k)

theorem median_le_iff (k s : Fin L) : p.median k ≤ s ↔ 1 / 2 ≤ p.mass k (Iic s) := by
  constructor
  · intro h
    have hm := (mem_filter.mp ((p.candidates k).min'_mem (p.candidates_nonempty k))).2
    exact hm.trans (p.mass_mono k (Finset.Iic_subset_Iic.mpr h))
  · intro h
    exact Finset.min'_le (p.candidates k) s (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Rank-to-orbital bijection, with ties broken by the original orbital index. -/
def labeling : Equiv.Perm (Fin L) := Tuple.sort p.median

theorem ordered_medians : Monotone (p.median ∘ p.labeling) := Tuple.monotone_sort _

theorem rank_lt_count_iff (i s : Fin L) :
    i.val < (univ.filter (fun j => p.median (p.labeling j) ≤ s)).card ↔
    p.median (p.labeling i) ≤ s :=
  Tuple.lt_card_le_iff_apply_le_of_monotone p.ordered_medians

/-- Long-time mean squared transition probability for a simple spectrum. -/
def overlap (x y : Fin L) : ℝ := ∑ k, p.weight k x * p.weight k y

theorem half_mass_pointwise (k x : Fin L) (s : Finset (Fin L)) (h : 1/2 ≤ p.mass k s) :
    p.weight k x ≤ 2 * ∑ y ∈ s, p.overlap x y := by
  have hle (y : Fin L) : p.weight k x * p.weight k y ≤ p.overlap x y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (p.nonneg j x) (p.nonneg j y)) (mem_univ k)
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ s) => hle y)
  rw [← Finset.mul_sum] at hsum
  change 1/2 ≤ ∑ y ∈ s, p.weight k y at h
  nlinarith [mul_nonneg (p.nonneg k x) (sub_nonneg.mpr h)]

/-- If each selected orbital has half its mass in S, its count is bounded by
the number of available sites in T, plus the overlap from S to the exterior of T.
Taking T to include a buffer around a cut gives the median-count estimate. -/
theorem count_le_card_add_overlap (g s t : Finset (Fin L))
    (h : ∀ k ∈ g, 1/2 ≤ p.mass k s) :
    (g.card : ℝ) ≤ t.card + 2 * ∑ x ∈ s, ∑ y ∈ tᶜ, p.overlap x y := by
  have sum_le_all (f : Fin L → ℝ) (hf : ∀ k, 0 ≤ f k) :
      ∑ k ∈ g, f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun k _ _ => hf k
  have near := sum_le_all (fun k => p.mass k t) (fun k => p.mass_nonneg k t)
  rw [p.sum_mass] at near
  have far (y : Fin L) : ∑ k ∈ g, p.weight k y ≤ 2 * ∑ x ∈ s, p.overlap x y := by
    calc
      _ ≤ ∑ k ∈ g, 2 * (p.mass k s * p.weight k y) := by
        apply Finset.sum_le_sum
        intro k hk
        nlinarith [mul_nonneg (p.nonneg k y) (sub_nonneg.mpr (h k hk))]
      _ ≤ ∑ k, 2 * (p.mass k s * p.weight k y) :=
        sum_le_all _ fun k => by positivity [p.mass_nonneg k s, p.nonneg k y]
      _ = _ := by
        simp only [mass, Finset.sum_mul, ← Finset.mul_sum, overlap]
        congr 1
        rw [Finset.sum_comm]
  calc
    (g.card : ℝ) = ∑ k ∈ g, (p.mass k t + p.mass k tᶜ) := by simp [p.mass_add_compl]
    _ = (∑ k ∈ g, p.mass k t) + ∑ y ∈ tᶜ, ∑ k ∈ g, p.weight k y := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ t.card + ∑ y ∈ tᶜ, (2 * ∑ x ∈ s, p.overlap x y) :=
      add_le_add near (Finset.sum_le_sum fun y _ => far y)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

end OrbitalMass
end Anderson
