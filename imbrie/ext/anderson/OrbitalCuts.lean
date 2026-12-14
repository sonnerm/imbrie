import imbrie.ext.anderson.OneParticle

/-! Pointwise control of a spatially indexed orbital by the overlap kernel.
A cut between its assigned site and the observation site controls the mass
even if arbitrarily many orbitals have the same median. -/

noncomputable section
open Finset
namespace Anderson.OrbitalMass
variable {L : ℕ} (p : OrbitalMass L)

/-- Reordering orbitals preserves the normalization and completeness identities. -/
def relabel (e : Equiv.Perm (Fin L)) : OrbitalMass L where
  weight i := p.weight (e i)
  nonneg i := p.nonneg (e i)
  row i := p.row (e i)
  col x := (Equiv.sum_comp e (fun k => p.weight k x)).trans (p.col x)

theorem relabel_median (e : Equiv.Perm (Fin L)) (i : Fin L) :
    (p.relabel e).median i = p.median (e i) := by
  apply le_antisymm
  · exact ((p.relabel e).median_le_iff _ _).mpr ((p.median_le_iff _ _).mp le_rfl)
  · exact (p.median_le_iff _ _).mpr (((p.relabel e).median_le_iff _ _).mp le_rfl)

theorem relabel_overlap (e : Equiv.Perm (Fin L)) (x y : Fin L) :
    (p.relabel e).overlap x y = p.overlap x y :=
  Equiv.sum_comp e (fun k => p.weight k x * p.weight k y)

theorem overlap_nonneg (x y : Fin L) : 0 ≤ p.overlap x y :=
  sum_nonneg fun k _ => mul_nonneg (p.nonneg k x) (p.nonneg k y)

theorem weight_le_one (k x : Fin L) : p.weight k x ≤ 1 :=
  (Finset.single_le_sum (fun j _ => p.nonneg k j) (mem_univ x)).trans_eq (p.row k)

private theorem mass_right (k c : Fin L) (h : c < p.median k) :
    1 / 2 ≤ p.mass k (Ioi c) := by
  have hl := mt (p.median_le_iff k c).mpr h.not_ge
  have hs := p.mass_add_compl k (Iic c)
  have hcompl : (Iic c)ᶜ = Ioi c := by ext; simp
  rw [hcompl] at hs
  linarith

/-- An excess of at least one orbital forces a nonzero total overlap across a cut. -/
private theorem one_le_overlap (g s t : Finset (Fin L)) (hcard : g.card = t.card+1)
    (h : ∀ k ∈ g, 1/2 ≤ p.mass k s) :
    1 ≤ 2 * ∑ u ∈ s, ∑ v ∈ tᶜ, p.overlap u v := by
  have hh := p.count_le_card_add_overlap g s t h
  rw [hcard, Nat.cast_add_one] at hh
  linarith

private theorem weight_le_right_of_ordered (hm : Monotone p.median) (i x c : Fin L) :
    p.weight i x ≤ 2 * ((∑ y ∈ Iic c, p.overlap x y) +
      ∑ y ∈ Ioi c, ∑ z ∈ Iic i, p.overlap y z) := by
  have h₁ := sum_nonneg fun y (_ : y ∈ Iic c) => p.overlap_nonneg x y
  have h₂ := sum_nonneg fun y (_ : y ∈ Ioi c) =>
    sum_nonneg fun z (_ : z ∈ Iic i) => p.overlap_nonneg y z
  by_cases h : p.median i ≤ c
  · linarith [p.half_mass_pointwise i x (Iic c) ((p.median_le_iff _ _).mp h)]
  · have hg : (Ici i).card = (Ioi i).card+1 := by
      rw [Fin.card_Ioi, Fin.card_Ici]
      have := i.isLt
      omega
    have hh := p.one_le_overlap (Ici i) (Ioi c) (Ioi i) hg fun k hk =>
      p.mass_right k c ((lt_of_not_ge h).trans_le (hm (mem_Ici.mp hk)))
    have hcompl : (Ioi i)ᶜ = Iic i := by ext; simp
    rw [hcompl] at hh
    linarith [p.weight_le_one i x]

private theorem weight_le_left_of_ordered (hm : Monotone p.median) (i x c : Fin L) :
    p.weight i x ≤ 2 * ((∑ y ∈ Ioi c, p.overlap x y) +
      ∑ y ∈ Iic c, ∑ z ∈ Ici i, p.overlap y z) := by
  have h₁ := sum_nonneg fun y (_ : y ∈ Ioi c) => p.overlap_nonneg x y
  have h₂ := sum_nonneg fun y (_ : y ∈ Iic c) =>
    sum_nonneg fun z (_ : z ∈ Ici i) => p.overlap_nonneg y z
  by_cases h : c < p.median i
  · linarith [p.half_mass_pointwise i x (Ioi c) (p.mass_right i c h)]
  · have hg : (Iic i).card = (Iio i).card+1 := by
      simp [Fin.card_Iic, Fin.card_Iio]
    have hh := p.one_le_overlap (Iic i) (Iic c) (Iio i) hg fun k hk =>
      (p.median_le_iff _ _).mp ((hm (mem_Iic.mp hk)).trans (le_of_not_gt h))
    have hcompl : (Iio i)ᶜ = Ici i := by ext; simp
    rw [hcompl] at hh
    linarith [p.weight_le_one i x]

theorem weight_le_right_cut (i x c : Fin L) :
    p.weight (p.labeling i) x ≤ 2 * ((∑ y ∈ Iic c, p.overlap x y) +
      ∑ y ∈ Ioi c, ∑ z ∈ Iic i, p.overlap y z) := by
  have hm : Monotone (p.relabel p.labeling).median := by
    simpa only [Monotone, Function.comp_apply, p.relabel_median] using p.ordered_medians
  simpa only [relabel_overlap] using! (p.relabel p.labeling).weight_le_right_of_ordered hm i x c

theorem weight_le_left_cut (i x c : Fin L) :
    p.weight (p.labeling i) x ≤ 2 * ((∑ y ∈ Ioi c, p.overlap x y) +
      ∑ y ∈ Iic c, ∑ z ∈ Ici i, p.overlap y z) := by
  have hm : Monotone (p.relabel p.labeling).median := by
    simpa only [Monotone, Function.comp_apply, p.relabel_median] using p.ordered_medians
  simpa only [relabel_overlap] using! (p.relabel p.labeling).weight_le_left_of_ordered hm i x c

end Anderson.OrbitalMass
