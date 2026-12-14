import imbrie.FirstResonance

/-! # A first-scale collar estimate

Enlarging the resonant set by one lattice spacing may join separate runs.
A long covered interval forces a marked site in each disjoint triple.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ImbrieModel

def InFirstCollar (ε : ℝ) (ω : Disorder) (x : ℤ) : Prop :=
  ∃ j : Fin 3, SiteResonant ε ω (x - 1 + (j.val : ℤ))

/-- Bound for connectivity across an interval in the enlarged set. For arbitrary
lengths take the integer part of length / 3 and discard the leftover sites. -/
theorem law_first_collar_crossing_le (P : DisorderLaw) (ε : ℝ) (x : ℤ) (n : ℕ) :
    law P {ω | ∀ k : Fin (3*n), InFirstCollar ε ω (x + (k.val : ℤ))} ≤
      (3 * (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε))) ^ n := by
  classical
  let hit (f : Fin n → Fin 3) (j : Fin n) : ℤ := x + 3*(j.val : ℤ) + ((f j).val : ℤ)
  let S (f : Fin n → Fin 3) := Finset.univ.image (hit f)
  have card (f : Fin n → Fin 3) : (S f).card = n := by
    have inj : Function.Injective (hit f) := by
      intro j l h
      dsimp [hit] at h
      apply Fin.ext
      have hj := (f j).isLt
      have hl := (f l).isLt
      omega
    simp [S, Finset.card_image_of_injective _ inj]
  let E (f : Fin n → Fin 3) := {ω | ∀ i ∈ S f, SiteResonant ε ω i}
  have cover : {ω | ∀ k : Fin (3*n), InFirstCollar ε ω (x + (k.val : ℤ))} ⊆ ⋃ f, E f := by
    intro ω h
    have mid (j : Fin n) : ∃ t : Fin 3, SiteResonant ε ω (x + 3*(j.val : ℤ) + (t.val : ℤ)) := by
      have hj := j.isLt
      let k : Fin (3*n) := ⟨3*j.val+1, by omega⟩
      obtain ⟨t, ht⟩ := h k
      refine ⟨t, ?_⟩
      convert ht using 1
      dsimp [k]
      ring
    choose f hf using mid
    apply Set.mem_iUnion.mpr
    refine ⟨f, fun i hi => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hf j
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  let p := 4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε)
  calc
    _ ≤ ∑ _f : Fin n → Fin 3, p^n := Finset.sum_le_sum fun f _ => by
      simpa only [E, card, p] using law_sites_resonant_le P (S f) ε
    _ = _ := by simp [p, nsmul_eq_mul, mul_pow]

end ImbrieModel
