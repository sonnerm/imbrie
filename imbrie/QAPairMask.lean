import imbrie.QAPairData

/-! # A physical hard mask only needs transverse bounds inside the chain -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {L : ℕ} {τ : ℝ} {μ : ℤ → Bool} {Q : Finset ℤ}

def PhysicalMask (τ : ℝ) (μ : ℤ → Bool) (Q : Finset ℤ) (w : QPT2Cat.crd Q → ℝ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → |transverse (QPT2Cat.ofSample Q w) i| ≤ 1 ∧
    (μ i = true → τ ≤ |transverse (QPT2Cat.ofSample Q w) i|)

theorem PhysicalMask.splice {x y : QPT2Cat.crd Q → ℝ}
    (hx : PhysicalMask τ μ Q x) (hy : PhysicalMask τ μ Q y) (k : QPT2Cat.crd Q) :
    PhysicalMask τ μ Q (Function.update x k (y k)) := by
  intro i hi
  have h : transverse (QPT2Cat.ofSample Q (Function.update x k (y k))) i =
      transverse (QPT2Cat.ofSample Q x) i ∨
      transverse (QPT2Cat.ofSample Q (Function.update x k (y k))) i =
        transverse (QPT2Cat.ofSample Q y) i := by
    simp only [transverse, QPT2Cat.ofSample]
    split
    next hm =>
      by_cases he : (⟨(i,1), QPT2Cat.mem_crd hm 1⟩ : QPT2Cat.crd Q) = k
      · exact Or.inr (by rw [he, Function.update_self])
      exact Or.inl (Function.update_of_ne he _ _)
    next => exact Or.inl rfl
  rcases h with h|h
  · rw [h]; exact hx i hi
  · rw [h]; exact hy i hi

theorem PhysicalMask.lower {w : QPT2Cat.crd Q → ℝ} (hw : PhysicalMask τ μ Q w)
    (a : I1ZRoster.RT L) (ha : QULa.HardRT μ 0 a) (h0 : 0 ≤ a.visit.lo) :
    τ ≤ rad 0 (QPT2Cat.ofSample Q w) a.visit := by
  have hh : a.visit.lo ≤ a.visit.hi := by unfold Ival.hi; omega
  have hu : μ a.visit.lo = true := by simpa using ha a.visit.lo le_rfl hh
  exact ((hw _ h0).2 hu).trans (QUJetOcc.abs_transverse_le_radius _
    (QUJetOcc.mem_sites (by rw [QUJetOcc.box_mem_iff, sub_zero]; exact ⟨le_rfl,hh⟩)))

end QAPair
