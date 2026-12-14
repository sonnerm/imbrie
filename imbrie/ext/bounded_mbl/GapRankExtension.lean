import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

/-! # Extending independent coefficient rows in a finite gap family -/

open Matrix
noncomputable section
namespace BoundedMBL.GapRankExtension

variable {ι τ : Type*} [Fintype τ]

/-- Surjectivity of the real gap-form evaluator restricted to selected rows. -/
def rowsOnto (A : Matrix ι τ ℝ) (B : Finset ι) : Prop :=
  Function.Surjective (fun x : τ → ℝ => fun i : B => ∑ j, A i j*x j)

theorem rowsOnto_iff_independent (A : Matrix ι τ ℝ) (B : Finset ι) :
    rowsOnto A B ↔ LinearIndepOn ℝ (fun i => A i) (↑B : Set ι) := by
  classical
  let M : Matrix B τ ℝ := fun i j => A i j
  change M.mulVec.Surjective ↔ LinearIndependent ℝ M.row
  rw [Matrix.mulVec_surjective_iff_rank_eq_card,Matrix.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank,eq_comm]

theorem rowsOnto_mono (A : Matrix ι τ ℝ) {I S : Finset ι} (sub : I ⊆ S) (onto : rowsOnto A S) :
    rowsOnto A I :=
  (rowsOnto_iff_independent A I).mpr (((rowsOnto_iff_independent A S).mp onto).mono sub)

/-- An independent set can be extended to span all rows in `S`. In
particular the extension is at least as large as any independent set
`K` of rows in `S`, so no nested choice of the rank witnesses is needed. -/
theorem rowsOnto_extension (A : Matrix ι τ ℝ) {I K S : Finset ι}
    (hIS : I ⊆ S) (hKS : K ⊆ S) (hI : rowsOnto A I) (hK : rowsOnto A K) :
    ∃ B ⊆ S, I ⊆ B ∧ rowsOnto A B ∧ K.card ≤ B.card := by
  classical
  let v : ι → τ → ℝ := fun i => A i
  have iIndep : LinearIndepOn ℝ v (↑I : Set ι) := (rowsOnto_iff_independent A I).mp hI
  have kIndep : LinearIndepOn ℝ v (↑K : Set ι) := (rowsOnto_iff_independent A K).mp hK
  have hsub : (↑I : Set ι) ⊆ (↑S : Set ι) := hIS
  let U := iIndep.extend hsub
  have hUS : U ⊆ (↑S : Set ι) := iIndep.extend_subset hsub
  have hIU : (↑I : Set ι) ⊆ U := iIndep.subset_extend hsub
  have f : U.Finite := S.finite_toSet.subset hUS
  let B := f.toFinset
  have hB : (↑B : Set ι)=U := f.coe_toFinset
  have bIndep : LinearIndepOn ℝ v (↑B : Set ι) := by
    rw [hB]
    exact iIndep.linearIndepOn_extend hsub
  have spanK : Submodule.span ℝ (v '' (↑K : Set ι)) ≤ Submodule.span ℝ (v '' (↑B : Set ι)) := by
    rw [hB,iIndep.span_image_extend_eq_span_image hsub]
    exact Submodule.span_mono (Set.image_mono hKS)
  have dim (T : Finset ι) (indep : LinearIndepOn ℝ v (↑T : Set ι)) :
      Module.finrank ℝ (Submodule.span ℝ (v '' (↑T : Set ι))) = T.card := by
    have eq : Set.range (fun i : T => v i) = v '' (↑T : Set ι) := by
      ext y
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a,a.property,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨a,ha⟩,rfl⟩
    have lin : LinearIndependent ℝ (fun i : T => v i) := indep
    rw [← eq]
    exact (linearIndependent_iff_card_eq_finrank_span.mp lin).symm.trans (Fintype.card_coe T)
  have size := Submodule.finrank_mono spanK
  rw [dim K kIndep,dim B bIndep] at size
  refine ⟨B,?_,?_,(rowsOnto_iff_independent A B).mpr bIndep,size⟩
  · intro a ha
    apply hUS
    rw [← hB]
    exact ha
  · intro a ha
    change a ∈ (↑B : Set ι)
    rw [hB]
    exact hIU ha

end BoundedMBL.GapRankExtension
