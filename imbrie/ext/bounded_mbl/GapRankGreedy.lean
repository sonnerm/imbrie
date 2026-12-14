import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Extracting an independent set that pays for a weighted product

A lower bound on the rank of every subset gives the same lower bound
on the fraction of any nonnegative additive weight. The induction
subtracts the smallest weight and extends a basis at that last level. -/

noncomputable section
namespace BoundedMBL.GapRankExtension
variable {ι : Type*} [DecidableEq ι]

theorem exists_heavy_independent (ok : Finset ι → Prop) (empty : ok ∅)
    {b : ℝ} (extend : ∀ S I : Finset ι, I ⊆ S → ok I →
      ∃ B ⊆ S, I ⊆ B ∧ ok B ∧ b*(S.card:ℝ)≤(B.card:ℝ))
    (S : Finset ι) (w : ι → ℝ) (nn : ∀ i∈S, 0≤w i) :
    ∃ B ⊆ S, ok B ∧ b*(∑ i∈S, w i)≤∑ i∈B, w i := by
  classical
  induction S using Finset.strongInduction generalizing w with
  | H S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨m,hm,least⟩ := S.exists_min_image w h
      let v i := w i-w m
      have vn i (hi : i∈S) : 0≤v i := sub_nonneg.mpr (least i hi)
      obtain ⟨I,hI,oi,weight⟩ := ih (S.erase m) (Finset.erase_ssubset hm) v
        (fun i hi => vn i (Finset.mem_of_mem_erase hi))
      obtain ⟨B,hB,ib,ob,card⟩ := extend S I (hI.trans (Finset.erase_subset ..)) oi
      refine ⟨B,hB,ob,?_⟩
      have grow := Finset.sum_le_sum_of_subset_of_nonneg ib (fun i hi _ => vn i (hB hi))
      have all (T : Finset ι) : (∑ i∈T, w i)=(∑ i∈T, v i)+(T.card:ℝ)*w m := by
        rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (sub_add_cancel (w i) (w m)).symm
      have erased : (∑ i∈S.erase m, v i)=(∑ i∈S, v i) := by
        have e := Finset.sum_erase_add (s:=S) v hm
        simpa [v] using e
      rw [erased] at weight
      rw [all S,all B]
      linarith only [weight,grow,mul_le_mul_of_nonneg_right card (nn m hm)]
    · have eq := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      exact ⟨∅,Finset.Subset.rfl,empty,by simp⟩

end BoundedMBL.GapRankExtension
