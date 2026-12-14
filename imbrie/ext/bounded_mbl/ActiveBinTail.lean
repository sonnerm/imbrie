import Mathlib

/-! # A summable squared kernel on separated integer energy bins -/

open Finset
namespace BoundedMBL

/-- The one-sided tail starts at 17. The finite remainder keeps the induction telescoping. -/
private theorem inv_sq_tail_range (n : ℕ) :
    ∑ k ∈ range n, (((k : ℝ)+17)⁻¹)^2 ≤ 1/16-((n : ℝ)+16)⁻¹ := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h16 : 0 < (n : ℝ)+16 := by positivity
    have h17 : 0 < (n : ℝ)+17 := by positivity
    have step : (((n : ℝ)+17)⁻¹)^2 ≤ ((n : ℝ)+16)⁻¹-((n : ℝ)+17)⁻¹ := by
      field_simp
      nlinarith
    rw [show (n : ℝ)+1+16 = n+17 by ring]
    linarith

/-- A volume-independent reciprocal-square sum over all bins at distance at least 17. -/
theorem sum_inv_sq_far_bins (B : Finset ℤ) (z : ℤ) :
    ∑ u ∈ B.filter (fun u => 17 ≤ |z-u|), ((((z-u : ℤ) : ℝ)⁻¹)^2) ≤ 1/8 := by
  let M := ∑ u ∈ B, (z-u).natAbs
  let S := range (M+1)
  let L (k : ℕ) := z-((k : ℤ)+17)
  let R (k : ℕ) := z+((k : ℤ)+17)
  let f (u : ℤ) := ((((z-u : ℤ) : ℝ)⁻¹)^2)
  have covered : B.filter (fun u => 17 ≤ |z-u|) ⊆ S.image L ∪ S.image R := by
    intro u hu
    obtain ⟨hB, hfar⟩ := mem_filter.mp hu
    have bound : (z-u).natAbs ≤ M := single_le_sum (fun i _ => Nat.zero_le (z-i).natAbs) hB
    have hcast := Int.natCast_natAbs (z-u)
    let k := (z-u).natAbs-17
    have hs : k ∈ S := by simpa [S,k] using (show (z-u).natAbs-17 < M+1 by omega)
    have hk : (k : ℤ)+17 = |z-u| := by dsimp [k]; omega
    by_cases h : 0 ≤ z-u
    · apply mem_union_left
      exact mem_image.mpr ⟨k,hs,by dsimp [L]; rw [hk,abs_of_nonneg h]; omega⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨k,hs,by dsimp [R]; rw [hk,abs_of_neg (lt_of_not_ge h)]; omega⟩
  have disj : Disjoint (S.image L) (S.image R) := by
    apply disjoint_left.mpr
    intro u hL hR
    obtain ⟨k,_,rfl⟩ := mem_image.mp hL
    obtain ⟨j,_,eq⟩ := mem_image.mp hR
    dsimp [L,R] at eq
    omega
  have injL : Set.InjOn L ↑S := by intro i _ j _ eq; dsimp [L] at eq; omega
  have injR : Set.InjOn R ↑S := by intro i _ j _ eq; dsimp [R] at eq; omega
  have fl (k : ℕ) : f (L k) = (((k : ℝ)+17)⁻¹)^2 := by simp [f,L]
  have fr (k : ℕ) : f (R k) = (((k : ℝ)+17)⁻¹)^2 := by simp [f,R]; ring
  change ∑ u ∈ B.filter _, f u ≤ _
  calc
    _ ≤ ∑ u ∈ S.image L ∪ S.image R, f u :=
      sum_le_sum_of_subset_of_nonneg covered (fun u _ _ => sq_nonneg _)
    _ = (∑ k ∈ S, (((k : ℝ)+17)⁻¹)^2) + ∑ k ∈ S, (((k : ℝ)+17)⁻¹)^2 := by
      rw [sum_union disj, sum_image injL, sum_image injR]
      simp only [fl,fr]
    _ ≤ _ := by
      have tail := inv_sq_tail_range (M+1)
      have rem : 0 ≤ (((M+1 : ℕ) : ℝ)+16)⁻¹ := by positivity
      dsimp [S]
      linarith

end BoundedMBL
