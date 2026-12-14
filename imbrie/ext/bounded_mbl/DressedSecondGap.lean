import imbrie.ext.bounded_mbl.DressedIslandForm

/-! # Physical comparison for the repaired diagonal -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

theorem islandDiagonal_short (F : Region L) (J Δ : ℝ) (ω : Disorder) :
    (islandDiagonal F J Δ ω).short 12 = islandDiagonal F J Δ ω := by
  let D := islandDiagonal F J Δ ω
  have eq (I) : (D.short 12).term I = D.term I := by
    by_cases h : (D.region I).card < 12
    · simp [Interaction.short,Interaction.select,h]
    · have z : D.term I=0 := by
        by_contra nz
        exact h (Nat.lt_of_le_of_lt ((islandDiagonal_local F J Δ ω).2.2 I nz) (by decide))
      simp [Interaction.short,Interaction.select,z]
  have ext {A B : Interaction L (Region L)} (hr : A.region=B.region) (ht : ∀ j, A.term j=B.term j) : A=B := by
    cases A; cases B; congr 1; exact funext ht
  exact ext rfl eq

/-- On a passing box of radius `r+16` (with the physical test's extra
boundary sites), every transition on the radius-`r` ball has a dressed
gap. The comparison is uniform in the first mask and its dependence on
the disorder. -/
theorem islandDiagonal_gap (F : Region L) (J Δ : ℝ) (ω : Disorder) (i : Fin L) (r : ℕ)
    {g : ℝ} (hg : 0<g)
    (box : BoxSep J Δ ω (residualStart i (r+16)) (residualLength i (r+16)) g)
    (s t : Config L) (ne : s≠t) (agree : ∀ j ∉ ball i r, s j=t j) :
    let D := islandDiagonal F J Δ ω
    g/4-2*((2*(r+12)+1 : ℕ)*(Real.exp 8*(9*(4*Real.exp 2*|J|)))) ≤ |D.energy s-D.energy t| := by
  let D := islandDiagonal F J Δ ω
  let S := dimerFrame F J Δ ω
  let c := islandPartition (isolatedDimers F)
  let T := isolatedDimers F
  let K := reservedPairs J (Finset.univ \ T)
  let R := dimerTransport F J Δ ω K
  have extra : boxHam J Δ ω 0 L=partialHam J Δ ω 0 T+K.total := by
    rw [boxHam_eq_zero_add_hopping,partialHam,add_assoc]
    congr 1
    rw [show (∑ j∈T, cutBond J 0 j) = ∑ j, if j∈T then cutBond J 0 j else 0 by
      rw [← Finset.sum_filter]; simp]
    change _ = _ + ∑ j, if j∈Finset.univ \ T then cutBond J 0 j else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : j∈T <;> simp [h]
  have form : inEigenbasis S (boxHam J Δ ω 0 L)=diagonal (fun s => (D.energy s : ℂ))+∑ j, R.term j := by
    rw [← (islandDiagonal_local F J Δ ω).1.total_eq,extra,islandDiagonal_total]
    have eq : R.total=inEigenbasis S K.total := islandTransport_total ..
    change _ = _ + R.total
    rw [eq]; simp only [S,T,inEigenbasis,mul_add,add_mul]
  have fwd (k : Fin L) (P) : MFI.SupportedOn (ball k 4) (inEigenbasis S (siteOp k P)) := by
    let B := HeavyTail.blockSites c (c.index k)
    have hk : k∈B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have localOp : MFI.SupportedOn B (siteOp k P) := fun j hj Q => Anderson.siteOp_commute
      (show j≠k from fun eq => hj (eq.symm ▸ hk)) Q P
    apply ((islandFrame_spec T J Δ ω).2.1 B (block_closed c _) _ localOp).mono
    intro j hj
    by_contra far
    exact WeakLink.index_ne_of_notMem_ball c 4 4 (dimer_lengths F) le_rfl k j far (Finset.mem_filter.mp hj).2.symm
  have sub : ball i r ⊆ ball i (r+12) := by intro j hj; simp [ball] at hj ⊢; omega
  have loc := D.short_local (islandDiagonal_local F J Δ ω).2.1 i r 12
  rw [show D.short 12=D from islandDiagonal_short ..] at loc
  have gap := BoxSep.dressed_transition_gap (o := 0) (p := r+16) i (by simpa using box) hg S sub loc
    (fun X hx => spread_inverse fwd hx) R.region R.supported form ne agree
  have bound : R.Bounded 1 (Real.exp 8*(9*(4*Real.exp 2*|J|))) := by
    have h := islandTransport_bound (islandPartition T) (islandFrame_spec T J Δ ω).2.1 K 4
      (dimer_lengths F) (by positivity) (reservedPairs_bounded J _) (reservedPairs_intervals J _)
    simpa only [R,dimerTransport,T,show (2*(4:ℕ):ℝ)=8 by norm_num,show (8:ℝ)+1=9 by norm_num] using h
  have touch := Interaction.touching_norm (by norm_num : (0:ℝ)≤1) bound (ball i (r+12))
  have sz : ((ball i (r+12)).card:ℝ)≤((2*(r+12)+1:ℕ):ℝ) := by exact_mod_cast MFI.card_ball_le i (r+12)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (touch.trans (mul_le_mul_of_nonneg_right sz (by positivity))) (by norm_num : (0:ℝ)≤2)) _).trans gap

end BoundedMBL
