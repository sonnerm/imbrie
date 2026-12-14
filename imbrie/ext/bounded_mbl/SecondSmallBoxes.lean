import imbrie.ext.bounded_mbl.PhysicalDressedSecond

/-! # The second failure produces no new source in chains of at most two spins -/

open MBL Matrix MBL.Imbrie
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

theorem small_second_failure_zero {J Δ g d : ℝ} (hd : d≤g) (short : L≤2) (ω : Disorder)
    {r : ℕ} {j : Fin L} (bad : ¬secondPass J Δ d ω r j) (k : Fin L) :
    (sweepQuadratic J Δ g ω).term k=0 := by
  classical
  have st (i : Fin L) (p : ℕ) : residualStart i p=0 := by unfold residualStart; omega
  have ln (i : Fin L) (p : ℕ) : residualLength i p=L := by unfold residualLength; rw [st]; omega
  simp only [secondPass,st,ln] at bad
  apply sweepQuadratic_zero_of_generator
  by_cases valid : k.val+1<L
  · have fail : k∈failedMask J Δ g L ω := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,valid,?_⟩
      simp only [passingCore,id_eq,st,ln,zero_add]
      exact fun pass => bad (fun a b ne => hd.trans (pass a b ne))
    simp [fieldGenerator,fail]
  · by_cases fail : k∈failedMask J Δ g L ω
    · simp [fieldGenerator,fail]
    · ext a b; simp [fieldGenerator,fail,cutBond,valid,swGenerator]

theorem secondRejected_small_zero {J Δ g d : ℝ} (hd : d≤g) (short : L≤2)
    (F : Region L) (ω : Disorder) (j : Fin L) :
    (secondRejected (secondSource F J Δ g ω) J Δ d ω 11).term j=0 := by
  classical
  by_cases h : secondPass J Δ d ω 11 j
  · simp [secondRejected,select,h]
  · have eq : (secondSource F J Δ g ω).term j=0 := by
      change inEigenbasis _ ((sweepQuadratic J Δ g ω).term j)=0
      rw [small_second_failure_zero hd short ω h j]; simp [inEigenbasis]
    simp [secondRejected,select,h,offPart,difference,diagPart,eq,realDiag]

end BoundedMBL
