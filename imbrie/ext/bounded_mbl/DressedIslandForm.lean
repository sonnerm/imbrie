import imbrie.ext.bounded_mbl.DressedIslandGates

/-! # The local dressed diagonal and reserved pairs in the island frame -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

abbrev dimerFrame (F : Region L) := islandFrame (isolatedDimers F)

theorem dimer_lengths (F : Region L) : ∀ b, (islandPartition (isolatedDimers F)).blocksFun b ≤ 4 :=
  separated_dimer_blocks _ (fun _ hu _ hv => (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).1)

def dimerTransport {ι : Type} (F : Region L) (J Δ : ℝ) (ω : Disorder) (R : Interaction L ι) :=
  islandTransport (islandPartition (isolatedDimers F)) (islandFrame_spec _ J Δ ω).2.1 R 4 (dimer_lengths F)

def islandDiagonal (F : Region L) (J Δ : ℝ) (ω : Disorder) :=
  (dimerTransport F J Δ ω ((Interaction.physical 0 Δ ω 0 L).append
    (reservedPairs J (isolatedDimers F)))).diagPart.bySupport

def islandReserved (F : Region L) (J Δ : ℝ) (ω : Disorder) : Interaction L (Fin L) :=
  let A := reservedPairs J (F \ isolatedDimers F)
  let S := dimerFrame F J Δ ω
  { region := A.region, term := fun k => inEigenbasis S (A.term k)
    supported := fun k => by
      by_cases h : k ∈ F \ isolatedDimers F
      · exact (islandFrame_spec _ J Δ ω).2.1 _ (remaining_pair_closed F k h) _ (A.supported k)
      · simp only [A,reservedPairs,h,ite_false,inEigenbasis,mul_zero,zero_mul]
        exact fun _ _ _ => Commute.zero_right _ }

theorem islandDiagonal_total (F : Region L) (J Δ : ℝ) (ω : Disorder) :
    (islandDiagonal F J Δ ω).total=inEigenbasis (dimerFrame F J Δ ω) (partialHam J Δ ω 0 (isolatedDimers F)) := by
  let T := isolatedDimers F
  let S := dimerFrame F J Δ ω
  let X := inEigenbasis S (partialHam J Δ ω 0 T)
  have h : X.IsDiag := (islandFrame_spec T J Δ ω).1
  have herm : X.IsHermitian := isHermitian_inEigenbasis (partialHam_isHermitian ..)
  have eq : realDiag X=X := by
    ext s t
    by_cases e : s=t
    · subst t; simp only [realDiag,Matrix.diagonal_apply_eq]
      have self : IsSelfAdjoint (X s s) := herm.apply s s
      apply Complex.ext <;> simp [(Complex.im_eq_zero_iff_isSelfAdjoint _).mpr self]
    · simp [realDiag,Matrix.diagonal_apply_ne _ e,h e]
  rw [islandDiagonal,Interaction.bySupport_total,Interaction.diagPart_total,dimerTransport,islandTransport_total,
    Interaction.append_total]
  change realDiag (inEigenbasis S (boxHam 0 Δ ω 0 L + (∑ k, if k∈T then cutBond J 0 k else 0)))=X
  simpa [X,partialHam] using eq

theorem islandDiagonal_local (F : Region L) (J Δ : ℝ) (ω : Disorder) :
    let D := islandDiagonal F J Δ ω
    D.RealDiagonal ∧ D.Intervals ∧ ∀ I, D.term I≠0 → I.card≤11 := by
  intro D
  let A := (Interaction.physical 0 Δ ω 0 L).append (reservedPairs J (isolatedDimers F))
  have ints : A.Intervals := Interaction.intervals_append
    (Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl)) (reservedPairs_intervals J _)
  have padInts := islandTransport_intervals _ (islandFrame_spec (isolatedDimers F) J Δ ω).2.1 A 4 (dimer_lengths F) ints
  let P := dimerTransport F J Δ ω A
  refine ⟨grouped_diag P.diagPart_real,grouped_intervals (P.part_intervals padInts).1,?_⟩
  intro I nz
  obtain ⟨k,rfl,nk⟩ := Interaction.bySupport_witness P.diagPart I nz
  have non : A.term k≠0 := by
    intro z; apply nk; simp [P,dimerTransport,islandTransport,Interaction.diagPart,z,inEigenbasis,realDiag]
  change (pad 4 (A.region k)).card≤11
  apply (pad_card (ints k non) 4).trans
  have size : (A.region k).card≤3 := by
    cases k with
    | inl j => exact MFI.card_ball_le j 1
    | inr j =>
      apply (Finset.card_le_card (t := ball j 1) _).trans (MFI.card_ball_le j 1)
      intro l hl; obtain ⟨a,b⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,b⟩
  omega

theorem island_middle_split (F : Region L) (J Δ : ℝ) (ω : Disorder) :
    inEigenbasis (dimerFrame F J Δ ω) (partialHam J Δ ω 0 F)=
      (islandDiagonal F J Δ ω).total+(islandReserved F J Δ ω).total := by
  classical
  rw [islandDiagonal_total]
  let T := isolatedDimers F
  let A := reservedPairs J (F \ T)
  have split : partialHam J Δ ω 0 F=partialHam J Δ ω 0 T+A.total := by
    unfold partialHam; rw [add_assoc]; congr 1
    rw [show (∑ k ∈ F, cutBond J 0 k)=∑ k, if k∈F then cutBond J 0 k else 0 by rw [← Finset.sum_filter]; simp,
      show (∑ k ∈ T, cutBond J 0 k)=∑ k, if k∈T then cutBond J 0 k else 0 by rw [← Finset.sum_filter]; simp]
    change _= _+∑ k, if k∈F \ T then cutBond J 0 k else 0
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
    by_cases h : k∈T
    · simp [h,(Finset.mem_filter.mp h).1]
    · simp [h]
  rw [split]
  simp [islandReserved,A,T,inEigenbasis,Interaction.total,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]

end BoundedMBL
