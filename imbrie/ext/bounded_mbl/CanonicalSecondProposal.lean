import imbrie.ext.bounded_mbl.CanonicalSecondRotation
import imbrie.ext.bounded_mbl.SecondProposalCores

/-! # The recorded proposal for the canonical cubic output -/

open MBL Matrix MeasureTheory NormedSpace MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

def secondBulkFrame (J Δ g h : ℝ) (ω : Disorder) : Frame L :=
  let F := failedMask J Δ g L ω
  let S := dimerFrame F J Δ ω
  S⁻¹*(secondFrame F J Δ g h ω*S)

theorem secondBulkFrame_measurable (J Δ g h : ℝ) (s t : Config L) :
    Measurable fun ω => (secondBulkFrame (L := L) J Δ g h ω).val s t := by
  let F := failedMask J Δ g L
  let S := fun ω => dimerFrame (F ω) J Δ ω
  have mS : Measurable S := measurable_mask_switch J Δ g (fun m => dimerFrame m J Δ)
    (fun m => islandFrame_measurable _ J Δ)
  have mA : Measurable fun ω => (secondGenerator (F ω) J Δ g h ω).total := by
    apply Measurable.of_eval_matrix; intro x y
    simp only [Interaction.total,Matrix.sum_apply]
    exact Finset.measurable_sum _ fun j _ => secondGenerator_measurable J Δ g h j x y
  let : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)
  have mV : Measurable fun ω => (secondFrame (F ω) J Δ g h ω).val := exp_continuous.measurable.comp mA
  have mG : Measurable fun ω => (secondBulkFrame (L := L) J Δ g h ω).val := by
    change Measurable fun ω => ((S ω)⁻¹).val*((secondFrame (F ω) J Δ g h ω).val*(S ω).val)
    exact (measurable_subtype_coe.comp mS.inv).mul (mV.mul (measurable_subtype_coe.comp mS))
  exact mG.eval_matrix

def canonicalSecondProposal {J Δ : ℝ} {p : Schedule} {n : ℕ} (x : ScaleClass J Δ p L n)
    (g h k : ℝ) : Proposal L :=
  let F := failedMask J Δ g L
  let M := secondBoxMask J Δ h L 27
  let Q := fun ω => secondSource (F ω) J Δ g ω
  let R := fun ω => secondCubicError (F ω) J Δ g h ω
  let G := secondBulkFrame (L := L) J Δ g h
  { G := G, S := fun ω => dimerFrame (F ω) J Δ ω,
    middle := fun ω => inEigenbasis (G ω) (inEigenbasis (x.U ω) (hamiltonian J Δ L ω)),
    spill := fun ω => (R ω).total, bulk := fun _ => zeroR L, feedback := R,
    D := fun ω => ((islandDiagonal (F ω) J Δ ω).append (Q ω).diagPart).bySupport,
    C := fun ω => ((islandReserved (F ω) J Δ ω).append (secondRejected (Q ω) J Δ h ω 11)).bySupport,
    cores := fun ω => secondBoxCores (F ω) (M ω) 28, footprints := fun ω => secondProposalFootprints (F ω) (M ω) 28,
    repairs := fun ω => dimerRepairs (F ω) J Δ ω, bulkCost := 0, feedbackCost := k*|J|^3, tailCost := 1/4 }

end BoundedMBL
