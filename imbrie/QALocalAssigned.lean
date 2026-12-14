import imbrie.QUNearDef
import imbrie.QPGaugeAlg

/-! # The assigned subfamily suffices for a table estimate -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX.PW QUNear QPGauge

namespace QAProtected.Local
variable {L : ℕ}

section Assignment
variable {ι : Type} (s : Finset ι)
    (a a' : ι → Op L) (p p' : Op L) (c : ι → Op L) (η : ι → ℝ)

theorem moved (Ψ : Phase (Config L))
    (ha : ∀ j ∈ s, ‖cj Ψ.U (a' j) - a j - c j‖ ≤ η j) :
    ‖cj Ψ.U ((∑ j ∈ s, a' j) + p') - ((∑ j ∈ s, a j) + p) -
      (∑ j ∈ s, c j)‖ ≤ (∑ j ∈ s, η j) + ‖cj Ψ.U p' - p‖ := by
  have he : cj Ψ.U ((∑ j ∈ s, a' j) + p') - ((∑ j ∈ s, a j) + p) -
      (∑ j ∈ s, c j) =
      (∑ j ∈ s, (cj Ψ.U (a' j) - a j - c j)) + (cj Ψ.U p' - p) := by
    rw [cj_add, cj_sum]
    simp only [Finset.sum_sub_distrib]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ha j hj)) le_rfl)

end Assignment

theorem sums {ι κ : Type} [Fintype ι] [DecidableEq κ] (asg : ι → Option κ)
    (a a' : ι → Op L) (p p' : κ → Op L) (c : ι → Op L) (η : ι → ℝ)
    (Ψ : Phase (Config L)) (τ : κ)
    (ha : ∀ j, asg j = some τ → ‖cj Ψ.U (a' j) - a j - c j‖ ≤ η j) :
    ‖cj Ψ.U (QUP4Mat.asum asg a' p' τ) - QUP4Mat.asum asg a p τ -
      (∑ j, if asg j = some τ then c j else 0)‖ ≤
      (∑ j, if asg j = some τ then η j else 0) + ‖cj Ψ.U (p' τ) - p τ‖ := by
  have h := moved (Finset.univ.filter fun j => asg j = some τ)
    a a' (p τ) (p' τ) c η Ψ (fun j hj => ha j (Finset.mem_filter.mp hj).2)
  simpa only [QUP4Mat.asum, Finset.sum_filter] using h

section Step
variable {Z Z' : GState L} {P P' : PX.Params} (E : I1RLDefs.LocIso (UL L) Z Z')
  (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)

local notation "G" => QUO2aRun.stepDataT P Z R bs tr
local notation "G'" => QUO2aRun.stepDataT P' Z' R bs tr'

theorem atab (c : Z.st.aIdx → Op L) (η : Z.st.aIdx → ℝ) (Ψ : Phase (Config L))
    (τ : (G).tIdx) (ha : ∀ j : Z.st.aIdx, (G).asgA j = some τ → ‖cj Ψ.U (Z'.st.atom (eaU E j)).op -
      (Z.st.atom j).op - c j‖ ≤ η j) :
    ‖cj Ψ.U ((G').Atab τ) - (G).Atab τ -
      (∑ j, if (G).asgA j = some τ then c j else 0)‖ ≤
      (∑ j, if (G).asgA j = some τ then η j else 0) +
      ‖cj Ψ.U (QUP4Step.pendSum G' τ) - QUP4Step.pendSum G τ‖ := by
  have hy : (G').Atab τ =
      QUP4Mat.asum (G).asgA (fun j => (Z'.st.atom (eaU E j)).op) (QUP4Step.pendSum G') τ :=
    (QUP4Step.atab_eq G' τ).trans
      (QUP4Step.asum_equiv (eaU E) (Equiv.refl (G).tIdx) (G).asgA (G').asgA
        (fun j => by
          refine (asgA_eq (P := P) (P' := P') E R bs tr tr' j).trans ?_
          cases (G).asgA j <;> rfl)
        (fun j' => (Z'.st.atom j').op) (QUP4Step.pendSum G') τ)
  rw [hy]
  exact sums (G).asgA (fun j => (Z.st.atom j).op) (fun j => (Z'.st.atom (eaU E j)).op)
    (QUP4Step.pendSum G) (QUP4Step.pendSum G') c η Ψ τ ha

end Step
end QAProtected.Local
