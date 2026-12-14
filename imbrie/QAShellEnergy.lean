import imbrie.QAShellValue

/-! # The mass and variation of the local reference energies -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW

namespace QAShell

variable {L : ℕ} {Y Z : GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)

def mass (Y : GState L) (i : Y.st.ord.idx) :=
  ∑ j ∈ near Y.st i, ‖(Y.st.atom j).op‖

def variation (i : Y.st.ord.idx) :=
  ∑ j ∈ near Y.st i, ‖(Z.st.atom (QUNear.eaU e j)).op - (Y.st.atom j).op‖

theorem local_pair (hp : Z.st.part = Y.st.part) (i : Y.st.ord.idx)
    (z : Config L) (l r : ℕ) :
    Energy (localEnergy {Y.st with plus := z} i l r)
      (localEnergy {Z.st with plus := z} (QUNear.eoU e i) l r)
      (variation e i) (mass Y i) := by
  refine ⟨0,0,fun u => ?_,fun u => ?_⟩
  · have he : localEnergy {Z.st with plus := z} (QUNear.eoU e i) l r u =
        ∑ j ∈ near Y.st i, PZ.aVal {Z.st with plus := z} (QUNear.eoU e i) (QUNear.eaU e j) l r u :=
      (Finset.sum_equiv (QUNear.eaU e) (near_iff e i) (fun _ _ => rfl)).symm
    rw [sub_zero,he]
    change |(∑ j ∈ near Y.st i, _) - ∑ j ∈ near Y.st i,
      PZ.aVal {Y.st with plus := z} i j l r u| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => val_move e hp i j z l r u)
  · rw [sub_zero]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => PZ.abs_aVal_le {Y.st with plus := z} i j l r u)
end QAShell
