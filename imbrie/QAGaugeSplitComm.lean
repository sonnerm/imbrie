import imbrie.I1MStep
import imbrie.I1WTRun
import imbrie.I1TCover
import imbrie.I1FTens

/-! # Bare commutation in the split, without diagonal tables

A surviving bare operator is supported on the free sites. Pinching
ensures it commutes with the input to the list of core maps. Each
core map preserves this commutation if the operator commutes with
the physical table at that core.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS I1TCover I1FTens

namespace QAGauge
variable {L : ℕ} {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
  {d : Op L} {U : Finset (Fin L)}

theorem pinch_commute (hd : d.IsDiag) (hs : MFI.SupportedOn U d) {V : Finset (Fin L)}
    (hsub : U ⊆ V) (A : Op L) : Commute d (pinch V A) := by
  have he : d = Matrix.diagonal (fun s => d s s) := (Matrix.IsDiag.diagonal_diag hd).symm
  change d * pinch V A = pinch V A * d
  ext s t
  rw [he, Matrix.diagonal_mul, Matrix.mul_diagonal, pinch_apply]
  split
  next ha => rw [CrowdedRun.diagonal_reads hs s t (fun i hi => ha i (hsub hi)),mul_comm]
  next => rw [mul_zero,zero_mul]

theorem split_commute (par : I1FRun.Params) (hd : d.IsDiag) (hs : MFI.SupportedOn U d)
    (hS : Commute d (X.S : Op L)) (hD : ∀ j, Commute d (X.atom j).op)
    (hF : ∀ P ∈ F.cores, Disjoint U (clip L P.iv)) (A : Op L) :
    Commute d (I1WTRun.splitT par X F gt A) := by
  have ht : ∀ K, Commute d (tabSum X K) := by
    intro K
    exact Commute.sum_right _ _ _ (fun j _ => ((I1MStep.commute_star_unitary X.S hS).mul_right
      (hD j)).mul_right hS)
  have hK : ∀ P ∈ coreList X F gt, Commute d P.K ∧ Disjoint U P.B := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.1 hP
    exact ⟨ht _,hF Q (mem_regIn.1 hQ).1⟩
  have hfree : U ⊆ freeL (coreList X F gt) := fun i hi => Finset.mem_filter.2
    ⟨Finset.mem_univ _,fun P hP => Finset.disjoint_left.1 (hK P hP).2 hi⟩
  have hl : ∀ Ps : List (I1FRun.Core L), (∀ P ∈ Ps, P ∈ coreList X F gt) → ∀ B, Commute d B →
      Commute d (I1FRun.Tlist par Ps B) := by
    intro Ps
    induction Ps with
    | nil => exact fun _ _ h => h
    | cons P Ps ih =>
      intro hp B hb
      obtain ⟨h1,h2⟩ := hK P (hp P List.mem_cons_self)
      refine ih (fun T h => hp _ (List.mem_cons_of_mem _ h)) _ (I1FSplit.Tcore_commute par P h1 ?_ hb)
      exact hs.mono fun _ hi => Finset.mem_compl.2 (Finset.disjoint_left.1 h2 hi)
  exact I1MStep.commute_conj X.S hS (hl _ (fun _ h => h) _ (pinch_commute hd hs hfree _))

end QAGauge
