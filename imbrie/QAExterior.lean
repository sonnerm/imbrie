import imbrie.BHFibers
import imbrie.CrowdedLocal

/-!
# Removing exterior energies from the strong-step comparison

A Hermitian operator supported away from the quantum interval contributes
only a scalar shift to the slice, so its centered slice vanishes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel BHFibers

namespace QAExterior

variable {L : ℕ} (B : Finset (Fin L)) (u : Config L)

def centered (A : Op L) : Block B :=
  slice B A (labels B u).2 - ((A u u).re : ℂ) • 1

theorem exterior {A : Op L} {S : Finset (Fin L)} (ha : A.IsHermitian)
    (hs : MFI.SupportedOn S A) (hd : Disjoint S B) :
    centered B u A = 0 := by
  apply sub_eq_zero.mpr
  let lift : Inside B → Config L := fun w => (labels B).symm (w, (labels B u).2)
  have he (w : Inside B) : labels B (lift w) = (w, (labels B u).2) :=
    (labels B).apply_symm_apply _
  ext a b : 1
  change A (lift a) (lift b) = _
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, smul_eq_mul, mul_one, Complex.conj_eq_iff_re.mp (ha.apply u u)]
    refine CrowdedRun.diagonal_reads hs _ _ fun i hi => ?_
    have h : i ∉ B := Finset.disjoint_left.mp hd hi
    exact congrFun (congrArg Prod.snd (he a)) ⟨i,h⟩
  · rw [ite_eq_right hab, smul_zero]
    apply (CrowdedRun.entries_of_support hs).zero
    intro hagree
    apply hab
    funext i
    have h : i.val ∉ S := Finset.disjoint_right.mp hd i.property
    have h1 : lift a i.val = a i := congrFun (congrArg Prod.fst (he a)) i
    have h2 : lift b i.val = b i := congrFun (congrArg Prod.fst (he b)) i
    exact h1.symm.trans ((hagree _ h).trans h2)

end QAExterior
