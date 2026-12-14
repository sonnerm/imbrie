import imbrie.QAProtectedStart

/-! # Matching atoms by exact exterior values without changing ordinary records -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW

namespace QAProtected
variable {L : ℕ} {Z Z' : GState L} {K S : Finset (Fin L)}

def replaceAtom (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (A : I1RLDefs.LocIso K Z Z') (i : I1RLDefs.ASub (QUNear.UL L) Z) :
    I1RLDefs.ASub (QUNear.UL L) Z' :=
  if h : I1RLDefs.aSupp Z i.1 ⊆ K then
    ⟨(A.ea ⟨i.1,h⟩).1, Finset.subset_univ _⟩
  else E.ea i

theorem replaceAtom_inv (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (A : I1RLDefs.LocIso K Z Z') (i : I1RLDefs.ASub (QUNear.UL L) Z) :
    replaceAtom E.symm A.symm (replaceAtom E A i) = i := by
  by_cases h : I1RLDefs.aSupp Z i.1 ⊆ K
  · have hs := (A.ea (⟨i.1,h⟩ : I1RLDefs.ASub K Z)).2
    unfold replaceAtom
    rw [dite_eq_left h,dite_eq_left hs]
    exact Subtype.ext (congrArg (fun t : I1RLDefs.ASub K Z => t.val) (A.ea.symm_apply_apply ⟨i.1,h⟩))
  · have hs : ¬ I1RLDefs.aSupp Z' (E.ea i).1 ⊆ K := by rw [E.aSupp_ea]; exact h
    unfold replaceAtom
    rw [dite_eq_right h,dite_eq_right hs]
    exact E.ea.symm_apply_apply i

def exteriorIso (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (A : I1RLDefs.LocIso K Z Z') : I1RLDefs.LocIso (QUNear.UL L) Z Z' :=
  { E with
    ea := ⟨replaceAtom E A,replaceAtom E.symm A.symm,replaceAtom_inv E A,replaceAtom_inv E.symm A.symm⟩
    ea_kind := fun i => by
      change I1ZDefs.eraseρ (Z'.st.atom (replaceAtom E A i).1).kind = _
      unfold replaceAtom
      split_ifs with h
      · exact A.ea_kind ⟨i.1,h⟩
      · exact E.ea_kind i
    ea_book := fun i => by
      change Z'.st.part.phys (Z'.st.atom (replaceAtom E A i).1).book = _
      unfold replaceAtom
      split_ifs with h
      · exact A.ea_book ⟨i.1,h⟩
      · exact E.ea_book i }

theorem exterior_zero (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') {A : I1RLDefs.LocIso K Z Z'} (ha : I1RPVal.ValAgree A)
    {i : Z.st.aIdx} (hi : I1RLDefs.aSupp Z i ⊆ K) :
    charge S (delta (exteriorIso E A) i) = 0 := by
  have he : QUNear.eaU (exteriorIso E A) i = (A.ea ⟨i,hi⟩).1 := by
    rw [QUNear.eaU_apply]
    exact congrArg Subtype.val (dite_eq_left hi)
  rw [delta,he,ha.atom,sub_self]
  exact ite_eq_left (IntervalAverage.supportedOn_zero _)

theorem exterior_eq (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (A : I1RLDefs.LocIso K Z Z')
    {i : Z.st.aIdx} (hi : ¬ I1RLDefs.aSupp Z i ⊆ K) :
    delta (exteriorIso E A) i = delta E i := by
  have he : QUNear.eaU (exteriorIso E A) i = QUNear.eaU E i := by
    rw [QUNear.eaU_apply, QUNear.eaU_apply]
    exact congrArg Subtype.val (dite_eq_right hi)
  rw [delta,he]
  rfl

end QAProtected
