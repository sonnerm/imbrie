import imbrie.I1RLDefs
import imbrie.I1ZDefs
import imbrie.QPS2Inv
import imbrie.QRS4CInv
import imbrie.QUNearDef

/-! # Combining two roster correspondences at a grade threshold

An atom's grade is fixed by its erased kind. Given two correspondences
of the same states, select one below the threshold and the other from
that threshold on. The atom map remains a bijection and the other
components of the correspondence are unchanged.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge
open I1RLDefs I1ZDefs QUNear

variable {L : ℕ} {V : Finset (Fin L)} {Y Y' : GState L}

def originalEnvelope (W ε us : ℝ) (φ : Fin L → ℝ) {n : ℕ} (a : Atom L n) : ℝ :=
  QPS2.env W ε us a.weight a.grade 0 (QRS4C.sFloor φ (kindSupp a.kind))

theorem atom_grade (E : LocIso V Y Y') (j : ASub V Y) :
    (Y'.st.atom (E.ea j).1).grade = (Y.st.atom j.1).grade := by
  have he := E.ea_kind j
  unfold Atom.grade
  cases h : (Y.st.atom j.1).kind <;> cases h' : (Y'.st.atom (E.ea j).1).kind <;>
    rw [h,h'] at he <;> simp [eraseρ] at he ⊢
  exact he.1

def atomThreshold (m : ℕ) (E E' : LocIso V Y Y') : ASub V Y ≃ ASub V Y' where
  toFun j := if (Y.st.atom j.1).grade < m then E.ea j else E'.ea j
  invFun j := if (Y'.st.atom j.1).grade < m then E.ea.symm j else E'.ea.symm j
  left_inv j := by
    dsimp only
    by_cases h : (Y.st.atom j.1).grade < m
    · rw [ite_eq_left h, atom_grade, ite_eq_left h, Equiv.symm_apply_apply]
    · rw [ite_eq_right h, atom_grade, ite_eq_right h, Equiv.symm_apply_apply]
  right_inv j := by
    dsimp only
    by_cases h : (Y'.st.atom j.1).grade < m
    · rw [ite_eq_left h, ← atom_grade E (E.ea.symm j),Equiv.apply_symm_apply,ite_eq_left h]
    · rw [ite_eq_right h, ← atom_grade E' (E'.ea.symm j),Equiv.apply_symm_apply,ite_eq_right h]

def stitch (m : ℕ) (E E' : LocIso V Y Y') : LocIso V Y Y' :=
  { E with
    ea := atomThreshold m E E'
    ea_kind := fun j => by
      change eraseρ (Y'.st.atom (if (Y.st.atom j.1).grade < m then E.ea j else E'.ea j).1).kind = _
      split
      · exact E.ea_kind j
      · exact E'.ea_kind j
    ea_book := fun j => by
      change Y'.st.part.phys (Y'.st.atom (if (Y.st.atom j.1).grade < m then E.ea j else E'.ea j).1).book = _
      split
      · exact E.ea_book j
      · exact E'.ea_book j }

theorem ea_stitch (m : ℕ) (E E' : LocIso (UL L) Y Y') (j : Y.st.aIdx) :
    eaU (stitch m E E') j = if (Y.st.atom j).grade < m then eaU E j else eaU E' j := by
  change (if (Y.st.atom j).grade < m then E.ea ⟨j,Finset.subset_univ _⟩
    else E'.ea ⟨j,Finset.subset_univ _⟩).1 = _
  split <;> rfl

end QAGauge
