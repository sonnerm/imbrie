import imbrie.QAEncoderCarrier
import imbrie.QAEncoderExit
import imbrie.QAEncoderFlatSilence
import imbrie.QAEncoderFlow
import imbrie.QAEncoderWitness
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXEncF

/-! # No discrepancies starting from a matching configuration -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel QPBXT QPBXTC QPBXEncF

namespace QAEncoder.Flat
open Trace
variable {L : ℕ}

def Turns (B : Finset (Fin L)) (a : CLEx L) (S : Finset (Fin L)) (z z' : Config L) :
    UKind L → Prop
  | .conj T =>
    PKOutputs.IsInterval B ∧ (usubF a.toL).Nonempty ∧ usubF a.toL ⊆ img B ∧
    MFI.SupportedOn B a.lEvalC ∧ MFI.SupportedOn B (CLEx.un (.conj T) S z z' a).lEvalC
  | _ => True

variable (C : QPCodex.CellRule.Cells L)

def Clear : CLEx L → List ℕ → Prop
  | .opq _, _ => True
  | .un k S z z' a, p => Turns (C p) a S z z' k ∧ Clear a (p ++ [0])
  | .word _ _ _ _ a _ _ _ _ as, p =>
    Clear a (p ++ [0]) ∧ ∀ i, Clear (as i) (p ++ [i.val+1])
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, p =>
    Clear a (p ++ [0,0]) ∧ ∀ i, Clear (as i) (p ++ [i.val+1])

variable {C} {p : List ℕ} {o : Bool} {J U : Finset ℤ} {g : Gd} {u v : Config L}
variable {a : CLEx L} {T : Op L} {B : Finset (Fin L)} {z z' : Config L} {k : UKind L}

theorem turn {t : Tape} (h : Turns B a ∅ z z' k)
    (hw : Thread.Witness (.un k ∅ z z' a) o J g u v) (ht : Transparent (usubF a.toL) t) :
    Transparent (usubF a.toL) (Trace.unary k B U (img (∅ : Finset (Fin L)) ∪ reachF U a.toL) (g.chI []) (g.chO []) t) := by
  cases k with
  | conj V =>
    obtain ⟨hi,hn,hb,hb',hb''⟩ := h
    obtain ⟨he,x,y,hk,_,hh⟩ := hw
    have hr : img B ⊆ QPCodex.CellRule.keptSites B (img (∅ : Finset (Fin L)) ∪ reachF U a.toL) :=
      full hi hn hb (((QR3P.usubF_sub_loc U _).trans (QR3P.loc_sub_reachF U _)).trans subset_union_right)
    apply ht.rotate (avoids hr hb)
    rw [hk.2.2.2.1,hk.2.2.2.2]
    exact paired hr (displacement hb'' he) (displacement hb' hh.entry)
  | _ => exact ht

theorem clear_code (C : QPCodex.CellRule.Cells L) (p : ℕ → Config L) (U : Finset ℤ) (g : Gd) :
    ∀ (a : CLEx L) (r : List ℕ) (o : Bool) (J : Finset ℤ) (u v : Config L),
      Thread.Slots a → Thread.Witness a o J (focus g r) u v → Clear C a r → ∀ c,
      Transparent (usubF a.toL) (code C p U g a.toL r c)
  | .opq _, _, _, _, _, _, _, _, _, _ => Transparent.plain _ _
  | .un k S z z' a, r, o, J, u, v, hs, hw, hc, c => by
    obtain ⟨rfl,hs⟩ := hs
    have hw' := hw
    obtain ⟨_,x,y,_,_,hw'⟩ := hw'
    rw [focus_child] at hw'
    have ih := clear_code C p U g a (r ++ [0]) _ _ x y hs hw' hc.2
    rw [CLEx.toL,usubF,code,QPBXBitsGeo.img_empty,empty_union,empty_union]
    have ht := fun {t : Tape} => turn (U := U) (t := t) hc.1 hw
    simp only [focus,List.append_nil,QPBXBitsGeo.img_empty,empty_union] at ht
    apply ht
    exact (ih _).slot (empty_subset _) _ _ _
  | .word cc S₀ z₀ z₀' a m S z z' as, r, _, _, _, _, hs, hw, hc, c => by
    obtain ⟨_,_,_,_,_,hw,hk⟩ := hw
    rw [focus_child] at hw
    rw [CLEx.toL,usubF,code]
    refine Transparent.flat ?_ _
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cases_zero]
      have ih := clear_code C p U g a _ _ _ _ _ hs.2.1 hw hc.1
      exact ((ih _).mono (subset_union_right.trans subset_union_left)).slot
        (subset_union_left.trans subset_union_left) _ _ _
    | succ i =>
      rw [Fin.cases_succ,wordFactor]
      have hi := hk i
      rw [focus_child] at hi
      have ih := clear_code C p U g (as i) _ _ _ _ _ (hs.2.2 i).2.2 hi (hc.2 i)
      have hi' := subset_biUnion_of_mem (fun j => img (S j) ∪ usubF (as j).toL) (mem_univ i)
      exact (((ih _).mono (subset_union_right.trans (hi'.trans subset_union_right))).slot
        (subset_union_left.trans (hi'.trans subset_union_right)) _ _ _).coll _
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, r, _, _, _, _, hs, hw, hc, c => by
    obtain ⟨_,_,_,hw,hk⟩ := hw
    rw [focus_child,focus_child,List.append_assoc] at hw
    rw [CLEx.toL,usubF,usubF,code]
    refine Transparent.flat ?_ _
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero,code,Trace.unary,List.append_assoc]
      have ih := clear_code C p U g a _ _ _ _ _ hs.2.1 hw hc.1
      exact (((ih _).mono (subset_union_right.trans (subset_union_right.trans subset_union_left))).slot
        (subset_union_left.trans (subset_union_right.trans subset_union_left)) _ _ _).slot
        (subset_union_left.trans subset_union_left) _ _ _
    | succ i =>
      rw [Fin.cases_succ,wordFactor]
      obtain ⟨_,_,_,hi⟩ := hk i
      rw [focus_child] at hi
      have ih := clear_code C p U g (as i) _ _ _ _ _ (hs.2.2 i).2.2 hi (hc.2 i)
      have hi' := subset_biUnion_of_mem (fun j => img (S j) ∪ usubF (as j).toL) (mem_univ i)
      exact (((ih _).mono (subset_union_right.trans (hi'.trans subset_union_right))).slot
        (subset_union_left.trans (hi'.trans subset_union_right)) _ _ _).coll _

end QAEncoder.Flat
