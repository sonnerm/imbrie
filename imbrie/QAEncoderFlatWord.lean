import imbrie.QAEncoderFlatSplit
import imbrie.QAEncoderAnchorWord

/-! # Ordinary words in a packed record

A word can increase the inherited allowance by six displacements.
Its generator terms supply the lengths used in the contact sweep.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Flat.Meter
variable {L m : ℕ} {f : Frame L}

def Wide (f : Frame L) (e : QPBXTC.CEx L) (n : ℕ) : Prop :=
  ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC f.cut) e, QPBXFlow.hullLen (QR3P.loc f.U (slim a).toL) ≤ 219 * n

theorem bound_word (k : ℕ) {cc : ℝ} {e : QPBXTC.CEx L} {es : Fin m → QPBXTC.CEx L}
    {b : ℝ} {bs : Fin m → ℝ} (he : Bound f (7*k) e b) (hg : ∀ i, Gen f k (es i) (bs i))
    {n : ℕ} (hw : Wide f (.word cc e m es) n) :
    Bound f (7*k+6) (.word cc e m es) (b + ∑ i, bs i + 1314 / Anchors.unit k * n) := by
  refine ⟨add_nonneg (add_nonneg he.1 (sum_nonneg fun i _ => (hg i).1)) (by positivity),?_⟩
  intro τ hτ p hp H c hH hc
  have hd := hw τ hτ
  obtain ⟨w,a,y,y',as,_,ha,_,hk,rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
  obtain ⟨hs,hat⟩ := hp
  obtain ⟨h₀,hs,hks⟩ := hs
  have hv (i : Fin m) : Live f (as i) (p ++ [i.val+1]) := by
    refine ⟨(hks i).2.2,?_⟩
    simp only [Launch.atC_append p _ _ hat,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil]
  have hv' : Live f a (p ++ [0]) := by
    refine ⟨hs,?_⟩
    rw [Launch.atC_append p _ _ hat,Launch.atC,Launch.atC_nil]
  have hS : (fun i : Fin m => (QPBXTC.stdPlanC f.cut).kidSites (.word cc e m es) (i.val+1)) =
      fun _ => ∅ := funext fun i => (hks i).1
  rw [h₀,hS,slim] at hd hH ⊢
  let W := QR3P.loc f.U (QPBXTC.CLEx.word cc ∅ w.1 w.2 (slim a) m (fun _ => ∅) y y'
    (fun i => slim (as i))).toL
  let A : Fin (m+1) → ℤ := Fin.cases (Digits.start (slim a) c) (fun i : Fin m => Digits.start (slim (as i)) c)
  let R : Fin (m+1) → Finset ℤ := Fin.cases (f.reach (slim a) (p ++ [0]))
    (fun i : Fin m => f.reach (slim (as i)) (p ++ [i.val+1]))
  have hA : f.reach (slim a) (p ++ [0]) ⊆ H := subset_union_right.trans (subset_union_left.trans hH)
  have hW : W ⊆ H := (local_reach _ _ _ _).trans hH
  have hm : A 0 ∈ H := start_in hA hc
  have hprop (i : Fin m) := (hg i).2 (as i) (hk i) _ (hv i) c
  have hi (i : Fin m) : A i.succ ∈ W := by
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _
      ((QR3P.usubF_sub_loc f.U _ ) (hprop i).1)⟩)
  have hr (i : Fin m) : A i.succ ∈ R i.succ := QREBAnc.usubF_sub_reachC f.cells f.U _ _ (hprop i).1
  have hAH (i) : A i ∈ H := Fin.cases hm (fun j => hW (hi j)) i
  have hmove := Anchors.sweep_real k (fun i => f.sd (p ++ [i])) R A hAH hc hi hr (fun _ => hd)
  have hseed := he.2 _ ha _ hv' H _ hA hm
  have hrest := sum_le_sum (s := @univ (Fin m) _) fun i _ => (hprop i).2
  rw [sum_add_distrib] at hrest
  rw [ordinary]
  push_cast at hseed ⊢
  simp only [A,R,Fin.cases_zero,Fin.cases_succ] at hseed hmove
  linarith only [hmove,hseed,hrest]

end QAEncoder.Flat.Meter
