import imbrie.QAEncoderFlatGood
import imbrie.QAEncoderFlatProjection

/-! # Each retained rotation can use the entire new interval -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW

namespace QAEncoder.Flat
variable {L : ℕ} {B : Finset (Fin L)} {X : State L} {a τ : QPBXTC.CLEx L} {p : Launch.Path}
variable {V : Op L} {z z' : Config L}

private theorem visible (hp : Launch.atC τ p = some (.un (.conj V) ∅ z z' a))
    (hn : QPBXEncF.usubF a.toL ≠ ∅)
    (hv : ∀ m, Mark m a.toL → QPCodex.windowCells X B ⊆ QPCodex.windowCells X m.ext)
    {x : Fin L} (hx : x ∈ B) : p ∈ Vision.sights X τ.toL x := by
  have hr : QPBXEncG.atP τ.toL p = some (.un (.conj V) ∅ z z' a.toL) := Launch.shadow _ _ hp
  refine mem_filter.mpr ⟨?_,V,∅,z,z',a.toL,hr,?_,fun m hm => hv m hm (mem_image_of_mem _ hx)⟩
  · simpa using Launch.rotation _ _ [] hr
  · rw [QPBXEncF.usubF,QPBXBitsGeo.img_empty,empty_union]; exact hn

private theorem active (hp : Launch.atC τ p = some (.un (.conj V) ∅ z z' a))
    (hc : cells τ p = B) (hi : PKOutputs.IsInterval B) (hn : QPBXEncF.usubF a.toL ≠ ∅)
    (hv : ∀ m, Mark m a.toL → QPCodex.windowCells X B ⊆ QPCodex.windowCells X m.ext)
    (hs : MFI.SupportedOn B a.lEvalC)
    (hs' : MFI.SupportedOn B (QPBXTC.CLEx.un (.conj V) ∅ z z' a).lEvalC)
    (h : Good X B τ (slim a) (p ++ [0])) :
    Good X B τ (.un (.conj V) ∅ z z' (slim a)) p := by
  refine ⟨⟨?_,h.clear⟩,?_,?_⟩
  · rw [hc,Turns,QPBXTC.CLEx.lEvalC,value]
    refine ⟨hi,?_,?_,hs,hs'⟩
    · rw [tracked]; exact nonempty_iff_ne_empty.mpr hn
    · exact (QREBAnc.usubF_sub_reachC _ ∅ _ _).trans (h.reach ∅)
  · intro q hq
    rw [QPBXTC.CLEx.toL,QR3P.ply_conjPos,mem_union,mem_singleton] at hq
    rcases hq with rfl | hq
    · rw [hc]
      exact ⟨hi,fun _ hx => visible hp hn hv hx⟩
    · exact h.cover _ hq
  · intro U
    rw [QPBXTC.CLEx.toL,QREBAnc.reachC,QPBXBitsGeo.img_empty,empty_union,hc]
    refine union_subset (h.reach U) ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).2
    exact QPBXBitsGeo.mem_img'.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩

private theorem assembly {e : QPBXTC.CEx L} (d : QPBXM.Note L) (hd : d.ext = B)
    (hi : PKOutputs.IsInterval B) (hs : MFI.SupportedOn B (QPBXTC.CEx.ceval (.note d (.conj V e))))
    (hr : Monomial.Safe B (.conj V e)) (hv : View.Bounds X B e)
    (h : Safe X B e) : Safe X B (.note d (.conj V e)) := by
  refine ⟨Monomial.note d hs hr,?_,?_⟩
  · intro cut a ha he
    rw [QPBXTC.labelingsC] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; trivial
    · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
      obtain ⟨_,_,s,hs,rfl⟩ := QPBXLabInj.mem_unItems hb
      exact ⟨trivial,rfl,trivial,rfl,h.quiet cut s hs (no_slots (no_slots he))⟩
  · intro cut a ha τ p hp
    rw [QPBXTC.labelingsC] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; exact hidden hs
    · obtain ⟨w,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
      change Good X B τ (slim (.un (.note d) ∅ w.1 w.2 b)) p
      have hm := hr cut b hb
      by_cases hq : Quiet b
      · rw [flat_note _ _ _ hq]
        exact hidden (e := .tex (.leaf .start b.lEvalC)) hm
      rw [live_note _ _ _ hq]
      refine lift ?_ (by intro T he; cases he)
      obtain ⟨v,_,s,hs,rfl⟩ := QPBXLabInj.mem_unItems hb
      have hn : QPBXEncF.usubF s.toL ≠ ∅ := fun he => hq ⟨trivial,rfl,h.quiet cut s hs he⟩
      exact active (descend hp) ((current hp).trans hd) hi hn (hv cut s hs)
        (h.supported cut s hs) hm (h.good cut _ hs τ _ (descend (descend hp)))

theorem rotate {Z : GState L} {e : QPBXTC.CEx L} (g : GData Z) (hg : IsStrong g.toStrongData)
    (hR : g.part.Refines X.part) (K : Finset (Fin Z.st.part.n))
    (d : QPBXM.Note L) (hd : d.ext = g.part.phys (Z.st.part.rebook g.part K))
    (hi : PKOutputs.IsInterval (g.part.phys (Z.st.part.rebook g.part K)))
    (hs : MFI.SupportedOn (g.part.phys (Z.st.part.rebook g.part K))
      (QPBXTC.CEx.ceval (.note d (.conj g.Tall e))))
    (hv : View.Bounds X (Z.st.part.phys K) e) (h : Safe X (Z.st.part.phys K) e) :
    Safe X (g.part.phys (Z.st.part.rebook g.part K)) (.note d (.conj g.Tall e)) :=
  assembly d hd hi hs (Monomial.rotate g hg K h.supported)
    (hv.mono (View.rebook _ _ hR _)) (h.mono (Partition.phys_subset_rebook Z.st.part g.part _))

end QAEncoder.Flat
