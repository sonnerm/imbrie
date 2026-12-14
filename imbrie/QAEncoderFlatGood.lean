import imbrie.QAEncoderFlatCell
import imbrie.QAEncoderFlatClear
import imbrie.QAEncoderVision

/-! # Physical invariants of a packed record

A surviving rotation sees an interval of sites inside its booking,
and the current booking projects inside the corresponding creation
interval. The entire restricted reach of a packed record stays inside
its present booking.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {B D : Finset (Fin L)} {X : State L} {a τ : QPBXTC.CLEx L} {p : Launch.Path}

def Cover (X : State L) (τ : QPBXTC.CLEx L) (a : QPBXTC.CLEx L) (p : Launch.Path) : Prop :=
  ∀ q ∈ QR3P.ply_conjPos a.toL p,
    PKOutputs.IsInterval (cells τ q) ∧ ∀ x ∈ cells τ q, q ∈ Vision.sights X τ.toL x

structure Good (X : State L) (B : Finset (Fin L)) (τ a : QPBXTC.CLEx L) (p : Launch.Path) : Prop where
  clear : Clear (cells τ) a p
  cover : Cover X τ a p
  reach : ∀ U, QREBAnc.reachC (cells τ) U a.toL p ⊆ QPBXT.img B

structure Safe (X : State L) (B : Finset (Fin L)) (e : QPBXTC.CEx L) : Prop where
  supported : Monomial.Safe B e
  quiet : ∀ cut a, a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e → QPBXEncF.usubF a.toL = ∅ → Quiet a
  good : ∀ cut a, a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e →
    ∀ τ p, Launch.atC τ p = some a → Good X B τ (slim a) p

theorem image_mono (h : B ⊆ D) : QPBXT.img B ⊆ QPBXT.img D := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp hz
  exact QPBXBitsGeo.mem_img'.mpr ⟨x,h hx,rfl⟩

theorem Good.mono (h : Good X B τ a p) (hs : B ⊆ D) : Good X D τ a p :=
  ⟨h.clear,h.cover,fun U => (h.reach U).trans (image_mono hs)⟩

theorem Safe.mono {e : QPBXTC.CEx L} (h : Safe X B e) (hs : B ⊆ D) : Safe X D e :=
  ⟨h.supported.mono hs,h.quiet,fun cut a ha τ p hp => (h.good cut a ha τ p hp).mono hs⟩

theorem hidden {e : QPBXTC.CEx L} (h : MFI.SupportedOn B (QPBXTC.CEx.ceval e)) : Good X B τ (.opq e) p := by
  refine ⟨trivial,fun _ hm => (notMem_empty _ hm).elim,?_⟩
  intro U z hz
  change z ∈ U ∩ QPBXEncF.ndS (QPBXTC.CEx.ceval e) at hz
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).2
  refine QPBXBitsGeo.mem_img'.mpr ⟨x,?_,rfl⟩
  obtain ⟨u,v,huv,hne⟩ := (mem_filter.mp hx).2
  by_contra hout
  exact huv (LLAStep.supported_entry_zero h hout hne)

theorem opaque_safe {e : QPBXTC.CEx L} (h : MFI.SupportedOn B (QPBXTC.CEx.ceval e))
    (ht : ∀ cut, QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e = [.opq e]) : Safe X B e := by
  refine ⟨Monomial.opaque_safe h ht,?_,?_⟩
  · intro cut a ha _
    rw [ht,List.mem_singleton] at ha; subst a; trivial
  · intro cut a ha τ p _
    rw [ht,List.mem_singleton] at ha; subst a; exact hidden h

theorem descend {k : QPBXT.UKind L} {S z z'} (hp : Launch.atC τ p = some (.un k S z z' a)) :
    Launch.atC τ (p ++ [0]) = some a := by
  rw [Launch.atC_append _ _ _ hp,Launch.atC,Launch.atC_nil]

theorem lift {k : QPBXT.UKind L} {z z'} (h : Good X B τ a (p ++ [0]))
    (hn : ∀ T, k ≠ .conj T) : Good X B τ (.un k ∅ z z' a) p := by
  refine ⟨⟨?_,h.clear⟩,?_,?_⟩
  · cases k <;> first | trivial | exact (hn _ rfl).elim
  · have hc := h.cover
    unfold Cover at hc ⊢
    cases k <;> first | exact (hn _ rfl).elim | simpa only [QPBXTC.CLEx.toL,QR3P.ply_conjPos,empty_union] using hc
  · intro U
    cases k <;> first | exact (hn _ rfl).elim | simpa only [QPBXTC.CLEx.toL,QREBAnc.reachC,QPBXBitsGeo.img_empty,empty_union,union_empty] using h.reach U

theorem no_slots {k : QPBXT.UKind L} {z z'}
    (he : QPBXEncF.usubF (QPBXTC.CLEx.un k ∅ z z' a).toL = ∅) : QPBXEncF.usubF a.toL = ∅ := by
  rwa [QPBXTC.CLEx.toL,QPBXEncF.usubF,QPBXBitsGeo.img_empty,empty_union] at he

theorem pinch {e : QPBXTC.CEx L} (h : Safe X B e) : Safe X B (.pinch e) := by
  refine ⟨Monomial.pinch h.supported,?_,?_⟩
  · intro cut a ha he
    obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact ⟨trivial,rfl,h.quiet cut b hb (no_slots he)⟩
  · intro cut a ha τ p hp
    obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact lift (k := .pinch) (h.good cut b hb τ _ (descend hp)) (by intro T he; cases he)

theorem offd {e : QPBXTC.CEx L} (h : Safe X B e) : Safe X B (.offd e) := by
  refine ⟨Monomial.offd h.supported,?_,?_⟩
  · intro cut a ha he
    obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact ⟨trivial,rfl,h.quiet cut b hb (no_slots he)⟩
  · intro cut a ha τ p hp
    obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact lift (k := .offd) (h.good cut b hb τ _ (descend hp)) (by intro T he; cases he)

theorem note {e : QPBXTC.CEx L} (d : QPBXM.Note L) (hs : MFI.SupportedOn B (QPBXTC.CEx.ceval (.note d e)))
    (h : Safe X B e) : Safe X B (.note d e) := by
  refine ⟨Monomial.note d hs h.supported,?_,?_⟩
  · intro cut a ha he
    rw [QPBXTC.labelingsC] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; trivial
    · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
      exact ⟨trivial,rfl,h.quiet cut b hb (no_slots he)⟩
  · intro cut a ha τ p hp
    rw [QPBXTC.labelingsC] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha; exact hidden hs
    · obtain ⟨w,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
      change Good X B τ (slim (.un (.note d) ∅ w.1 w.2 b)) p
      by_cases hq : Quiet b
      · rw [flat_note _ _ _ hq]
        exact hidden (e := .tex (.leaf .start b.lEvalC)) (h.supported cut b hb)
      · rw [live_note _ _ _ hq]
        exact lift (h.good cut b hb τ _ (descend hp)) (by intro T he; cases he)

end QAEncoder.Flat
