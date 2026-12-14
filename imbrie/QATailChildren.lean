import imbrie.QATailLabels
import imbrie.QFClsTrS
import imbrie.QPBXTermsC

/-! # Labeling membership at every exposed child of a frame path -/
set_option autoImplicit false
noncomputable section
open QPBXTC

namespace QATail

open CLEx QFClsTrS
variable {L : ℕ} {pl : PlanC L} {τ : CLEx L} {fs : List (Frame L)}

def Valid (pl : PlanC L) (a : CLEx L) : Prop := a ∈ labelingsC pl (lforgetC a)

def Subs (pl : PlanC L) : CLEx L → Prop
  | .opq _ => True
  | .un (.shell ..) .. => False
  | .un _ _ _ _ a => Valid pl a
  | .word _ _ _ _ a _ _ _ _ as => Valid pl a ∧ ∀ k, Valid pl (as k)
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as => Valid pl a ∧ ∀ k, Valid pl (as k)

theorem valid {e : CEx L} (h : τ ∈ labelingsC pl e) : Valid pl τ := by
  unfold Valid
  rw [forget _ _ _ h]
  exact h

theorem subs {e : CEx L} (h : τ ∈ labelingsC pl e) : Subs pl τ := by
  cases e with
  | tex | leaf | res =>
    simp only [labelingsC, List.mem_singleton] at h
    subst τ
    trivial
  | pinch | offd | conj =>
    simp only [labelingsC, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, -, _, hb, rfl⟩ := h
    exact valid hb
  | note =>
    rw [labelingsC] at h
    split at h
    · rw [List.mem_singleton] at h
      subst τ
      trivial
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, -, _, hb, rfl⟩ := h
      exact valid hb
  | word | shell =>
    simp only [labelingsC, List.mem_flatMap, List.mem_map] at h
    obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := h
    refine ⟨valid ha0, fun k => ?_⟩
    have hk := QPBXT.mem_choices_iff hf k
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨w, -, b, hb, hfk⟩ := hk
    show Valid pl (f k).2
    rw [← hfk]
    exact valid hb

theorem Valid.child {f : Frame L} (h : Valid pl (f.plug τ)) : Valid pl τ := by
  have hs := subs h
  cases f with
  | un k =>
    cases k with
    | shell => exact False.elim hs
    | _ => exact hs
  | wseed | sprin => exact hs.1
  | wgen _ _ _ _ _ _ _ _ _ _ k | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
    simp only [Frame.plug, Subs] at hs
    simpa only [Function.update_self] using hs.2 k

theorem Valid.path (h : Valid pl (plugAll fs τ)) : Valid pl τ := by
  induction fs with
  | nil => exact h
  | cons f fs ih => exact ih (Valid.child (f := f) h)

end QATail
