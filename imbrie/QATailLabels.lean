import imbrie.QPBXTermsC

/-! # Labelings recover the expression -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open QPBXTC

namespace QATail

open CLEx
variable {L : ℕ}

theorem forget (pl : PlanC L) (e : CEx L) :
    ∀ a ∈ labelingsC pl e, lforgetC a = e := by
  induction e with
  | tex | leaf | res => simp only [labelingsC, List.mem_singleton, forall_eq, lforgetC]
  | pinch _ ih | offd _ ih | conj _ _ ih =>
    intro a ha
    simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨w, -, b, hb, rfl⟩ := ha
    rw [lforgetC, ih b hb]
  | note m _ ih =>
    intro a ha
    rw [labelingsC] at ha
    split at ha
    · rw [List.mem_singleton] at ha
      subst a
      rfl
    · simp only [List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      rw [lforgetC, ih b hb]
  | word _ _ _ sh ih is | shell _ _ _ _ _ _ sh ih is =>
    intro a ha
    simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
    rw [lforgetC, ih a0 ha0]
    have eq : (fun k => lforgetC (f k).2) = sh := by
      funext k
      have hk := QPBXT.mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      rw [← hfk]
      exact is k b hb
    rw [eq]

end QATail
