import imbrie.QPBXWO3
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms

/-! # QPBXM3W · WORD-C: the canonical codes are word-only -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT

namespace QPBXM3W
open QPBXW3

/-- All flows of a list are word-only. -/
def AllW (l : List Flow) : Prop := ∀ f ∈ l, WordFlow f

theorem portOf_w (c : ℤ) (ch : Finset ℤ) : WordFlow (QPBXT.portOf c ch) := by
  unfold QPBXT.portOf
  split <;> exact WordFlow.port _ _

theorem slotFlow_w (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, AllW (inner c r).1) : AllW (QPBXT.slotFlow c r W T T' inner rows).1 := by
  intro f hf
  simp only [QPBXT.slotFlow, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact portOf_w _ _
  · refine WordFlow.node _ _ _ ?_
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h _ _ g hg
    · simp only [List.mem_singleton] at hg
      subst hg; exact portOf_w _ _

theorem spine_w {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (hg : ∀ k c r, AllW (g k c r).1) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool), AllW (spine g a ks p r).1 := by
  intro ks
  induction ks with
  | nil => intro p r f hf; simp [spine] at hf
  | cons k ks ih =>
    intro p r f hf
    simp only [spine, List.mem_singleton] at hf
    subst hf
    refine WordFlow.node _ _ _ ?_
    intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hg k _ _ g' h
    · exact ih _ _ g' h

theorem flC_w {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (τ : LEx L) : ∀ c r, AllW (flC plusAt val keep τ c r).1 := by
  induction τ with
  | opq _ => intro c r f hf; simp [flC] at hf
  | un k S z z' a ih =>
    intro c r
    rw [flC]
    exact slotFlow_w _ _ _ _ _ _ _ ih
  | word _ S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro c r
    rw [flC]
    intro f hf
    simp only [List.mem_append] at hf
    rcases hf with hf | hf
    · exact slotFlow_w _ _ _ _ _ _ _ ih0 f hf
    · exact spine_w _ _ (fun k c r => slotFlow_w _ _ _ _ _ _ _ (ih k)) _ _ _ f hf

theorem hWordFlowC : WordFlowCStmt := by
  intro L plusAt val keep q piv τ
  unfold toTermC
  refine WordFlow.node _ _ _ ?_
  exact flC_w plusAt val keep τ _ _

end QPBXM3W
