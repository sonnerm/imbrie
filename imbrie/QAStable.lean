import imbrie.QAProtectedRun

/-! # The largest set on which a diagonal shift is invisible to the core comparison -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.RS

namespace QAProtected
variable {L i N : ℕ} {T : QUNv.TwoRun L} {S : Finset (Fin L)} {v w : Config L}

def stable (T : QUNv.TwoRun L) (i N : ℕ) (v w : Config L) : Finset (Fin L) :=
  Finset.univ.filter fun z => v z = w z ∧
    ∀ j, i ≤ j → j < N → ∀ τ : I1OpStep.TIx L (T.bs j), z ∉ clip L (I1OpStep.tB τ)

theorem mem_stable (z : Fin L) :
    z ∈ stable T i N v w ↔ v z = w z ∧
      ∀ j, i ≤ j → j < N → ∀ τ : I1OpStep.TIx L (T.bs j), z ∉ clip L (I1OpStep.tB τ) := by
  simp only [stable, Finset.mem_filter, Finset.mem_univ, true_and]

theorem stable_eq : ∀ z ∈ stable T i N v w, v z = w z :=
  fun z hz => ((mem_stable z).mp hz).1

theorem Safe.maximal (h : Safe T S i N) (v w : Config L) : Safe T (stable T i N v w) i N :=
  { h with clear := fun j hij hj τ =>
      Finset.disjoint_left.mpr fun z hz => ((mem_stable z).mp hz).2 j hij hj τ }

end QAProtected

