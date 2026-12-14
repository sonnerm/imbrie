import imbrie.QAProtected
import imbrie.QAExcessStep
import imbrie.QUNvRun

/-! # Reference comparison starting at an intermediate clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.RS

namespace QAProtected
variable {L : ℕ} (T : QUNv.TwoRun L)

structure Safe (S : Finset (Fin L)) (i N : ℕ) : Prop where
  start : Nonempty (I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y)
  modes : ∀ j < N, T.cnj j = fun _ => false
  clear : ∀ j, i ≤ j → j < N → ∀ τ : I1OpStep.TIx L (T.bs j), Disjoint S (clip L (I1OpStep.tB τ))
  first : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    QAExcess.Ordered (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) τ (clip L (I1OpStep.tB τ))
  second : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    QAExcess.Ordered (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)) τ (clip L (I1OpStep.tB τ))
  diag : ∀ j < N, ∀ k, ((T.πB j).gd k).IsDiag

variable {T} {S : Finset (Fin L)} {D : Op L} {j : ℕ} {A : ℝ}

def At (T : QUNv.TwoRun L) (j : ℕ) (S : Finset (Fin L)) (D : Op L) (A : ℝ) : Prop :=
  ∃ E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y, Covers S D A E

theorem At.bounds (h : At T j S D A) :
    Shift S D ∧ ‖(T.rB j).Y.st.D - (T.rA j).Y.st.D - D‖ ≤ A := by
  obtain ⟨e, he⟩ := h
  refine ⟨?_, he.reference⟩
  obtain ⟨c, _, hs, rfl, _⟩ := he
  exact Shift.sum _ hs

end QAProtected

