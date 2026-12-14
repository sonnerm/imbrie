import imbrie.QAEncoderProtectedFrame
import imbrie.QAEncoderProtectedTrace
import imbrie.QAExcessRow

/-! # The accumulated relative rotation after the chosen clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected

variable {L i j N : ℕ} {T : QUNv.TwoRun L} {D : Finset (Fin L) → Prop}

def changeFrame (T : QUNv.TwoRun L) (i : ℕ) : ℕ → Rotation L
  | 0 => 1
  | j+1 =>
      if i ≤ j then
        (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)).Tall *
        changeFrame T i j * star (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Tall
      else 1

theorem changeFrame_start (T : QUNv.TwoRun L) (i : ℕ) : changeFrame T i i = 1 := by
  cases i with
  | zero => rfl
  | succ i => rw [changeFrame,ite_eq_right (by omega)]

def Moving (T : QUNv.TwoRun L) (D : Finset (Fin L) → Prop) (i j : ℕ) :=
  ∃ (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) (f : Reorder (T.rB j).Y),
    Transport (QPConstEx.aT i) D E f (changeFrame T i j)

def MovingPass (T : QUNv.TwoRun L) (D : Finset (Fin L) → Prop) (i j : ℕ) :=
  ∃ (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) (f : Reorder (T.zB j)),
    Transport (QPConstEx.aT i) D E f (changeFrame T i j)

theorem moving_pass (ok : T.OK N) (h : LaterGrades T i)
    (hij : i ≤ j) (hj : j < N) (ha : Moving T D i j) : MovingPass T D i j := by
  obtain ⟨E,f,hf⟩ := ha
  exact ⟨_,_,Transport.pass (QUNv.TwoRun.ctx ok j hj E) (T.πA j) (T.πB j)
    h.valid (h.shell j hij) (h.ordinary j hij) hf⟩

theorem moving_step (ok : T.OK N)
    (h0 : Nonempty (I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y))
    (hd : ∀ V K, V ⊆ K → D K → D V) (hij : i ≤ j) (hj : j < N)
    (ha : MovingPass T D i j) : Moving T D i (j+1) := by
  obtain ⟨E,f,hf⟩ := ha
  have step := hf.step hd T.hm (ok.nePA j hj) (ok.nePB j hj)
    (T.reg j) (T.bs j) (T.tA j) (T.tB j) (T.cnj j)
  have key : ∀ R : PP.Reg, R = T.reg j →
      let Y' := QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) R (T.bs j) (T.tB j)) (T.cnj j)
      ∃ (E' : I1RLDefs.LocIso (QUNear.UL L) (T.rA (j+1)).Y Y') (f' : Reorder Y'),
        Transport (QPConstEx.aT i) D E' f' (changeFrame T i (j+1)) := by
    rintro _ rfl Y'
    have he : changeFrame T i (j+1) = _ := changeFrame.eq_2 T i j
    rw [ite_eq_left hij] at he
    rw [← he] at step
    exact ⟨_,_,step⟩
  exact key _ (QAExcess.reg_eq ok h0 hj.le)

theorem transport_run (ok : T.OK N)
    (h0 : Nonempty (I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y))
    (h : LaterGrades T i) (hd : ∀ V K, V ⊆ K → D K → D V)
    (hi : Moving T D i i) (hij : i ≤ j) (hj : j < N) : MovingPass T D i j := by
  apply moving_pass ok h hij hj
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    exact moving_step ok h0 hd hij (Nat.lt_of_succ_lt hj)
      (moving_pass ok h hij (Nat.lt_of_succ_lt hj) (ih (Nat.lt_of_succ_lt hj)))

end QAProtected
