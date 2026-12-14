import imbrie.QAEncoderProtectedLow
import imbrie.QAPending

/-! # Tracking small records through every later physical pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW PX.RS

namespace QAProtected

variable {L i j N : ℕ} {T : QUNv.TwoRun L}

structure LaterGrades (T : QUNv.TwoRun L) (i : ℕ) : Prop where
  valid : T.W.P.Valid
  shell : ∀ j, i ≤ j → QPConstEx.aT i ≤ T.W.P.ashell (T.rA j).Y.st.k
  ordinary : ∀ j, i ≤ j → ∀ u, QPConstEx.aT i ≤ ((T.rA j).Y.st.ord.entry u).grade

theorem earlier_trans {Y Z : GState L} {m p : ℕ} {U : Finset (Fin L)} (hp : p < m)
    (h : ∀ q, (Z.st.pend.entry q).grade < m →
       Earlier Y (Z.st.pend.entry q).grade (Z.st.part.phys (Z.st.pend.entry q).base))
    (he : Earlier Z p U) : Earlier Y p U := by
  obtain ⟨q,hq,hb⟩ := he
  subst p
  exact (h q hp).widen hb

theorem low_trace (h : LaterGrades T i) (hj : i ≤ j) :
    ∀ q, ((T.zA j).st.pend.entry q).grade < QPConstEx.aT i →
      Earlier (T.rA i).Y ((T.zA j).st.pend.entry q).grade
        ((T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base) := by
  suffices ∀ m, i ≤ m → ∀ q, ((T.rA m).Y.st.pend.entry q).grade < QPConstEx.aT i →
      Earlier (T.rA i).Y ((T.rA m).Y.st.pend.entry q).grade
        ((T.rA m).Y.st.part.phys ((T.rA m).Y.st.pend.entry q).base) by
    intro q hq
    exact earlier_trans hq (this j hj)
      (low_pass h.valid (h.shell j hj) (h.ordinary j hj) (T.πA j) q hq)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun q _ => ⟨q,rfl,Finset.Subset.refl _⟩
  | succ m hm ih =>
    intro q hq
    apply earlier_trans hq ih
    exact earlier_trans hq (low_pass h.valid (h.shell m hm) (h.ordinary m hm) (T.πA m))
      (low_step (QUO2aRun.stepDataT T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m)) (T.cnj m) q)

def Inside (T : QUNv.TwoRun L) (j : ℕ) : Prop :=
  ∀ τ : I1OpStep.TIx L (T.bs j), ∀ q, AsgPend T.W.P (T.zA j) (I1OpStep.tC τ) q →
    (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ clip L (I1OpStep.tB τ)

theorem stock_inside (h : Inside T j) (hf : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
    {τ : I1OpStep.TIx L (T.bs j)} {q : (T.zA j).st.pend.idx}
    (hq : q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ) :
    (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ clip L (I1OpStep.tB τ) := by
  apply h τ q
  have he := (QAExcess.mem_stock (T.reg j) (T.bs j) (T.tA j) hf τ q).mp hq
  change (if h : ∃ υ : I1OpStep.TIx L (T.bs j), AsgPend T.W.P (T.zA j) (I1OpStep.tC υ) q
    then some (Classical.choose h) else none) = some τ at he
  split_ifs at he with hex
  · have := Option.some.inj he
    subst τ
    exact Classical.choose_spec hex

end QAProtected
