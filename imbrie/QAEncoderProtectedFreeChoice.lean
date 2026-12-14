import imbrie.QAEncoderProtectedFrame
import imbrie.QAEncoderProtectedDebit
import imbrie.QAEncoderProtectedPatch

/-! # High pending records may be matched independently of low ones -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW

namespace QAProtected


section
variable {L : ℕ} {Y W : GState L} {m : ℕ} {D : Finset (Fin L) → Prop}
    {E : I1RLDefs.LocIso (QUNear.UL L) Y W} {f : Reorder W} {U : Rotation L}

theorem Transport.replace (h : Transport m D E f U) (E' : I1RLDefs.LocIso (QUNear.UL L) Y W) :
    ∃ g, Transport m D E' g U := by
  let p := Reorder.patch (E'.symm.trans E) m
  refine ⟨p.trans f,?_,?_⟩
  · intro q hq
    change f.perm (p.perm q) = q
    exact (congrArg f.perm (Reorder.patch_fixes _ _ q hq)).trans (h.1 q hq)
  · intro q hq hd
    have hp : p.perm (E'.ep q).1 = (E.ep q).1 := by
      change Reorder.applyLocal (E'.symm.trans E) m (E'.ep q).1 = _
      have hh := (E'.ep_grade q).trans_lt hq
      rw [Reorder.applyLocal,dite_eq_left ⟨(E'.ep q).2.1,(E'.ep q).2.2,hh⟩]
      change (E.ep (E'.ep.symm (E'.ep q))).1 = _
      rw [Equiv.symm_apply_apply]
    change (W.st.pend.entry (f.perm (p.perm (E'.ep q).1))).op = _
    rw [hp]
    exact h.2 q hq hd

end

variable {L N : ℕ} {T : QUNv.TwoRun L} (j : ℕ) (ok : T.OK N) (hj : j < N)

/-- Only the high part of the original matching is used here. -/
def Upper (m : ℕ) (H U : Finset (Fin L)) (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j))
    (Ψ : QAExcess.Frames T) (b : Record (T.zA j) → ℝ) : Prop :=
  ∀ τ ∈ contactBirths T j U,
    MFI.SupportedOn H ((Ψ j τ).U : Op L) ∧
    ∀ q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ,
      0 ≤ b (.inr q) ∧ (m ≤ ((T.zA j).st.pend.entry q).grade →
      ‖QPGauge.cj (Ψ j τ).U ((T.zB j).st.pend.entry (QUNear.epU E (ok.nePA j hj) (ok.nePB j hj) q)).op -
        ((T.zA j).st.pend.entry q).op‖ ≤ b (.inr q))

theorem upper_of_zero {H U : Finset (Fin L)} {m : ℕ} {Ψ : QAExcess.Frames T}
    {b : Record (T.zA j) → ℝ} {E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)}
    (h : Upper j ok hj m H U E Ψ b) {f : Reorder (T.zB j)} (hf : f.Fixes m)
    (hl : ∀ τ ∈ contactBirths T j U, MFI.SupportedOn H ((Ψ j τ).U : Op L) →
      ∀ q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ,
        ((T.zA j).st.pend.entry q).grade < m →
        QPGauge.cj (Ψ j τ).U ((T.zB j).st.pend.entry (f.perm (QUNear.epU E (ok.nePA j hj) (ok.nePB j hj) q))).op =
          ((T.zA j).st.pend.entry q).op) :
    StockBound j ok hj U E Ψ b := by
  refine ⟨f,fun τ hτ q hq => ?_⟩
  obtain ⟨hn,hh⟩ := (h τ hτ).2 q hq
  by_cases he : ((T.zA j).st.pend.entry q).grade < m
  · rw [hl τ hτ (h τ hτ).1 q hq he,sub_self,norm_zero]
    exact hn
  · have hg := Nat.le_of_not_lt he
    rw [hf _ (hg.trans_eq (QUNv.epU_grade E (ok.nePA j hj) (ok.nePB j hj) q).symm)]
    exact hh hg

end QAProtected
