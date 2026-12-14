import imbrie.QAGaugeDepth

/-! # Geometry, support and profiles at the same provider pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QAGauge.Triangle

structure GateRead {L : ℕ} (T : QUNv.TwoRun L) (b : CD.Key) (j : ℕ) : Prop where
  valid : T.W.P.Valid
  family : T.W.P = {QPConstEx.PT T.W.P.ε with rq := T.W.P.rq}
  small : T.W.P.ε ≤ QPConstEx.δT
  rq : ∀ i, T.W.P.ε ≤ T.W.P.rq L (T.rA j).Y.st.part ((T.rA j).Y.st.ord.entry i).book (T.rA j).Y.st.k
  diam : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (T.rA j).Y
  inv : QUSv.ZInv (beforeZone L b j) (T.rA j).Y.st
  roster : GF.Roster T.W.P (T.rA j).Y
  coh : PCoh (T.rA j).Y.st (T.rA j).F
  wf : PP.WFReg QPConstEx.parT j (T.rA j).F
  pending : RegBound T.W.P (T.rA j).Y
  grades : J4 T.W.P (T.rA j).Y.st
  floor : QPConstEx.ashT j ≤ T.W.P.ashell (T.rA j).Y.st.k

theorem rq_floor {L : ℕ} {Y : GState L} {P : Params} {τ : ℝ}
    (hl : P.ε ≤ τ)
    (h : ∀ a, τ ≤ P.rq L Y.st.part (Y.st.ord.entry a).book Y.st.k) :
    ∀ a, P.ε ≤ P.rq L Y.st.part (Y.st.ord.entry a).book Y.st.k := fun _ => hl.trans (h _)

end QAGauge.Triangle
