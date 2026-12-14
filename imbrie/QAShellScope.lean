import imbrie.QAShellInput
import imbrie.QAShellPass
import imbrie.QAGaugeGateShell
import imbrie.QAGaugeWeightScope

/-! # Direct joint estimate for all selected principals in the monitored pass -/
set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open PX PX.PW

namespace QAShell
variable {L j N : ℕ} {κ : Type} {W : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {V K : Finset (Fin L)} {T : QUNv.TwoRun L}
  {P P' : Params} {Y Z : GState L}

open QAGauge.Budget
variable {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} {ρ : ℝ≥0}
  {ε : ℝ} {B A U : ℕ → Finset (Fin L)}

theorem pass_of_scope (h : Scope T N j B A U ρ ε S φ dv)
    (ok : T.OK N) (hP : T.W.P.Valid) (h4 : J4 T.W.P (T.rA j).Y.st)
    (hrd : QAGauge.PairReady T j (B j) (U j)) (hp : (T.rB j).Y.st.part = (T.rA j).Y.st.part)
    (hga : QFEcSplit.GateAll (T.rA j).gt) (hgb : QFEcSplit.GateAll (T.rB j).gt)
    (hz : QUSv.ZInv (B j) (T.rA j).Y.st) (hz' : QUSv.ZInv (B j) (T.rB j).Y.st)
    (hm : Running T j (B j) ε S φ dv (high ε) 157 e)
    (hW : WidthsOn T j e (U j) ρ ε S φ dv)
    (hl : LocalBound T j (B j) (U j) e (high ε j) S φ dv ρ)
    (hs : Distances T.W.P (T.rA j).Y j S φ (U j))
    (hg : QAGauge.Triangle.GateShift T j (U j) (QAGauge.Triangle.toll j * (high ε (j+1)/4)) (anchorW ε j) S φ dv) :
    QAGauge.AbsMotion (QUNv.TwoRun.ctx ok j h.tick e) (T.πA j) (T.πB j) (U j)
        (high ε (j+1)/4) 157 (QAGauge.Triangle.toll j) S φ dv ∧
      Anchors (QUNv.TwoRun.ctx ok j h.tick e) (T.πA j) (T.πB j) (U j) (high ε j) S φ dv := by
  have he : T.W.P.ε = ε := congrArg Params.ε h.family
  subst ε
  have he := h.tiny.pos
  have hB : T.W.P.B = 162 := congrArg Params.B h.family
  refine pass (W := 4/T.W.P.ε) h.tiny hP h4 h.family ok h.tick hrd h.book hp hga hgb
    (by positivity) h.hd ?_ hs ?_ hg
  · intro a
    exact ⟨h.grade _,h.upper ⟨a.1.1,I1JNat.mem_short_sel _ _ _ (I1JNat.acc_short _ _ _ a)⟩⟩
  · intro a hv
    exact input_of_local h.tiny hP h4 hB h.pre le_rfl (zero_le_one.trans h.high_one)
      h.hd h.spatial hm h.book hz hz' hW hl a hv (h.grade _)

end QAShell
