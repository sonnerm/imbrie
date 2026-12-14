import imbrie.QAGaugeWeightScope
import imbrie.QAGaugeWindowLowFee
import imbrie.QAGaugeWindowPV

/-! # Geometry and the low and high monitors control both references -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator NNReal

namespace QAGauge.Budget

variable {L N j : ℕ} {T : QUNv.TwoRun L} {B A V : ℕ → Finset (Fin L)} {κ : Type}
  {ρ : ℝ≥0} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
  {i : (T.rA j).Y.st.ord.idx}

variable (h : Scope T N j B A V ρ ε S φ dv)
include h

theorem Scope.change {u W : ℝ} {tb : κ → (T.rA j).Y.st.aIdx → ℝ}
    (ok : T.OK N) (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade)
    (hf : Monitor (B j) W ε u S φ dv tb e)
    (e' : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) :
    ‖localRef (T.rB j).Y (QUNear.eoU e' i) - localRef (T.rA j).Y i‖ ≤
      refPrice (T.rA j).Y i W ε u S φ dv tb := by
  let C := QUNv.TwoRun.ctx ok j h.tick e
  let C' := QUNv.TwoRun.ctx ok j h.tick e'
  have hh : layerSites (T.rB j).Y.st (QUNear.eoU e' i) = layerSites (T.rB j).Y.st (QUNear.eoU e i) :=
    (layer_match C' i).trans (layer_match C i).symm
  unfold localRef
  rw [hh]
  exact hf.toObserve.layer C fun a ha => (window_touch _ _ _ ha).2.trans hw.sub


theorem Scope.ref_high (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade)
    (ok : T.OK N) (hf : Running T j (B j) ε S φ dv (high ε) 157 e) :
    let g := (T.rA j).Y.st.ord.entry i
    let a := |g.weight| * T.W.P.Γ ^ g.grade
    let da := pay (high ε j) ε 157 S φ dv g.weight g.grade g.anchor
    let dr := refPrice (T.rA j).Y i (high ε j) ε 157 S φ dv
      ((rateLedger T (high ε) (fun _ => 157) ε φ).a j)
    ‖localRef (T.rB j).Y (QUNear.eoU e i) - localRef (T.rA j).Y i‖ ≤ dr ∧ a * dr ≤ da := by
  intro g a da dr
  have he := h.tiny.pos
  have h0 := zero_le_one.trans h.high_one
  have hn : 1 ≤ g.grade := (QPConstEx.aT_pos _).trans_le (h.grade i)
  refine ⟨h.change ok hw hf e,layer_pay h0 h.tiny h.hd h.small hn T.W.P.Γ h.gamma
    h.mild (window_ne _ _) hw.close ?_⟩
  refine (h.layer hw).variation he h.tiny.one h.raw h0 (by norm_num) h.hd ?_
    (touching (T.rA j).Y i) (window_touch _ _)
  intro k hk
  exact ⟨(show 0 ≤ 4/ε by positivity).trans (QADual.reserve_ge (by positivity) he h.tiny.one _),
    QADual.reserve_mono (by positivity) he h.tiny.one hk,le_rfl⟩

theorem Scope.ref_low (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade)
    (ok : T.OK N) (hf : ∃ e, Running T j (B j) ε S φ dv (low ε) 150 e)
    (hd : (localRef (T.rA j).Y i).IsDiag) :
    tilt (localRef (T.rB j).Y (QUNear.eoU e i)) ≤ discount ε ((T.rA j).Y.st.ord.entry i).grade := by
  obtain ⟨e',he'⟩ := hf
  have he := h.tiny.pos
  have hn := h.clock (i := i)
  have hh := h.layer hw
  refine (tilt_le hd (D' := localRef (T.rB j).Y (QUNear.eoU e i))).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((h.change ok hw he' e).trans ?_) zero_le_two)
    (discount_tilt h.tiny hn.2 hn.1 hh.card)
  refine hh.low h.spatial he h.tiny.one h.hd ?_
    (h.history.paid h.tick (window_ne _ _) hw.sub) _ (window_touch _ _)
  intro k _
  obtain ⟨hl,hu⟩ := Triangle.fund_bounds (show 0 ≤ 4/ε by positivity) k
  exact ⟨le_trans (by positivity) hl,hu⟩

end QAGauge.Budget
