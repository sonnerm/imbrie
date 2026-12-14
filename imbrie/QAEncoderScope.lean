import imbrie.QAEncoderActual
import imbrie.QAGaugeWeightScope

/-! # The common short-record assumptions of both clock estimates -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAShell
variable {L j : ℕ} {κ : Type}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {T : QUNv.TwoRun L}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {N : ℕ} {B A₀ U : ℕ → Finset (Fin L)}

omit [QRPC.Adm Crec] in
theorem scope_of_history (hγ : (F₀).InRange γ) (htiny : Tiny ε₀)
    (hc : QAGauge.Budget.Constants ε₀)
    (h : QAGauge.Budget.History T N B A₀ U ε₀) (hj : j < N)
    (hf : T.W.P = {QPConstEx.PT ε₀ with rq := T.W.P.rq})
    (h4 : J4 T.W.P (T.rA j).Y.st) (hh : (T.rA j).Y.st.k = j+1)
    (ha : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (T.rA j).Y) (hb : I1RPShell.Book (T.rA j).Y)
    (hro : GF.Roster T.W.P (T.rA j).Y)
    (hR : ∀ z ∈ U j, ∀ w : Fin L, QAGauge.Triangle.within z w (833 * QPConstEx.aT (j+1)) → w ∈ B j)
    (hd : ∀ c, 0 ≤ dv c) (hsp : QAGauge.Budget.Spatial ε₀ S φ dv) (hmild : QAGauge.Budget.Mild φ)
    (hmj : QAGauge.Major (B j) (T.rA j).Y T.W.P.Γ) (hm' : QAGauge.Budget.EarlierMajor T U j) :
    QAGauge.Budget.Scope T N j B A₀ U P.densityBound ε₀ S φ dv := by
  have hpre := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).2.le.trans (QPConstEx.εb_le_ePre _)
  have hraw := QAGauge.raw_small P QUConst.qStar (by norm_num [QUConst.qStar]) hγ
  have hx : T.W.P.a = QPConstEx.aT := congrArg Params.a hf
  refine ⟨h,hj,hf,htiny,hpre,tiny_delta htiny,hraw,hc,hd,hsp,hmild,hR,ha,hro,hb,?_,?_,hm',hmj⟩
  · intro i
    have hn := h4.ord i
    rw [hx,hh] at hn
    exact hn
  · intro i
    have hn : ((T.rA j).Y.st.ord.entry i.1).grade < T.W.P.a ((T.rA j).Y.st.k+1) :=
      (WeakA.mem_selSet_of_mem_sel _ i.2).2
    rw [hx,hh,QPConstEx.aT_succ_succ] at hn
    omega

theorem local_of_scope (hγ : (F₀).InRange γ) (h : QAGauge.Budget.Scope T N j B A₀ U P.densityBound ε₀ S φ dv)
    (hp : T.W.P.Valid) (h4 : J4 T.W.P (T.rA j).Y.st) (hh : (T.rA j).Y.st.k = j+1)
    (hs : QAGauge.Triangle.Slow φ)
    (hm : QAGauge.Budget.Running T j (B j) ε₀ S φ dv (QAGauge.Budget.high ε₀) 157 E) :
    LocalBound T j (B j) (U j) E (QAGauge.Budget.high ε₀ j) S φ dv P.densityBound := by
  have he : T.W.P.ε = ε₀ := congrArg Params.ε h.family
  have hf : T.W.P = {QPConstEx.PT T.W.P.ε with rq := T.W.P.rq} := by rw [he]; exact h.family
  have hW : 1 ≤ 4/ε₀ := (le_div_iff₀ h.tiny.pos).2 (by linarith only [h.tiny.one])
  exact local_actual hγ h.tiny he h.history h.tick hp hf h4 hh h.diam h.book h.reach
    hW h.hd hs hm h.major h.previous

end QAShell
