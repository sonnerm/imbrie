import imbrie.QAGaugeWeightBill

/-! # The high-rate estimate for the entire short-residual sector -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal

namespace QAGauge.Budget

variable {L N j : ℕ} {T : QUNv.TwoRun L} {B A V : ℕ → Finset (Fin L)} {κ : Type}
  {ρ : ℝ≥0} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
  {i : (T.rA j).Y.st.ord.idx}

variable (h : Scope T N j B A V ρ ε S φ dv)
include h

theorem Scope.short (ok : T.OK N)
    (hr : PairReady T j (B j) (V j))
    (hf : Running T j (B j) ε S φ dv (high ε) 157 e)
    (hl : ∃ e, Running T j (B j) ε S φ dv (low ε) 150 e)
    (hδ : QAShell.WidthsOn T j e (V j) ρ ε S φ dv)
    (ha : Anchored T ok j h.tick e (V j) ε S φ dv) :
    ShortBill T ok j h.tick e (V j) (high ε j) ε 157 (high ε (j+1)/4) 157
      S φ dv ((rateLedger T (high ε) (fun _ => 157) ε φ).a j) := by
  intro x hsh hv P Y g cost target
  have hw := local_of_short (congrArg PX.Params.Cph h.family) h.diam h.book hsh hv (h.grade _) h.reach
  split
  · have hb := (Finset.subset_insert _ _).trans ((ord_resid_sub P Y x).trans hv)
    exact h.crowded ok hf hl hδ x hw hb (hr.diag _ ((resid_base_sub P Y x).trans hv))
  next hc =>
    have hp := h.receipt x
    obtain ⟨hΓ,hγε⟩ := h.gains
    obtain ⟨hk,hk',hk''⟩ := h.coef hw hΓ hγε
    obtain ⟨hg,_,hg'⟩ := h.coef hw h.tiny.pos.le le_rfl
    have hprice := (h.ref_high hw ok hf).2
    have hpay := hp.free (by positivity) (h.ref_norm hw).1 hg hk hg' hk' hk'' hprice
    have hf0 : 0 ≤ correctionFee P g.grade := (by norm_num : (0:ℝ) ≤ 20).trans hp.fee20
    refine ⟨?_,ε,pay (anchorW ε j g.grade) ε 157 S φ dv g.weight g.grade g.anchor,
      h.tiny.pos.le,?_,ha x hsh hv hc,hpay.2⟩
    · unfold cost
      rw [abs_mul,abs_of_nonneg hf0,mul_assoc (correctionFee P g.grade)]
      exact hpay.1
    rw [← hp.scale]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hp.one) _) hp.base


theorem Scope.residual (ok : T.OK N) (hp : T.W.P.Valid)
    (heq : T.W'.P.Γ = T.W.P.Γ) (hn : NonnegWeights T.Y0)
    (hr : PairReady T j (B j) (V j))
    (hf : Running T j (B j) ε S φ dv (high ε) 157 e)
    (hl : ∃ e, Running T j (B j) ε S φ dv (low ε) 150 e)
    (hδ : QAShell.WidthsOn T j e (V j) ρ ε S φ dv)
    (ha : Anchored T ok j h.tick e (V j) ε S φ dv) :
    ResidualCost T j e (V j) (high ε (j+1)/4) ε 157 S φ dv :=
  (h.short ok hr hf hl hδ ha).residual hr h.interior ok h.tick hp heq hn h.major hf

end QAGauge.Budget
