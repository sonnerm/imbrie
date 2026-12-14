import imbrie.QAGaugeWindowCharge
import imbrie.QAGaugeWindowAllowance
import imbrie.QAGaugeWindowMajor
import imbrie.QAGaugeWindowSoft
import imbrie.QADual

/-! # Turning the two raw estimates into the hypotheses of the weak step -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open QAGauge

namespace QADual

variable {L : ℕ} {κ : Type} {T : QUNv.TwoRun L} {j N : ℕ} {K V : Finset (Fin L)}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {W M W' δ ε r : ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

theorem split_pay (he : 0 < ε) (hd : ∀ c, 0 ≤ dv c) (h : δ ≤ M)
    (hs : splitFees T j V δ ε r S φ dv) : splitFees T j V M ε r S φ dv := by
  intro i hi hv
  refine (hs i hi hv).trans (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hd c))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (Real.rpow_nonneg he.le _)

theorem soft (ok : T.OK N) (hj : j < N)
    (hP : T.W.P.Valid) (hψA : QFEcSplit.PsiPD T.par.ψ) (hϑA : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1)
    (hψ : QFEcSplit.PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    {tb : κ → ((T.rA j).Y).st.aIdx → ℝ}
    (h : Monitor K W T.W.P.ε r S φ dv tb e) (hv : V ⊆ K) (hW : 0 ≤ W)
    (hd : ∀ c, 0 ≤ dv c) (hr : 0 ≤ r) (hr' : r ≤ 159) (hδ : 0 ≤ δ)
    (hpay : W+δ ≤ M) (hallow : (1+QAGauge.Triangle.toll j)*M ≤ W')
    (hz : QUSv.ZInv K (T.rA j).Y.st) (hz' : QUSv.ZInv K (T.rB j).Y.st)
    (h4 : PX.J4 T.W.P (T.rA j).Y.st) (hB : T.W.P.B = 162) (hβ : T.W.P.β = 39/40)
    (hu : T.W.P.ε ≤ 1/32) (hm : Major K (T.rA j).Y T.W.P.Γ)
    (hs : splitFees T j V δ T.W.P.ε r S φ dv)
    (hc : ResidualCost T j e V M T.W.P.ε r S φ dv)
    (ha : AbsMotion (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V M r (QAGauge.Triangle.toll j) S φ dv) :
    SoftData T j e ok hj V W W' T.W.P.ε r S φ dv := by
  have hε := hP.ε_pos
  have hp : 0 ≤ M-W := by linarith
  have hs' := split_pay hε hd (show δ ≤ M-W by linarith) hs
  have hmv := hm.mono (Real.rpow_nonneg hε.le _) le_rfl hv
  have hmo := AbsMotion.test _ _ _ hP h4 hB hβ hu hr' ha
  have hw := WordRates.of_allowance T.W.P hP ((add_nonneg hW hδ).trans hpay) hr
    (toll_bounds j).1 hallow (T.rA j).Y.st.k
  refine ⟨M-W,QAGauge.Triangle.toll j,halfFloor (T.W.P.ashell (T.rA j).Y.st.k) * T.W.P.ε ^ r,hp,?_,hs',?_,?_⟩
  · rw [show W+(M-W) = M by ring]
    exact hw
  · refine ResidualCost.residual ok hj hP hψA hϑA hψ hϑ h hv hW hε hP.ε_lt_one.le hd
      le_rfl hp hz hz' hs' ⟨hmv.ord,hmv.pend⟩ ?_
    rw [show W+(M-W) = M by ring]
    exact hc
  · rw [show W+(M-W) = M by ring]
    exact hmo
end QADual

