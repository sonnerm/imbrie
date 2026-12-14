import imbrie.QAGaugeWindowPrepare
import imbrie.QAGaugeWindowSplit

/-! # Preparing the local seeds using only original sizes -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge

variable {L : ℕ} {κ : Type} {W ε r r' Γ δ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {T : QUNv.TwoRun L} {N j : ℕ} {K V : Finset (Fin L)}

theorem pay_weight (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (a : ℝ) (p : ℕ) (s : Fin L) : pay W ε r S φ dv a p s =
    |a| * pay W ε r S φ dv 1 p s := by
  unfold pay
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold QPS2.env
  rw [abs_one]
  ring

theorem prepare_two (ok : T.OK N) (hj : j < N)
    (hψA : QFEcSplit.PsiPD T.par.ψ) (hϑA : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1)
    (hψ : QFEcSplit.PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    {tb : κ → ((T.rA j).Y).st.aIdx → ℝ} {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    (h : Monitor K W ε r S φ dv tb e) (hv : V ⊆ K) (hW : 0 ≤ W)
    (hε : 0 < ε) (he : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (hr : r' ≤ r) (hδ : 0 ≤ δ)
    (hs : splitFees T j V δ ε r' S φ dv)
    (hsz : SeedSizes T j V Γ)
    (hres : ∀ i : QULocNF.SelN T.W.P ((T.rA j).Y).st, ¬ QUNv.lF T.W.P (T.rA j).Y i.1 → residSet T.W.P (T.rA j).Y i ⊆ V →
      seedFits (W+δ) ε r' Γ S φ dv (QULocNF.RwN T.W.P ((T.rA j).Y).st (QUNv.lF T.W.P (T.rA j).Y) i.1) (((T.rA j).Y).st.ord.entry i.1).grade
        (((T.rA j).Y).st.ord.entry i.1).anchor (QULocNF.RN T.W.P ((T.rA j).Y).st (QUNv.lF T.W.P (T.rA j).Y) (T.πA j) i.1)
        (QULocNF.RN T.W'.P ((T.rB j).Y).st (QUNv.lF T.W'.P (T.rB j).Y) (T.πB j) (QUNear.eoU e i.1))) :
    Seeds (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V (W+δ) ε r' Γ S φ dv := by
  have hm := h.transfer hW (le_add_of_nonneg_right hδ) hε he hr hd (tb' := tb) (fun _ _ => le_rfl)
  refine hm.prepare (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) hv ⟨hsz.ord,hsz.pend,?_,hres⟩
  intro i hi hi'
  exact split_fits hψA hϑA hψ hϑ (h.transfer hW le_rfl hε he hr hd (tb' := tb) (fun _ _ => le_rfl))
    hv hs i hi hi' (hsz.ord i hi')

end QAGauge
