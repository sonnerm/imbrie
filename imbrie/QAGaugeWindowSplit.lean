import imbrie.QAGaugeWindowWord

/-! # Local split estimates for the actual completed primitives

The frozen partner need not have diagonal tables. The bound uses the
split's response to the change in its parameters at the original
operator. Gate range and the contraction in the operator are automatic.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAGauge

variable {L : ℕ} {κ : Type} {W W₀ ε r Γ δ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {T : QUNv.TwoRun L} {N j : ℕ} {K V : Finset (Fin L)}

theorem pay_add (W δ ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (a : ℝ) (p : ℕ) (s : Fin L) : pay W ε r S φ dv a p s + pay δ ε r S φ dv a p s =
    pay (W+δ) ε r S φ dv a p s := by
  unfold pay
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_mul,QFEcSplit.env_add]

def splitFees (T : QUNv.TwoRun L) (j : ℕ) (V : Finset (Fin L)) (δ ε r : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ i ∈ QULocNF.shortN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y), I1RLDefs.oSupp (T.rA j).Y i ⊆ V →
    QFEcSplit.splitPar T.par T.par' (T.rA j).Y.st (T.rB j).Y.st (T.rA j).F (T.rB j).F (T.rA j).gt
      (T.rB j).gt ((T.rA j).Y.st.ord.entry i).op ≤
    pay δ ε r S φ dv ((T.rA j).Y.st.ord.entry i).weight ((T.rA j).Y.st.ord.entry i).grade
      ((T.rA j).Y.st.ord.entry i).anchor

structure SeedSizes (T : QUNv.TwoRun L) (j : ℕ) (V : Finset (Fin L)) (Γ : ℝ) : Prop where
  ord : ∀ i, I1RLDefs.oSupp (T.rA j).Y i ⊆ V → ‖((T.rA j).Y.st.ord.entry i).op‖ ≤
    |((T.rA j).Y.st.ord.entry i).weight| * Γ ^ ((T.rA j).Y.st.ord.entry i).grade
  pend : ∀ q, I1RLDefs.pSupp (T.rA j).Y q ⊆ V → ‖((T.rA j).Y.st.pend.entry q).op‖ ≤
    |((T.rA j).Y.st.pend.entry q).weight| * Γ ^ ((T.rA j).Y.st.pend.entry q).grade

theorem split_fits (hψA : QFEcSplit.PsiPD T.par.ψ) (hϑA : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1)
    (hψ : QFEcSplit.PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    {tb : κ → ((T.rA j).Y).st.aIdx → ℝ} {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    (h : Monitor K W ε r S φ dv tb e) (hv : V ⊆ K) (hs : splitFees T j V δ ε r S φ dv)
    (i : ((T.rA j).Y).st.ord.idx) (hi : i ∈ QULocNF.shortN T.W.P ((T.rA j).Y).st (QUNv.lF T.W.P (T.rA j).Y)) (ho : I1RLDefs.oSupp (T.rA j).Y i ⊆ V)
    (hn : ‖(((T.rA j).Y).st.ord.entry i).op‖ ≤ |(((T.rA j).Y).st.ord.entry i).weight| * Γ ^ (((T.rA j).Y).st.ord.entry i).grade) :
    seedFits (W+δ) ε r Γ S φ dv (((T.rA j).Y).st.ord.entry i).weight (((T.rA j).Y).st.ord.entry i).grade
      (((T.rA j).Y).st.ord.entry i).anchor ((T.πA j).gd i) ((T.πB j).gd (QUNear.eoU e i)) := by
  constructor
  · rw [← pay_add]
    exact (QFEcSplit.twoRun_split T hψ hϑ j e i).trans (add_le_add (h.ord i (ho.trans hv)) (hs i hi ho))
  · exact (QFEcSplit.norm_splitT_le hψA ((T.rA j).Y).st (T.rA j).F (T.rA j).gt
      ((QFEcSplit.gateAll_rA T hϑA j).range _) (((T.rA j).Y).st.ord.entry i).op).trans hn

end QAGauge
