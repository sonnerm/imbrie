import imbrie.QAGaugeWeightMass

/-! # The complete local history required for short residuals -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QAGauge.Budget

variable {L j N : ℕ} {T : QUNv.TwoRun L}
  {ε : ℝ} {B A V : ℕ → Finset (Fin L)} {U : Finset (Fin L)}

structure History (T : QUNv.TwoRun L) (N : ℕ) (B A V : ℕ → Finset (Fin L)) (ε : ℝ) : Prop where
  source : Source T N
  weights : Weights T N B A ε
  smaller : ∀ j < N, ∀ k < j, B j ⊆ A k
  after : ∀ k < N, A k ⊆ V k
  floors : ∀ j < N, ∀ {U}, U ⊆ B j → LocalFloor T U j
  sample : ∀ k < N, ∀ U : Finset (Fin L), U.Nonempty → U ⊆ A k →
    ∀ n, QPConstEx.aT (k+1) ≤ n → T.W.P.b (T.zA k).st.k ≤ 2*n ∧
      ∃ Z : PX.PW.GState L, Inventory Z.st U (2*n) QPConstEx.CresT (32*QPConstExCI.DsT) ∧ Nonempty (I1RLDefs.LocIso U (T.zA k) Z)

theorem History.layer (h : History T N B A V ε) (hj : j < N)
    (hne : U.Nonempty) (hu : U ⊆ B j) {n : ℕ} (ha : QPConstEx.aT (j+1) ≤ n) (hc : U.card ≤ 3456*n) :
    Layer T j n U ε := by
  refine ⟨ha,hc,h.floors j hj hu,h.weights.before j hj U hne hu,?_⟩
  intro k hk
  exact h.sample k (hk.trans hj) U hne (hu.trans (h.smaller j hj k hk)) n
    ((QPConstEx.aT_strictMono.monotone (Nat.succ_le_succ hk.le)).trans ha)

theorem History.post (h : History T N B A V ε) (hj : j < N)
    (hu : U ⊆ B j) : ∀ k < j, U ⊆ V k :=
  fun k hk => (hu.trans (h.smaller j hj k hk)).trans (h.after k (hk.trans hj))

theorem History.paid (h : History T N B A V ε) (hj : j < N)
    (hne : U.Nonempty) (hu : U ⊆ B j) : ∀ k < j, After (T.zA k) U ε :=
  fun k hk => h.weights.after k (hk.trans hj) U hne (hu.trans (h.smaller j hj k hk))

theorem History.mass (h : History T N B A V ε) (hj : j < N)
    (hne : U.Nonempty) (hu : U ⊆ B j) {n : ℕ} (ha : QPConstEx.aT (j+1) ≤ n) (hc : U.card ≤ 3456*n)
    (he : 0 ≤ T.W.P.Γ) (hg : T.W.P.Γ ≤ ε)
    (hm : Major (B j) (T.rA j).Y T.W.P.Γ) (hp : EarlierMajor T V j)
    (s : Finset (T.rA j).Y.st.aIdx) (hU : ∀ i ∈ s, I1RLDefs.aSupp (T.rA j).Y i ⊆ U) :
    ∑ i ∈ s, ‖((T.rA j).Y.st.atom i).op‖ ≤ (5 * j + 4 : ℝ) * U.card :=
  (h.layer hj hne hu ha hc).mass h.source hj.le he hg (hm.mono he le_rfl hu) hp
    (h.post hj hu) (h.paid hj hne hu) s hU

end QAGauge.Budget
