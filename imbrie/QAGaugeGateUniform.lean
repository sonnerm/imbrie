import imbrie.QAGaugeGatePost
import imbrie.QAGaugeGateStock

/-! # Uniform entry price and lower gap floor

The price for each table entry is bounded uniformly by the flat stock
estimate on the seed's booking, alongside the scalar lower gap floor.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal

namespace QAGauge.Triangle

variable {L j m n : ℕ} {T : QUNv.TwoRun L} {U : Finset (Fin L)}
  {κ : Type} {ε Wc u : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {A r : ℕ → ℝ}

theorem Stock.entry (h : Stock T A r Wc ε u φ j n U) (hm : m < j)
    (hd : ∀ c, 0 ≤ dv c) (τ : I1OpStep.TIx L (T.bs m))
    (hs : I1RLDefs.aSupp (T.rA (m+1)).Y (.inr τ) ⊆ U) :
    0 ≤ entryCharge T A r ε S φ dv m τ ∧
      entryCharge T A r ε S φ dv m τ ≤ flat Wc ε u S φ dv n U := by
  have ht : ∃ d, ((T.rA (m+1)).Y.st.atom (.inr τ)).kind = .table (PX.RS.clip L (I1OpStep.tB τ)) d :=
    ⟨_,(QRS4C.out_inr_kind (P := T.W.P) (Z := T.zA m) (R' := T.reg m) (bs := T.bs m)
      (tr := T.tA m) (T.cnj m) τ).1⟩
  have hne : (I1RLDefs.aSupp (T.rA (m+1)).Y (.inr τ)).Nonempty := by
    unfold I1RLDefs.aSupp
    rw [ht.choose_spec]
    exact τ.2.mono Finset.subset_union_right
  have h1 := h.tables (S := S) (k := m+1) hm hd {Sum.inr τ} (fun i hi => by
    rw [Finset.mem_singleton.1 hi]
    exact ⟨⟨_,ht⟩,hne,hs⟩)
  have hs1 : (∑ i ∈ ({.inr τ} : Finset (T.rA (m+1)).Y.st.aIdx),
      ∑ c ∈ S, (rateLedger T A r ε φ).a (m+1) c i * dv c) =
      entryCharge T A r ε S φ dv m τ :=
    Finset.sum_singleton (fun i => ∑ c ∈ S, (rateLedger T A r ε φ).a (m+1) c i * dv c) (.inr τ)
  rw [← hs1]
  exact h1

def lower (ρ0 : ℝ≥0) (ε : ℝ) (b : QUO2aRun.Bix) : ℝ :=
  QPConstEx.τT ρ0 * ε^(QPConstEx.κBT * (QPConstEx.aT (b.1+1):ℝ)) / 2

end QAGauge.Triangle
