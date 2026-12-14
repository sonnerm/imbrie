import imbrie.QAGaugeWeightMajor
import imbrie.QAGaugeWeightVariation

/-! # Cumulative norm on a full interior window -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel

namespace QAGauge.Budget

variable {L N j n : ℕ} {U : Finset (Fin L)} {ε : ℝ} {T : QUNv.TwoRun L} {A : ℕ → Finset (Fin L)}

def EarlierMajor (T : QUNv.TwoRun L) (A : ℕ → Finset (Fin L)) (j : ℕ) : Prop :=
  ∀ k < j, Major (A k) (T.zA k) T.W.P.Γ

structure Source (T : QUNv.TwoRun L) (N : ℕ) : Prop where
  unit : AJGood.UnitBox T.ω
  start : ∀ i, ¬ ((T.rA 0).Y.st.atom i).IsTable
  bare : ∀ k ≤ N, I1RLRun.BareOK T.ω 0 (T.rA k).Y
  post : ∀ k < N, I1RLRun.BareOK T.ω 0 (T.zA k)
  finite : ∀ k < N, QFEcFrz.AsgFin T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k)
  herm : ∀ k < N, ∀ τ : I1OpStep.TIx L (T.bs k), T.cnj k τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k)).tCore τ)
    ((QUO2aRun.stepDataT T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k)).Atab τ) c).IsHermitian

theorem Layer.mass (h : Layer T j n U ε) (hh : Source T N) (hj : j ≤ N)
    (he : 0 ≤ T.W.P.Γ) (hg : T.W.P.Γ ≤ ε)
    (hm : Major U (T.rA j).Y T.W.P.Γ) (hp : EarlierMajor T A j)
    (hs : ∀ m < j, U ⊆ A m) (hw : ∀ m < j, After (T.zA m) U ε)
    (s : Finset (T.rA j).Y.st.aIdx) (hU : ∀ i ∈ s, I1RLDefs.aSupp (T.rA j).Y i ⊆ U) :
    ∑ i ∈ s, ‖((T.rA j).Y.st.atom i).op‖ ≤ (5 * j + 4 : ℝ) * U.card := by
  have hε := he.trans hg
  let a := fun k => opNorm (T.rA k).Y
  let z := fun k => opNorm (T.zA k)
  have hT : ∑ i, tcost U (T.rA j).Y (a j) i ≤ j * (5 * U.card * (1:ℝ)) := by
    refine table_bound zero_le_one hε h.floors hw a z ?_ (fun _ _ _ => rfl) ?_
    · intro i
      simp only [tcost,hh.start i,false_and,↓reduceIte]
    intro k hk
    have hk' := hk.trans_le hj
    exact op_step T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k) (T.cnj k)
      ((hp k hk).mono he hg (hs k hk)) (hh.post k hk') hh.unit hε (hh.finite k hk') (hh.herm k hk')
      (h.floors k hk)
  exact (Finset.sum_le_sum fun i hi =>
    op_le (hm.mono he hg (Finset.Subset.refl _)) (hh.bare j hj) hh.unit hε i (hU i hi)).trans
    ((charge_total zero_le_one hε h.now.atoms (a j) hT s hU).trans_eq (mul_one _))

end QAGauge.Budget
