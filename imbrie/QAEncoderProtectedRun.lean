import imbrie.QAEncoderProtectedDebit
import imbrie.QAEncoderProtectedRate

/-! # A cumulative bound using the input reserves and the new charges only -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected

variable {L : ℕ} {T : QUNv.TwoRun L} {i j N : ℕ} {ε D : ℝ}

/-- An increase of the reserve is charged only at a new term or a
change of frame. There is no factor of the length of the run in the
cost of a record retained through multiple clocks. -/
structure Transfer (T : QUNv.TwoRun L) (j : ℕ) (a : Record (T.rA j).Y → ℝ)
    (b : Record (T.zA j) → ℝ) (a' : Record (T.rA (j+1)).Y → ℝ) (d : ℝ) : Prop where
  prices : ∃ (u : Record (T.zA j) → ℝ) (v : Record (T.rA (j+1)).Y → ℝ) (r s : ℝ),
    Under u r ∧ Under v s ∧ r + s ≤ d ∧
    (∀ w, b w ≤ reuse (prePass T.W.P (T.rA j).Y (T.πA j)) a w + u w) ∧
    (∀ w, a' w ≤ reuse (preStep (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)))
      b w + v w)

def debit (T : QUNv.TwoRun L) (j : ℕ) (V : Finset (Fin L)) (a : Record (T.rA j).Y → ℝ) :=
  ∑ i ∈ promotedHere T j V, a i

theorem transfer_le (V U : Finset (Fin L)) (ok : T.OK N) (hj : j < N) {a : Record (T.rA j).Y → ℝ}
    {b : Record (T.zA j) → ℝ} {a' : Record (T.rA (j+1)).Y → ℝ}
    (hf : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
    {Ψ : QAExcess.Frames T} (hb : ∃ E, StockBound j ok hj U E Ψ b)
    {m d : ℝ} (h : Transfer T j a b a' d) (ha : Under a m) :
    Under a' (m + d - (debit T j V a + localBill T Ψ j U)) := by
  obtain ⟨E,he⟩ := hb
  obtain ⟨u,v,r,s,hu,hv,hd,hu',hv'⟩ := h.prices
  have hz : Under b (m + r - debit T j V a) :=
    ha.move hu (prePass_inj T.W.P (T.rA j).Y (T.πA j)) hu' (promotedHere T j V)
      (fun w i hw hi => prePass_fresh T.W.P (T.rA j).Y (T.πA j) w i hw
        (promotedHere_sub T j V hi)) le_rfl
  have hn : Under a' (m + r - debit T j V a + s - localBill T Ψ j U) :=
    hz.move hv (preStep_inj _) hv' (spentHere T j U)
      (fun w i hw hi => preStep_fresh _ _ _ _ _ hf w i hw (spentHere_sub T j U hi))
      (debit_bill j ok hj E he hf)
  intro f
  exact (hn f).trans (by linarith only [hd])

def Reserves (T : QUNv.TwoRun L) (V U : ℕ → Finset (Fin L)) (i N : ℕ) (ok : T.OK N) (ε D : ℝ) : Prop :=
  ∃ (a : ∀ j, Record (T.rA j).Y → ℝ) (b : ∀ j, Record (T.zA j) → ℝ) (Ψ : QAExcess.Frames T),
    Under (a i) (2 * rate ε i * D) ∧
    ∀ j, i ≤ j → ∀ hj : j < N,
      (∃ E, SplitBound T j (V j) E (a j)) ∧
      (∃ E, StockBound j ok hj (U j) E Ψ (b j)) ∧
      Transfer T j (a j) (b j) (a (j+1)) (rate ε j * D)

theorem paid_later {V U : ℕ → Finset (Fin L)} (ok : T.OK N) (hi : i ≤ N) (hε : 0 ≤ ε) (h1 : ε ≤ 1/2)
    (hD : 0 ≤ D) (hf : ∀ j, QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
    (h : Reserves T V U i N ok ε D) :
    ∃ (M : ℕ → ℝ) (Ψ : QAExcess.Frames T), (∀ j, i ≤ j → j < N → LocalMatches T j (V j) (M j)) ∧
      (∑ j ∈ Finset.Ico i N, (M j + localBill T Ψ j (U j))) ≤ 4 * rate ε i * D := by
  obtain ⟨a,b,Ψ,ha,ht⟩ := h
  let M := fun j => debit T j (V j) (a j)
  refine ⟨M,Ψ,?_,?_⟩
  · intro j hij hj
    obtain ⟨E,he⟩ := (ht j hij hj).1
    exact debit_match T j E he
  have run : ∀ j, i ≤ j → j ≤ N → Under (a j)
      (2 * rate ε i * D + (∑ k ∈ Finset.Ico i j, rate ε k) * D -
        ∑ k ∈ Finset.Ico i j, (M k + localBill T Ψ k (U k))) := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simpa using ha
    | succ j hij ih =>
      intro hj
      have hstep := ht j hij hj
      have hb := transfer_le (V j) (U j) ok hj (hf j) hstep.2.1 hstep.2.2 (ih (Nat.le_of_succ_le hj))
      intro f
      rw [Finset.sum_Ico_succ_top hij, Finset.sum_Ico_succ_top hij]
      refine (hb f).trans_eq ?_
      dsimp only [M]
      ring
  have h0 := (run N hi le_rfl).nonneg
  linarith only [h0, mul_le_mul_of_nonneg_right (rate_sum hε h1 hi) hD]

end QAProtected
