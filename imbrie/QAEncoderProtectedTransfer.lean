import imbrie.QAEncoderProtectedReserve
import imbrie.QAEncoderProtectedRun
import imbrie.QAEncoderProtectedTrace

/-! # The weight charge is transferred along the run

Every output of grade below the current scale has a distinct predecessor
with the same anchor, grade and weight. A new charge can therefore be
bounded using only grades at least as large as the current scale. -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected

namespace Prices

variable {L : ℕ} {C D r ε B : ℝ} {x : Fin L → ℝ} {H V : Finset (Fin L)}
    {i j N : ℕ}

variable {T : QUNv.TwoRun L}

local notation "gA" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W T)) (QUNv.TwoRun.zA T j) (QUNv.TwoRun.reg T j)
  (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tA T j)

theorem charge_step (h : 0 ≤ r) (hp : Profile x B)
    (ho : ∀ u, QPConstEx.aT j ≤ ((T.rA (j+1)).Y.st.ord.entry u).grade) (hv : H ⊆ V) :
    ∀ w, price r x i H (T.rA (j+1)).Y w ≤
      reuse (preStep gA) (price r x i V (T.zA j)) w + price r x j H (T.rA (j+1)).Y w := by
  intro w
  have hold : 0 ≤ reuse (preStep gA) (price r x i V (T.zA j)) w :=
    reuse_nn (price_nn h hp) w
  have hnew := price_nn (i := j) (V := H) h hp w
  rcases w with u|q
  · apply le_add_of_nonneg_of_le hold
    rw [price,price]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨h1.1,(threshold_le _).trans (ho u)⟩).elim
    · exact mul_nonneg (hp.nn _) (mul_nonneg (pow_nonneg h _) (abs_nonneg _))
    · exact le_rfl
  · refine le_add_of_le_of_nonneg ?_ hnew
    dsimp only [reuse,preStep,Option.elim]
    by_cases hl : I1RLDefs.pSupp (T.rA (j+1)).Y q ⊆ H ∧ threshold i ≤ ((T.rA (j+1)).Y.st.pend.entry q).grade
    · have hsup : I1RLDefs.pSupp (T.zA j) q.1 ⊆ V :=
        (I1RLStepIso.pSupp_sub_newP (PX.FH.Reg.cc (T.reg j)) (T.zA j) q.1).trans (hl.1.trans hv)
      rw [price,price,ite_eq_left hl,ite_eq_left ⟨hsup,hl.2⟩]
      exact le_rfl
    · rw [price,ite_eq_right hl]
      exact price_nn h hp _

def before (T : QUNv.TwoRun L) (r : ℝ) (x : Fin L → ℝ) (i N : ℕ)
    (V : ℕ → Finset (Fin L)) (j : ℕ) : Record (T.rA j).Y → ℝ :=
  if j < N then price r x i (V j) (T.rA j).Y else fun _ => 0

variable {Z : ℕ → Finset (Fin L)}

theorem before_under (h : Decay C D r ε) (hp : Profile x B)
    (inv : ∀ j, j < N → Inventory (T.rA j).Y (Z j) C D) :
    Under (before T r x i N Z i) (2 * rate ε i * B) := by
  intro s
  unfold before
  split
  · rename_i hi
    exact (price_under (j := i) h hp (inv i hi) s).trans
      (mul_le_mul_of_nonneg_right (by linarith [rate_nonneg h.nonneg i]) hp.nonneg)
  · simp only [Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (rate_nonneg h.nonneg i)) hp.nonneg

theorem transfer (h : Decay C D r ε) (hp : Profile x B) (hj : j < N)
    (hg : LaterGrades T j) (hv : Z (j+1) ⊆ Z j)
    (inv : ∀ j, j < N → Inventory (T.rA j).Y (Z j) C D) (mid : Inventory (T.zA j) (Z j) C D) :
    Transfer T j (before T r x i N Z j) (price r x i (Z j) (T.zA j))
      (before T r x i N Z (j+1)) (rate ε j * B) := by
  rw [before,ite_eq_left hj]
  refine ⟨price r x j (Z j) (T.zA j), before T r x j N Z (j+1),
    rate ε j / 4 * B, rate ε j / 4 * B, price_under h hp mid,?_,?_,
    charge_pass h.unit hp hg.valid (hg.shell j le_rfl) (hg.ordinary j le_rfl) (T.πA j),?_⟩
  · intro s
    unfold before
    split
    · rename_i h'
      exact price_under h hp (inv _ h') s
    · rw [Finset.sum_const_zero]
      exact mul_nonneg (div_nonneg (rate_nonneg h.nonneg _) (by norm_num)) hp.nonneg
  · have h0 := mul_nonneg (rate_nonneg h.nonneg j) hp.nonneg
    calc rate ε j / 4 * B + rate ε j / 4 * B = rate ε j * B / 2 := by ring
      _ ≤ rate ε j * B := half_le_self h0
  · intro w
    unfold before
    split
    · exact charge_step h.unit hp (hg.ordinary _ j.le_succ) hv w
    · rw [add_zero]
      exact reuse_nn (price_nn h.unit hp) _

end Prices
end QAProtected
