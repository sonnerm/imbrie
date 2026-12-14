import imbrie.QAGaugeTrackMotion
import imbrie.QAGaugeStitch
import imbrie.QUNvRun

/-! # The table motion estimate along a two-sample run

The bill involves no table ledger. Only the initial bare sources and
the positive and pending operators assigned at the selected births
appear. The positive motion is priced at its original interval.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.PW QUNv
namespace QAGauge.Track

variable {L : ℕ} {κ : Type}

abbrev Chosen (T : TwoRun L) := ∀ j, I1OpStep.TIx L (T.bs j) → Prop

def pre (T : TwoRun L) (B : Chosen T) (a : Track (T.rA 0).Y) : ∀ j, Track (T.rA j).Y
  | 0 => a
  | j + 1 =>
    (pass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (pre T B a j)).next
      (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) (T.cnj j) (B j)

def mid (T : TwoRun L) (B : Chosen T) (a : Track (T.rA 0).Y) (j : ℕ) : Track (T.zA j) :=
  pass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (pre T B a j)

def stepA (T : TwoRun L) (j : ℕ) : GData (T.zA j) :=
  QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

theorem pre_nonPos {T : TwoRun L} {a : Track (T.rA 0).Y} (ha : a.NonPos) (B : Chosen T) (j : ℕ) :
    (pre T B a j).NonPos := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    exact next_nonPos (stepA T j) (T.cnj j) (B j) _
      (pass_nonPos _ ih (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st))

def Visible (T : TwoRun L) (B : Chosen T) (a : Track (T.rA 0).Y) (N : ℕ) (u v : Config L) : Prop :=
  ∀ j < N, ∀ τ, ¬ B j τ → ∀ i ∈ assignedTo (stepA T j) τ,
    (mid T B a j).piece i u = (mid T B a j).piece i v

theorem pre_signal {T : TwoRun L} {a : Track (T.rA 0).Y} {B : Chosen T} {N : ℕ}
    {u v : Config L} (hv : Visible T B a N u v) :
    (pre T B a N).signal u v = a.signal u v := by
  induction N with
  | zero => rfl
  | succ j ih =>
    exact (next_signal (stepA T j) (T.cnj j) (B j) (mid T B a j) u v (hv j (Nat.lt_succ_self _))).trans
      ((pass_signal (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (pre T B a j) u v).trans
        (ih (fun m hm => hv m (Nat.lt_succ_of_lt hm))))

def incoming (Z : GState L) (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (i : Z.st.aIdx) : ℝ :=
  ∑ k ∈ S, originalEnvelope W ε us (φ k) (Z.st.atom i) * dv k

def waiting (Z : GState L) (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (q : Z.st.pend.idx) : ℝ :=
  ∑ k ∈ S, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
    (φ k (Z.st.pend.entry q).anchor) * dv k

end QAGauge.Track
