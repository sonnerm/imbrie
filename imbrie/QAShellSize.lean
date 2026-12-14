import imbrie.QAShellSmall
import imbrie.QAGaugeWindowMass

/-! # Comparing the unreset coefficient with the actual letter weight -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open PX QAGauge

namespace QAShell
variable {L : ℕ} {P : Params} {X : State L}

def rate (ε w : ℝ) (n : ℕ) := |w| * ε ^ (157 * (n:ℝ))

theorem rate_pos {ε : ℝ} (h : 0 < ε) (w : ℝ) (n : ℕ) : 0 ≤ rate ε w n := by
  unfold rate
  positivity

def total (P : Params) (X : State L) (i : X.ord.idx) (a : ShellIx X.aIdx) :=
  (a.conns.map (bracket X (P.ε ^ (157:ℝ)))).prod *
    rate P.ε (X.ord.entry i).weight (Weak.reset P X i)

theorem total_le (hP : P.Valid) (ha : P.δaux = QPConstEx.δT)
    (i : X.ord.idx) (a : ShellIx X.aIdx) :
    QPConstEx.δT ^ ((X.ord.entry i).grade - Weak.reset P X i) * total P X i a ≤
      rate P.ε (Weak.tWeight P X i a) (Weak.tGrade P X i a) := by
  have he := hP.ε_pos
  have hk : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have hd := QPConstEx.δT_pos
  unfold total rate Weak.tWeight Weak.tGrade
  rw [bracket_prod,ha,abs_mul,abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg (pow_nonneg hd.le _),
    Nat.cast_add,mul_add,Real.rpow_add he]
  simp only [Real.rpow_mul_natCast he.le]
  refine (le_mul_of_one_le_left (by positivity) hP.Ksh).trans_eq ?_
  ring

theorem bracket_rate (h : 0 < P.ε) (k : X.aIdx) :
    bracket X (P.ε ^ (157:ℝ)) k = rate P.ε (X.atom k).weight (X.atom k).grade := by
  rw [rate,bracket,Real.rpow_mul_natCast h.le]

theorem full_rate {w : ℝ} {n : ℕ} (h : Tiny P.ε) (hB : P.B = 162) :
    |w| * P.Γ^n = rate P.ε w n * P.ε ^ (4*n) := by
  have he := h.pos
  rw [Params.Γ,hB,rate,← Real.rpow_mul_natCast he.le,show P.ε ^ (4*n) = P.ε ^ (((4*n:ℕ):ℝ)) by rw [Real.rpow_natCast],
    mul_assoc,← Real.rpow_add he]
  push_cast
  ring_nf

end QAShell
