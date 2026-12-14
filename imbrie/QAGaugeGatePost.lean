import imbrie.QAGaugeWindowRates

/-! # Table ledger charge for a birth entry

The table ledger records every assigned term in the birth matrix,
even in canonical mode where the table itself retains only the
ordered eigenvalues.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.Triangle

variable {L : ℕ} {κ : Type}

def entryCharge (T : QUNv.TwoRun L) (A r : ℕ → ℝ) (ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (m : ℕ) (τ : I1OpStep.TIx L (T.bs m)) : ℝ :=
  ∑ c ∈ S, (rateLedger T A r ε φ).a (m+1) c (.inr τ) * dv c

end QAGauge.Triangle
