import imbrie.QUO2aRun

/-! # Support and bare commutation at a provider step

An arbitrary mixture of canonical tables and tables conjugated by
fixed gates is allowed. The support requirement for a new table is
on the sum before conjugation. A pending summand need only commute
with each surviving bare operator.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW QUO2aRun
namespace QAGauge
variable {L : ℕ} {Z : GState L}

theorem table_kind (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    ((outR g cn).st.atom (.inr τ)).kind = .table (g.tCore τ) (g.rho τ) := by
  change (cond (cn τ)
      ⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩
      (g.toStrongData.out.atom (.inr τ))).kind = _
  cases cn τ <;> rfl

end QAGauge
