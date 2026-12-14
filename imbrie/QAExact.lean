import imbrie.QFEgLedW

/-!
# W7 ledger choice for the exact assembly
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAExact

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)

/-- Choose a single W7 ledger at each allowed coupling. The value outside
the range is immaterial. -/
def ledger (P : DisorderLaw) (γ : ℝ) : QPGeoFz.Ledg :=
  if hγ : (F₀ P).InRange γ then
    (QFEgLedW.ledW7 C₀ P hγ (3 / 5) (by norm_num)).choose
  else ⟨0, 0, 0, 0, 0, 0⟩

theorem ledger_spec (P : DisorderLaw) (γ : ℝ) (hγ : (F₀ P).InRange γ) :
    let d := ledger P γ
    QFGeoAuditR3Top.LedS d (QUFin.Csg C₀ hγ) 2 ∧
      d.ε = ((F₀ P).P γ).ε ∧ 0 ≤ d.lam ∧ 0 < d.r ∧ d.r ≤ 1 + 1 / 400000 ∧
      d.us - d.r ≤ 10 ∧ (1 + d.ε ^ (3/5 : ℝ)) / (1 - d.ε ^ (3/5 : ℝ)) ≤ d.Dbar ∧
      d.ε ^ (-(5 : ℝ)) ≤ d.A := by
  unfold ledger
  rw [dite_eq_left hγ]
  exact (QFEgLedW.ledW7 C₀ P hγ (3 / 5) (by norm_num)).choose_spec

end QAExact
