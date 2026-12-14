import imbrie.QFGeoAuditR3Top

/-! # Ledger range assumptions -/

set_option autoImplicit false
noncomputable section

namespace QAGauge

structure Ranges (Ld : QPGeoFz.Ledg) (C : I1BRun.Consts) (dstar ε : ℝ) : Prop where
  ok : QFGeoAuditR3Top.LedS Ld C dstar
  eq : Ld.ε = ε
  small : ε ≤ 1 / 10 ^ 12
  lam : 0 ≤ Ld.lam
  pos : 0 < Ld.r
  rate : Ld.r ≤ 1 + 1 / 400000
  loss : Ld.us - Ld.r ≤ 10
  count : 1 ≤ Ld.Dbar

end QAGauge
