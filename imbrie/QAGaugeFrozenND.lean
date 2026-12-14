import imbrie.QAGaugeBirthND
import imbrie.QAGaugeCore

/-! # Frozen runs and controlled base frames -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QAGauge

section Row
variable {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} {k : ℕ}

abbrev frozenAt (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (cn : QUO2aRun.TabMode) (k : ℕ) : I1WRun.WSt ρ.L :=
  QPFRow.runG ρ (QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)) cn y k

theorem base_controlled (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (hk : k < ρ.clock) :
    ControlledAt (I1OpRun.birthsAt ρ.hist k)
      (fun i => QFEgNeed.baseFr (QRRA.routeAC ρ) x (k,(I1OpRun.birthsAt ρ.hist k).get i)) := by
  intro τ d S hd hs hdj
  change Commute (QFEgNeed.baseFr (QRRA.routeAC ρ) x (k,(I1OpRun.birthsAt ρ.hist k).get τ.1)).val d
  have hCan : QPGauge.Canon (ρ.F.D ρ.L) := by rw [hD]; exact QPDFull.Dfull_canon _
  rw [base_frame ρ hCan (x := x) (j := k)
    (fun m hm => QRRA.tabCanonG_of_loc ρ hD _ _ hx (hm.trans hk))]
  exact PX.RS.controlled_commute_diag hdj _ _ hd hs

end Row
end QAGauge
