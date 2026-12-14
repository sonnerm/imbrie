import imbrie.QRRARoute
import imbrie.QRD7Gen
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRRAGauge · D7 (P3b, the gauge statement) on the repaired route

Log: `imbrie/QR_RA_log.md`. Route A (canonical tables at the frozen births) needed the extra input (TC) in
`QPD7.gaugeStmt_routeA_F3_opIn` / `QRD7.gaugeG_of_loc`. (TC) is now PROVED from the same local-run facts the
gauge induction already uses (`QRRA.tabCanonG_of_loc`, `tabCanon_of_locRun`), so on the repaired route the gauge
statement has exactly the hypotheses of the route with the run's tables:

* generic row: **`gaugeG_routeAC`**: `GaugeG (routeAC ρ)` from `D_full`, `LocRunHypG` on `dom`, (S) at the tested
  births (the hypotheses of `QRD7.gaugeG_rowII`, minus nothing);
* `F3`: **`gaugeStmt_routeA_F3`**: `QUO2a.GaugeStmt` at `QUO2b.routeA` from `QRD7.CollarOpIn` only (as
  `QRD7.gaugeStmt_routeART_F3`); **`gaugeGR_routeAC_F3`**: `GaugeGR` at `rowI` on `routeAC`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRRA

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep QUO2aRun QPFRow QPFRowGen
  QPRun QPT1Price QPRLK

section Gen
variable (ρ : FormalRow)

/-- The aligned provider of `QRD7` with the run's own rotation as reference is `pvAG`. -/
theorem alignedG_refOwn : QRD7.alignedG ρ (QRD7.refOwn ρ) = pvAG ρ := rfl

/-- **P3b on `routeAC` at a generic row**: from `D_full`, `LocRunHypG` at every point of the domain and (S) at
the tested births. (TC) is derived (`tabCanonG_of_loc`). -/
theorem gaugeG_routeAC (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (h0 : ρ.clock ≠ 0)
    (hloc : ∀ y ∈ ρ.dom, QRD7.LocRunHypG ρ y)
    (hS : ∀ y ∈ ρ.dom, ∀ j < ρ.clock, QRD7.SimpleG ρ ρ.tst y j) :
    GaugeG (routeAC ρ) :=
  QRD7.gaugeG_of_loc ρ hD (routeAC ρ) (fun _ => rfl) h0 hloc hS
    (fun y hy _ hj => tabCanonG_of_loc ρ hD _ y (hloc y hy) hj)

end Gen

section F3
open QXFinal3

/-- **P3b at QUO2b's `routeA` (= `routeAC` at `rowI`) at `F3 P q`**, `γ` in range, from `QRD7.CollarOpIn`
only: the hypotheses of `QRD7.gaugeStmt_routeART_F3`. -/
theorem gaugeStmt_routeA_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeA (F3 P q) par' γ) := by
  have hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e,
        QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
    intro L e n r hr h0 y hy t ht
    exact QRD7.opInLoc_F3 P q hγ hcol hr h0 hy ht
  have hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (QUP3.bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (QUP3.bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((QUP3.bsj r j).get τ.1) y := by
    intro L e n r hr h0 y hy j hj τ hT
    exact QRD7.hctx_F3 P q par' hγ L e n r hr h0 y hy (j, (QUP3.bsj r j).get τ.1)
      (QRD7.mem_Ix_of_tst _ par' γ L e r hT)
  have hTC : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      jOf (F3 P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        QUP3.TabCanon (F3 P q) par' γ L e r y (modeOf (QUO2a.Tst (F3 P q) γ L e r.1)) j := by
    intro L e n r hr h0 y hy j hj
    obtain ⟨ω, H, μ, j', hW⟩ := QPD7.rowWit_of_base hr
    have hloc := QUSup.locRunHyp_F3_of_opIn P q hγ hW ((F3 P q).D L) y (hop L e n r hr h0 y hy)
    exact tabCanon_of_locRun (F3 P q) par' γ L e r y (QUP3.F3_D P q L) _
      (QPS3.herm_start (rowI (F3 P q) par' γ L e n r) y) hloc hj
  exact QPD7.gaugeStmt_routeA_F3_opIn P q par' hγ hop hG hTC

/-- **`GaugeGR` at `rowI` on `routeAC`**, `F3 P q`, every point set and pair set inside the domain, from
`CollarOpIn` (as `QRD7.gaugeGR_routeART_F3`). -/
theorem gaugeGR_routeAC_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    (h0 : jOf (F3 P q).par e ≠ 0) {D : Set (coords e → ℝ)} {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop}
    (hDd : D ⊆ (rowI (F3 P q) par' γ L e n r).dom)
    (hPd : ∀ x y, Pr x y → x ∈ (rowI (F3 P q) par' γ L e n r).dom ∧
      y ∈ (rowI (F3 P q) par' γ L e n r).dom) :
    QPFRowRad.GaugeGR (routeAC (rowI (F3 P q) par' γ L e n r)) D Pr := by
  rw [← routeAC_rowI]
  exact QPFRowRad.gaugeGR_of_G hDd hPd
    ((QPFRow.gaugeStmt_iff _).1 (gaugeStmt_routeA_F3 P q par' hγ hcol) L e n r hr h0)

end F3

end QRRA

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRRA
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep QUO2aRun QPFRow QPFRowGen
  QPRun QPT1Price QPRLK
open QXFinal3

theorem gaugeStmt_routeA_F3g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hcol : (QRD7.CollarOpIng Crec) P q par' γ) :
    QUO2a.GaugeStmt (F3g Crec P q) par' γ (QUO2b.routeA (F3g Crec P q) par' γ) := by
  have hop : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty →
      jOf (F3g Crec P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ t < jOf (F3g Crec P q).par e,
        QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t := by
    intro L e n r hr h0 y hy t ht
    exact QRD7.opInLoc_F3g P q hγ hcol hr h0 hy ht
  have hG : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty →
      jOf (F3g Crec P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ j < jOf (F3g Crec P q).par e,
        ∀ τ : TIx L (QUP3.bsj r j), QUO2a.Tst (F3g Crec P q) γ L e r.1 (j, (QUP3.bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3g Crec P q) par' γ L e r.1 j ((QUP3.bsj r j).get τ.1) y := by
    intro L e n r hr h0 y hy j hj τ hT
    exact QRD7.hctx_F3g P q par' hγ L e n r hr h0 y hy (j, (QUP3.bsj r j).get τ.1)
      (QRD7.mem_Ix_of_tst _ par' γ L e r hT)
  have hTC : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty →
      jOf (F3g Crec P q).par e ≠ 0 → ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ j < jOf (F3g Crec P q).par e,
        QUP3.TabCanon (F3g Crec P q) par' γ L e r y (modeOf (QUO2a.Tst (F3g Crec P q) γ L e r.1)) j := by
    intro L e n r hr h0 y hy j hj
    obtain ⟨ω, H, μ, j', hW⟩ := QPD7.rowWit_of_base hr
    have hloc := QUSup.locRunHyp_F3_of_opIng P q hγ hW ((F3g Crec P q).D L) y (hop L e n r hr h0 y hy)
    exact tabCanon_of_locRun (F3g Crec P q) par' γ L e r y (QUP3.F3_Dg (Crec := Crec) P q L) _
      (QPS3.herm_start (rowI (F3g Crec P q) par' γ L e n r) y) hloc hj
  exact QPD7.gaugeStmt_routeA_F3_opIng P q par' hγ hop hG hTC

end QRRA
