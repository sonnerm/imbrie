import imbrie.QRRARoute
import imbrie.QRS3Ctx
import imbrie.QRD7Gen
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QXFinal3

/-! # QRRAEnd · S3 (P6, the endpoint frame bound) on the repaired route `routeAC`

Log: `imbrie/QR_RA_log.md`. The route changed only in its table modes (canonical at the frozen births), so the
gauge run whose birth matrices P6 reads is a different run: `ZgCG`/`KgCG` (tables `modeOf ρ.tst`) replace
`ZgTG`/`KgTG` (tables `false`). Everything else of `QPFRowGen.endGR_P6` carries over:

* `HermStartG`: unchanged (`QPS3.hermStartG`); the gauge run is Hermitian for every mode (`hermSt_wRunR_any`).
* `CtxG`: unchanged (same frozen births, same base-point birth matrix `KbG`: `ixG_routeAC`).
* **New input `TabCanonBase`**: P3a at the base point (`zgCG_base`) now needs (TC) at the tested births of the
  run at `x` (the canonical table written by the gauge run must be the run's own table). It follows from
  `LocRunHypG` (`tabCanonBase_of_loc`); at `F3` it is the residual `QRD7.CollarOpIn` (`tabCanonBase_F3`), the
  same residual that `QRD7.gaugeStmt_routeART_F3` already carries.
* `RelModG` → **`RelModGC`**: the same Prop with the gauge run of `routeAC` (`KgCG` for `KgTG`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRRA

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPT1Price QPRLK QPDRA2

section Gen
variable (ρ : FormalRow)

/-- The post-pass state at clock `j` of the gauge run of `routeAC`, base `x`, at `y`. -/
abbrev ZgCG (x y : ρ.κ → ℝ) (j : ℕ) : GState ρ.L :=
  FC.wPassC ρ.par' (W ρ y) (runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x y) (modeOf ρ.tst) y j)

/-- The birth matrix of the frozen birth `b` in that gauge run. -/
abbrev KgCG (x y : ρ.κ → ℝ) (b : Bix) : Op ρ.L := birthOp (W ρ x).P (ZgCG ρ x y b.1) b.2.1 b.2.2.1

/-- **Named residual: (TC) at the base point** (the tested births of the run at `x` write canonical tables). -/
def TabCanonBase : Prop := ∀ x ∈ ρ.dom, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j

/-- **Named residual: the relative modulus on `routeAC`** (`RelModG` with the gauge run of `routeAC`). -/
def RelModGC (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (θ : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (routeAC ρ), ‖KgCG ρ x y b - KbG ρ x b‖ ≤ gLG ρ x b * rho S (θ b) x y

/-- `CtxG` reads only the frozen births and the base point: it is the same Prop on `routeAC`. -/
theorem ctxG_routeAC_iff : CtxG ρ ↔ ∀ x ∈ ρ.dom, ∀ b ∈ IxG (routeAC ρ), SlicesOnGuardG ρ x b := Iff.rfl

theorem kgCG_herm (x : ρ.κ → ℝ) (y : ρ.κ → ℝ) (b : Bix) : (KgCG ρ x y b).IsHermitian :=
  I1VFrame.birthOp_herm _ _
    (hermSt_wRunR_any (par := ρ.par') (W := W ρ y) (R := gaugeProvG ρ ρ.tst (pvAG ρ) x y)
      (cn := modeOf ρ.tst) (ω := ρ.emb y) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist)
      (QPS3.herm_start ρ y) b.1).2 _ _

/-- **The comparison frame of a tested birth on `routeAC`**. -/
theorem piR_routeAC (x y : ρ.κ → ℝ) {b : Bix} (hT : ρ.tst b) :
    ((piR (routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) =
      QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (KgCG ρ x y b) := by
  obtain ⟨j, q⟩ := b
  show mixProv ρ.tst (pvAG ρ x) (ownG ρ y) j q (ZgCG ρ x y j) = _
  unfold mixProv
  rw [ite_eq_left hT]
  rfl

/-- **P3a at the base point on `routeAC`**: with a canonical rule and (TC) at the tested births of the run at
`x`, the gauge run of base `x` read at `x` IS the run. -/
theorem zgCG_base (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x : ρ.κ → ℝ} {j : ℕ}
    (htc : ∀ j' < j, QRD7.TabCanonG ρ (modeOf ρ.tst) x j') : ZgCG ρ x x j = zG ρ x j := by
  have h0 := QPS3.herm_start ρ x
  have hrun : runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x x) (modeOf ρ.tst) x j =
      runG ρ (ownG ρ x) (fun _ _ => false) x j := by
    refine wRunR_mode_congr ρ.par' (W ρ x) _ _ _ _ _ j (fun j' _ q _ => ?_) (fun j' hj' τ hτ => ?_)
    · by_cases hT : ρ.tst (j', q)
      · simp only [gaugeProvG, mixProv, hT, ↓reduceIte]
        exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ h0 (j', q))
      · simp only [gaugeProvG, mixProv, hT, ↓reduceIte]
    · have hT : ρ.tst (j', (birthsAt ρ.hist j').get τ.1) := by
        by_contra hn
        exact hτ (decide_eq_false hn)
      exact htc j' hj' τ (decide_eq_true hT)
  show FC.wPassC ρ.par' (W ρ x) (runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x x) (modeOf ρ.tst) x j) = _
  rw [hrun]
  rfl

/-- **P6 on `routeAC` at a generic row, on a pair set, gap factor `c`.** Same as `QPFRowGen.endGR_P6` except:
the route (`routeAC` for `routeARTG`), the new input `TabCanonBase`, and `RelModGC` for `RelModG`. -/
theorem endGR_P6_AC {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) (hgap : TestGapG ρ c)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θ : Bix → ρ.κ → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) (hstart : HermStartG ρ) (hctx : CtxG ρ)
    (htc : TabCanonBase ρ) (hrel : RelModGC ρ Pr S θ) :
    QPFRowRad.EndGR (routeAC ρ) Pr S (fun b _ c' =>
      4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') := by
  intro x y hxy b hb
  obtain ⟨hx, hy⟩ := hPd x y hxy
  have hbx := Finset.mem_filter.1 hb
  have hT : ρ.tst b := hbx.2
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 hbx.1).1
  have hx0 := hstart x hx
  have hπx : ((piR (routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = refG ρ x b := by
    rw [piR_routeAC ρ x x hT]
    have hK : KgCG ρ x x b = KbG ρ x b := by
      show birthOp (W ρ x).P (ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
      rw [zgCG_base ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc))]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
  have hg : 0 < gLG ρ x b := (hgap x hx b hbx.1 hT).1
  have hmain := endpoint_testedG ρ hc hD (hgap x hx b hbx.1 hT) (hctx x hx b hb) hx0
    (KgCG ρ x y b) (kgCG_herm ρ x y b)
  have e2 : dist (piR (routeAC ρ) x y b) (piR (routeAC ρ) x x b) =
      ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (KgCG ρ x y b)).val - (refG ρ x b).val‖ := by
    show dist ((piR (routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ)
      ((piR (routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = _
    rw [piR_routeAC ρ x y hT, hπx]
    exact QUO2b.dist_unitary _ _
  rw [e2, QUO2b.rho_smul]
  refine hmain.trans ?_
  rw [div_le_iff₀ hg]
  calc 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
        ‖KgCG ρ x y b - KbG ρ x b‖
      ≤ 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
          (gLG ρ x b * rho S (θ b) x y) := by
        gcongr
        exact hrel x y hxy b hb
    _ = _ := by ring

/-- `TabCanonBase` from `LocRunHypG` at every point of the domain (rule `D_full`). -/
theorem tabCanonBase_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hloc : ∀ x ∈ ρ.dom, QRD7.LocRunHypG ρ x) : TabCanonBase ρ :=
  fun x hx _ hj => tabCanonG_of_loc ρ hD _ x (hloc x hx) hj

end Gen

/-! ## At `F3` (Type I) -/

section F3
open QXFinal3

/-- **`TabCanonBase` at the Type I row of `F3` from `QRD7.CollarOpIn`** (the residual of D7's route-ART gauge
statement): `LocRunHyp` at every point of `Dr''` (`QUSup.locRunHyp_F3_of_opIn` with `QRD7.opInLoc_F3`), then
(TC) by `tabCanon_of_locRun`. -/
theorem tabCanonBase_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) (h0 : jOf (F3 P q).par e ≠ 0) :
    TabCanonBase (rowI (F3 P q) par' γ L e n r) := by
  intro x hx j hj
  obtain ⟨ω, H, μ, j', hW⟩ := QPD7.rowWit_of_base hr
  have hloc := QUSup.locRunHyp_F3_of_opIn P q hγ hW ((F3 P q).D L) x
    (fun t ht => QRD7.opInLoc_F3 P q hγ hcol hr h0 hx ht)
  exact tabCanon_of_locRun (F3 P q) par' γ L e r x (QUP3.F3_D P q L)
    (modeOf (rowI (F3 P q) par' γ L e n r).tst) (QPS3.herm_start _ x) hloc hj

/-- **S3 on `routeAC` at `F3`, Type I**: as `QRS3.endGR_P6_F3`, with `TabCanonBase` (discharged from
`CollarOpIn` by `tabCanonBase_F3`) and `RelModGC` in place of `RelModG`. -/
theorem endGR_P6_F3_AC (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop} {S : Finset (coords e)}
    (θ : QUO2aRun.Bix → (coords e) → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ Dr'' (F3 P q) par' γ L e n r ∧ y ∈ Dr'' (F3 P q) par' γ L e n r)
    (htc : TabCanonBase (rowI (F3 P q) par' γ L e n r))
    (hrel : RelModGC (rowI (F3 P q) par' γ L e n r) Pr S θ) :
    QPFRowRad.EndGR (routeAC (rowI (F3 P q) par' γ L e n r)) Pr S (fun b _ c' =>
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6_AC (rowI (F3 P q) par' γ L e n r) (by norm_num : (0 : ℝ) < 2)
    (QPDFull.Dfull_canon L) (QPFRow.testGap_rowI _ _ _ _ _ _ _) θ hPd
    (QPS3.hermStartG _) (QRS3.ctxG_F3 P q hγ hcp hcp' hr0 hr) htc hrel

/-- **The same from `CollarOpIn`.** -/
theorem endGR_P6_F3_AC' (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty) (h0 : jOf (F3 P q).par e ≠ 0)
    {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop} {S : Finset (coords e)}
    (θ : QUO2aRun.Bix → (coords e) → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ Dr'' (F3 P q) par' γ L e n r ∧ y ∈ Dr'' (F3 P q) par' γ L e n r)
    (hrel : RelModGC (rowI (F3 P q) par' γ L e n r) Pr S θ) :
    QPFRowRad.EndGR (routeAC (rowI (F3 P q) par' γ L e n r)) Pr S (fun b _ c' =>
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6_F3_AC P q hγ hcp hcp' hr0 hr θ hPd (tabCanonBase_F3 P q hγ hcol hr h0) hrel

end F3

end QRRA

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRRA
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPT1Price QPRLK QPDRA2
open QXFinal3

theorem tabCanonBase_F3g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hcol : (QRD7.CollarOpIng Crec) P q par' γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) (h0 : jOf (F3g Crec P q).par e ≠ 0) :
    TabCanonBase (rowI (F3g Crec P q) par' γ L e n r) := by
  intro x hx j hj
  obtain ⟨ω, H, μ, j', hW⟩ := QPD7.rowWit_of_base hr
  have hloc := QUSup.locRunHyp_F3_of_opIng P q hγ hW ((F3g Crec P q).D L) x
    (fun t ht => QRD7.opInLoc_F3g P q hγ hcol hr h0 hx ht)
  exact tabCanon_of_locRun (F3g Crec P q) par' γ L e r x (QUP3.F3_Dg (Crec := Crec) P q L)
    (modeOf (rowI (F3g Crec P q) par' γ L e n r).tst) (QPS3.herm_start _ x) hloc hj

theorem endGR_P6_F3_ACg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty)
    {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop} {S : Finset (coords e)}
    (θ : QUO2aRun.Bix → (coords e) → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ Dr'' (F3g Crec P q) par' γ L e n r ∧ y ∈ Dr'' (F3g Crec P q) par' γ L e n r)
    (htc : TabCanonBase (rowI (F3g Crec P q) par' γ L e n r))
    (hrel : RelModGC (rowI (F3g Crec P q) par' γ L e n r) Pr S θ) :
    QPFRowRad.EndGR (routeAC (rowI (F3g Crec P q) par' γ L e n r)) Pr S (fun b _ c' =>
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6_AC (rowI (F3g Crec P q) par' γ L e n r) (by norm_num : (0 : ℝ) < 2)
    (QPDFull.Dfull_canon L) (QPFRow.testGap_rowI _ _ _ _ _ _ _) θ hPd
    (QPS3.hermStartG _) (QRS3.ctxG_F3g P q hγ hcp hcp' hr0 hr) htc hrel

theorem endGR_P6_F3_AC'g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hcol : (QRD7.CollarOpIng Crec) P q par' γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty) (h0 : jOf (F3g Crec P q).par e ≠ 0)
    {Pr : (coords e → ℝ) → (coords e → ℝ) → Prop} {S : Finset (coords e)}
    (θ : QUO2aRun.Bix → (coords e) → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ Dr'' (F3g Crec P q) par' γ L e n r ∧ y ∈ Dr'' (F3g Crec P q) par' γ L e n r)
    (hrel : RelModGC (rowI (F3g Crec P q) par' γ L e n r) Pr S θ) :
    QPFRowRad.EndGR (routeAC (rowI (F3g Crec P q) par' γ L e n r)) Pr S (fun b _ c' =>
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c') :=
  endGR_P6_F3_ACg P q hγ hcp hcp' hr0 hr θ hPd (tabCanonBase_F3g P q hγ hcol hr h0) hrel

end QRRA
