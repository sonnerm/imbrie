import imbrie.QRM12I
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QUO2aRun
import imbrie.QPRun
import imbrie.QPT2CatCode

/-! # QRM12W3 · M12 W3: the `ctx` and `tc` fields of `RowData` at the cone-demoted Type II row

Log: `QR_M12W3_log.md`. New file; nothing existing edited.

* §1 cone demotion is monotone for the zone hypotheses (`zoneCtxG_withTst`, `zoneRunG_withTst`): `withTst ρ T`
  has the same run, domain and clock, and fewer tested births.
* §2 `LocRunHypG` does not read the tested births (`locRunHypG_withTst`, `Iff`).
* §3 the two fields at the demoted row: `ctx_withTst_of_zoneRun`, `ctx_withTst_of_zoneCtx`,
  `tc_withTst_of_loc` (generic), and their instances at `rowII` with `D = domRGap`
  (`ctx_rowII_demoted`, `tc_rowII_demoted`, `ctxTc_rowII_demoted`).
The zone hypothesis at `rowII` (`QPS3.ZoneCtxG` / `ZoneRunG`) and `LocRunHypG` are NAMED inputs: the tree has
no class-run zone bundle along `x ∈ D_c` (see the log).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12W3
open MBL ImbrieModel PX QPFRow QPFRowGen QUO2aRun QPRun

/-! ## 1. Zone hypotheses are monotone under demotion -/

/-- The tested births of the demoted row are tested births of the row. -/
theorem ixG_withTst (ρ : FormalRow) (T : Bix → Prop) {b : Bix}
    (hb : b ∈ IxG (routeARTG (QRM12.withTst ρ T))) : b ∈ IxG (routeARTG ρ) :=
  Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2.1⟩

/-- **`ZoneCtxG` passes to the demoted row** (same run and domain; the tested births only shrink). -/
theorem zoneCtxG_withTst (ρ : FormalRow) (T : Bix → Prop) (h : QPS3.ZoneCtxG ρ) :
    QPS3.ZoneCtxG (QRM12.withTst ρ T) :=
  fun x hx b hb => h x hx b (ixG_withTst ρ T hb)

/-- **`ZoneRunG` passes to the demoted row**, with the same zones and value boxes. -/
theorem zoneRunG_withTst (ρ : FormalRow) (T : Bix → Prop) {Zf Vf : (ρ.κ → ℝ) → ℕ → Finset (Fin ρ.L)}
    (h : QPS3.ZoneRunG ρ Zf Vf) : QPS3.ZoneRunG (QRM12.withTst ρ T) Zf Vf where
  zinv := h.zinv
  sub := h.sub
  gs := h.gs
  tst := fun x hx b hb => h.tst x hx b (ixG_withTst ρ T hb)

/-! ## 2. `LocRunHypG` does not read the tested births -/

theorem locRunHypG_withTst (ρ : FormalRow) (T : Bix → Prop) (y : ρ.κ → ℝ) :
    QRD7.LocRunHypG (QRM12.withTst ρ T) y ↔ QRD7.LocRunHypG ρ y := Iff.rfl

/-! ## 3. The fields at a demoted row -/

section Generic
variable {ρ : FormalRow} (T : Bix → Prop) {D : Set (ρ.κ → ℝ)}

/-- **`ctx` at the demoted row from `ZoneRunG` at the plain row.** -/
theorem ctx_withTst_of_zoneRun (hDd : D ⊆ ρ.dom) {Zf Vf : (ρ.κ → ℝ) → ℕ → Finset (Fin ρ.L)}
    (hz : QPS3.ZoneRunG ρ Zf Vf) :
    ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC (QRM12.withTst ρ T)), SlicesOnGuardG (QRM12.withTst ρ T) x b :=
  QRM12.ctx_of_zone (ρ := QRM12.withTst ρ T) hDd
    (QPS3.zoneCtx_of_zoneRun _ (zoneRunG_withTst ρ T hz))

/-- **`ctx` at the demoted row from `ZoneCtxG` at the plain row** (the weakest zone input). -/
theorem ctx_withTst_of_zoneCtx (hDd : D ⊆ ρ.dom) (hz : QPS3.ZoneCtxG ρ) :
    ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC (QRM12.withTst ρ T)), SlicesOnGuardG (QRM12.withTst ρ T) x b :=
  QRM12.ctx_of_zone (ρ := QRM12.withTst ρ T) hDd (zoneCtxG_withTst ρ T hz)

/-- **`tc` at the demoted row from `LocRunHypG` at the PLAIN row** (`LocRunHypG` does not read `tst`;
(TC) is proved for every table mode, so the demoted mode is covered). -/
theorem tc_withTst_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (hloc : ∀ x ∈ D, QRD7.LocRunHypG ρ x) :
    ∀ x ∈ D, ∀ j < (QRM12.withTst ρ T).clock,
      QRD7.TabCanonG (QRM12.withTst ρ T) (modeOf (QRM12.withTst ρ T).tst) x j :=
  QRM12.tc_of_loc (ρ := QRM12.withTst ρ T) hD hloc

/-- The two fields together, as in `RowData` at the demoted row. -/
theorem ctxTc_withTst (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (hDd : D ⊆ ρ.dom)
    (hz : QPS3.ZoneCtxG ρ) (hloc : ∀ x ∈ D, QRD7.LocRunHypG ρ x) :
    (∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC (QRM12.withTst ρ T)), SlicesOnGuardG (QRM12.withTst ρ T) x b) ∧
    (∀ x ∈ D, ∀ j < (QRM12.withTst ρ T).clock,
      QRD7.TabCanonG (QRM12.withTst ρ T) (modeOf (QRM12.withTst ρ T).tst) x j) :=
  ⟨ctx_withTst_of_zoneCtx T hDd hz, tc_withTst_of_loc T hD hloc⟩

end Generic

/-! ## 4. The Type II row -/

section TypeII
open QPT2Cat QPFRowGen

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (sp : ℕ → ℝ) (h : KRow)

/-- **`ctx` at the cone-demoted Type II row on `D_c^{gap}`**, from `ZoneCtxG` at the plain `rowII`. The
domain inclusion `D_c^{gap} ⊆ D_c` is proved (`QPGateL.domRGap_sub`). -/
theorem ctx_rowII_demoted (hz : QPS3.ZoneCtxG (QPFRow.rowII T F γ L e c h)) :
    ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ IxG (QRRA.routeAC
        (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h))),
      SlicesOnGuardG (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)) x b :=
  ctx_withTst_of_zoneCtx _ (fun _ hx => QPGateL.domRGap_sub T F γ L e c hx) hz

/-- **`tc` at the cone-demoted Type II row on `D_c^{gap}`**, from `LocRunHypG` of the class run at the
PLAIN `rowII` on `D_c^{gap}` (rule `D_full`). -/
theorem tc_rowII_demoted (hD : F.D L = QPDFull.Dfull L)
    (hloc : ∀ x ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (QPFRow.rowII T F γ L e c h) x) :
    ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)).clock,
      QRD7.TabCanonG (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h))
        (modeOf (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)).tst) x j :=
  tc_withTst_of_loc (ρ := QPFRow.rowII T F γ L e c h) (D := QPGateL.domRGap T F γ L e c)
    (QRM12.inCone sp h) hD hloc

/-- **`ctx` and `tc` of `RowData` at the cone-demoted Type II row**, from `ZoneCtxG (rowII …)` and
`LocRunHypG (rowII …)` on `D_c^{gap}`. -/
theorem ctxTc_rowII_demoted (hD : F.D L = QPDFull.Dfull L)
    (hz : QPS3.ZoneCtxG (QPFRow.rowII T F γ L e c h))
    (hloc : ∀ x ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (QPFRow.rowII T F γ L e c h) x) :
    (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ IxG (QRRA.routeAC
        (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h))),
      SlicesOnGuardG (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)) x b) ∧
    (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)).clock,
      QRD7.TabCanonG (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h))
        (modeOf (QRM12.withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h)).tst) x j) :=
  ⟨ctx_rowII_demoted T F γ L e c sp h hz, tc_rowII_demoted T F γ L e c sp h hD hloc⟩

/-- **The rule of `F3g` is `D_full`** (`rfl`; W0's fact, restated here only to discharge `hD`). -/
theorem dfull_F3g (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (L : ℕ) :
    (QXFinal3.F3g Crec P QUConst.qStar).D L = QPDFull.Dfull L := rfl

/-- **`ctx` and `tc` at the cone-demoted Type II row of `F3g`** (the target of W3): conditional on
`ZoneCtxG (rowII …)` and `LocRunHypG (rowII …)` on `D_c^{gap}`. -/
theorem ctxTc_rowII_F3g (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (c : T2Class) (h : KRow)
    (hz : QPS3.ZoneCtxG (QPFRow.rowII (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar)
      γ L e c h))
    (hloc : ∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c,
      QRD7.LocRunHypG (QPFRow.rowII (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar)
        γ L e c h) x) :
    let ρ := QPFRow.rowII (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c h
    (∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c,
        ∀ b ∈ IxG (QRRA.routeAC (QRM12.withTst ρ (QRM12.inCone sp h))),
          SlicesOnGuardG (QRM12.withTst ρ (QRM12.inCone sp h)) x b) ∧
    (∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e c,
        ∀ j < (QRM12.withTst ρ (QRM12.inCone sp h)).clock,
          QRD7.TabCanonG (QRM12.withTst ρ (QRM12.inCone sp h))
            (modeOf (QRM12.withTst ρ (QRM12.inCone sp h)).tst) x j) :=
  ctxTc_rowII_demoted _ _ γ L e c sp h (dfull_F3g Crec P L) hz hloc

end TypeII

end QRM12W3
