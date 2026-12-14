import imbrie.QRM12W3
import imbrie.I1OpStep
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QUO2aRun
import imbrie.QPRun
import imbrie.QPT2CatDef

/-! # QRM12Z · M12 zone bundle (W2/W3): the bundle on `D_c^{gap}` only; (S) from the gap clause

Log: `QR_M12Z_log.md`. New file; nothing existing edited.

The `RowData` fields `gauge`, `ctx`, `tc` live on the point set `D` (at M12: `D_c^{gap}`), but the existing
reductions (`QRM12.gaugeGR_of_loc`, `QRM12.ctx_of_zone`, W0's `gaugeGR_target`, W3's `ctxTc_rowII_F3g`) ask the
zone bundle on the whole row domain `ρ.dom = D_c`. Off `D_c^{gap}` the pivots have no gap test, so (S) has no source
there.

* §1 **Domain restriction.** `withDom ρ D` (the row with domain `D`; nothing else changes): `GaugeGR`,
  `SlicesOnGuardG`, `TabCanonG` do not read the domain. `gaugeGR_of_locOn`: the gauge field on `D` from
  `LocRunHypG` and (S) on `D` only. `ZoneCtxGOn ρ D` and `ctx_of_zoneOn`: the slice context on `D` from the zone
  hypothesis on `D` only.
* §2 **(S) from the gap test and the slice context** (Type I's `QUP3Gauge.simpleTested_of`, generic):
  `simpleG_of_gapCtx`; at the demoted Type II row on `D_c^{gap}`: `simpleG_rowII_gap` (from `GapClause`,
  through `QPGeoFz.testGap2_domRGap`, and `ctx`).
* §3 **The gauge field on `D_c^{gap}`** at the demoted row from `LocRunHypG` on `D_c^{gap}` and `ZoneCtxGOn` (no
  (S) hypothesis left): `gaugeGR_rowII_gap`; and `ctx`, `tc` on `D_c^{gap}`: `ctxTc_rowII_gap`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12Z
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep QPFRow QPFRowGen QUO2aRun QPRun QPT2Cat

/-! ## 1. Domain restriction -/

/-- **The row with domain `D`** (everything else unchanged). -/
abbrev withDom (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) : FormalRow := { ρ with dom := D }

/-- **The zone hypothesis of `CtxG` on a point set `D` only.** -/
def ZoneCtxGOn (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) : Prop := QPS3.ZoneCtxG (withDom ρ D)

theorem zoneCtxGOn_of (ρ : FormalRow) {D : Set (ρ.κ → ℝ)} (hDd : D ⊆ ρ.dom) (h : QPS3.ZoneCtxG ρ) :
    ZoneCtxGOn ρ D :=
  fun x hx b hb => h x (hDd hx) b hb

/-- `ZoneCtxGOn` passes to a demoted row (as `QRM12W3.zoneCtxG_withTst`). -/
theorem zoneCtxGOn_withTst (ρ : FormalRow) (T : Bix → Prop) {D : Set (ρ.κ → ℝ)} (h : ZoneCtxGOn ρ D) :
    ZoneCtxGOn (QRM12.withTst ρ T) D :=
  fun x hx b hb => h x hx b (QRM12W3.ixG_withTst _ T hb)

section Gen
variable {ρ : FormalRow} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}

/-- **The gauge field on `D` from `LocRunHypG` and (S) on `D` only** (D7 at the row with domain `D`). -/
theorem gaugeGR_of_locOn (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (h0 : ρ.clock ≠ 0)
    (hloc : ∀ y ∈ D, QRD7.LocRunHypG ρ y)
    (hS : ∀ y ∈ D, ∀ j < ρ.clock, QRD7.SimpleG ρ ρ.tst y j)
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) :
    QPFRowRad.GaugeGR (QRRA.routeAC ρ) D Pr :=
  QRM12.gaugeGR_of_loc (ρ := withDom ρ D) hD h0 hloc hS subset_rfl hPd

/-- **The slice context on `D` from the zone hypothesis on `D` only.** -/
theorem ctx_of_zoneOn (hz : ZoneCtxGOn ρ D) :
    ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b :=
  QRM12.ctx_of_zone (ρ := withDom ρ D) subset_rfl hz

end Gen

/-! ## 2. (S) from the gap test and the slice context -/

section Simple
variable (ρ : FormalRow)

/-- **(S) at a point and a clock** from the gap test (any factor `c > 0`) and `SlicesOnGuardG` at every tested
birth of the clock: every slice of the birth matrix is Hermitian with `c g_B`-separated, hence distinct,
eigenvalues. -/
theorem simpleG_of_gapCtx {T : Bix → Prop} {c : ℝ} (hc : 0 < c) (y : ρ.κ → ℝ) (j : ℕ)
    (hgap : ∀ τ : TIx ρ.L (QRD7.bsG ρ j), T (j, (QRD7.bsG ρ j).get τ.1) →
      GapC (W ρ y) (ρ.emb y) 0 (zG ρ y j) ((QRD7.bsG ρ j).get τ.1) c)
    (hctx : ∀ τ : TIx ρ.L (QRD7.bsG ρ j), T (j, (QRD7.bsG ρ j).get τ.1) →
      SlicesOnGuardG ρ y (j, (QRD7.bsG ρ j).get τ.1)) :
    QRD7.SimpleG ρ T y j := by
  intro τ hT e'
  set b : Bix := (j, (QRD7.bsG ρ j).get τ.1) with hb
  have h0 := QPS3.herm_start ρ y
  have hK := fun e'' => slicesG_herm ρ h0 b e''
  have hg := hgap τ hT
  have hgpos : 0 < c * gLG ρ y b := mul_pos hc hg.1
  refine ⟨hK e', QPGauge.injective_of_gap (hK e') hgpos ?_⟩
  intro a a' haa
  obtain ⟨y', hy'⟩ := hctx τ hT e'
  have h1 : c * gLG ρ y b ≤
      |I1WRun.lam (KbG ρ y b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a -
        I1WRun.lam (KbG ρ y b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a'| :=
    hg.2 y' a a' haa
  have hH : (BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ y b)
      (I1WRun.ctxOut (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y')).IsHermitian := by
    rw [← hy']
    exact hK e'
  have hl : ∀ a'', I1WRun.lam (KbG ρ y b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a'' =
      hH.eigenvalues a'' := by
    intro a''
    unfold I1WRun.lam
    simp only [hH, ↓reduceDIte]
  rw [hl, hl] at h1
  rw [QUGaugeBorel.eigenvalues_congr hy' (hK e') hH]
  exact h1

/-- A birth of clock `j < clock` of the history that the row tests is an element of `IxG (routeAC ρ)`. -/
theorem mem_ixG_of (ρ : FormalRow) {j : ℕ} (hj : j < ρ.clock) (τ : TIx ρ.L (QRD7.bsG ρ j))
    (hT : ρ.tst (j, (QRD7.bsG ρ j).get τ.1)) : (j, (QRD7.bsG ρ j).get τ.1) ∈ IxG (QRRA.routeAC ρ) :=
  Finset.mem_filter.2 ⟨(mem_bixG ρ).2 ⟨hj, List.get_mem _ _⟩, hT⟩

/-- **(S) on `D` at every clock** from the gap test on `D` at the tested births and the slice context on `D`. -/
theorem simpleG_on {D : Set (ρ.κ → ℝ)} {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b) :
    ∀ y ∈ D, ∀ j < ρ.clock, QRD7.SimpleG ρ ρ.tst y j := by
  intro y hy j hj
  refine simpleG_of_gapCtx ρ hc y j (fun τ hT => ?_) (fun τ hT => hctx y hy _ (mem_ixG_of ρ hj τ hT))
  have hb : ((j, (QRD7.bsG ρ j).get τ.1) : Bix) ∈ bixG ρ :=
    (Finset.mem_filter.1 (mem_ixG_of ρ hj τ hT)).1
  exact hgap y hy (j, (QRD7.bsG ρ j).get τ.1) hb hT

end Simple

/-! ## 3. The three fields at the demoted Type II row on `D_c^{gap}` -/

section TypeII
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class}

/-- The demoted Type II row. -/
abbrev rowT (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow)
    (Tt : Bix → Prop) : FormalRow :=
  QRM12.withTst (rowII T F γ L e c h) Tt

/-- **The gap test at factor 2 on `D_c^{gap}` at the demoted row** (`testGap2_domRGap`). -/
theorem testGap2_rowT (hϑ : T.ϑ = T.fp.ϑ) (h : QPT2Cat.KRow) (Tt : Bix → Prop) :
    ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ bixG (rowT T F γ L e c h Tt), (rowT T F γ L e c h Tt).tst b →
      GapC (W (rowT T F γ L e c h Tt) x) ((rowT T F γ L e c h Tt).emb x) 0
        (zG (rowT T F γ L e c h Tt) x b.1) b.2 2 :=
  fun x hx b _ hb => QPGeoFz.testGap2_domRGap hϑ h x hx b hb.1

/-- **`ctx` and (S) on `D_c^{gap}` at the demoted row from the zone hypothesis on `D_c^{gap}`.** -/
theorem ctxSimple_rowT (hϑ : T.ϑ = T.fp.ϑ) (h : QPT2Cat.KRow) (Tt : Bix → Prop)
    (hz : ZoneCtxGOn (rowII T F γ L e c h) (QPGateL.domRGap T F γ L e c)) :
    (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ IxG (QRRA.routeAC (rowT T F γ L e c h Tt)),
      SlicesOnGuardG (rowT T F γ L e c h Tt) x b) ∧
    ∀ y ∈ QPGateL.domRGap T F γ L e c, ∀ j < h.t,
      QRD7.SimpleG (rowT T F γ L e c h Tt) (rowT T F γ L e c h Tt).tst y j := by
  have hctx := ctx_of_zoneOn (ρ := rowT T F γ L e c h Tt) (zoneCtxGOn_withTst _ Tt hz)
  exact ⟨hctx, simpleG_on _ two_pos (testGap2_rowT hϑ h Tt) hctx⟩

/-- **The gauge field of `RowData` on `D_c^{gap}`** at the demoted row (any demotion `Tt`, any pair set inside
`D_c^{gap}`), from `LocRunHypG` and the zone hypothesis on `D_c^{gap}` only; (S) is discharged. -/
theorem gaugeGR_rowT (hϑ : T.ϑ = T.fp.ϑ) (hD : F.D L = QPDFull.Dfull L) (h : QPT2Cat.KRow) (h0 : h.t ≠ 0)
    (Tt : Bix → Prop) {Pr : (crd (QPT2Cat.QuC e) → ℝ) → (crd (QPT2Cat.QuC e) → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y → x ∈ QPGateL.domRGap T F γ L e c ∧ y ∈ QPGateL.domRGap T F γ L e c)
    (hz : ZoneCtxGOn (rowII T F γ L e c h) (QPGateL.domRGap T F γ L e c))
    (hloc : ∀ y ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (rowII T F γ L e c h) y) :
    QPFRowRad.GaugeGR (QRRA.routeAC (rowT T F γ L e c h Tt)) (QPGateL.domRGap T F γ L e c) Pr :=
  gaugeGR_of_locOn (ρ := rowT T F γ L e c h Tt) hD h0 hloc (ctxSimple_rowT hϑ h Tt hz).2 hPd

/-- **`ctx` and `tc` of `RowData` on `D_c^{gap}`** at the demoted row from the zone hypothesis and `LocRunHypG`
on `D_c^{gap}` (W3's `ctxTc_rowII_demoted` with the hypotheses on `D_c^{gap}` instead of `D_c`). -/
theorem ctxTc_rowT (hD : F.D L = QPDFull.Dfull L) (h : QPT2Cat.KRow) (Tt : Bix → Prop)
    (hz : ZoneCtxGOn (rowII T F γ L e c h) (QPGateL.domRGap T F γ L e c))
    (hloc : ∀ y ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (rowII T F γ L e c h) y) :
    (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ IxG (QRRA.routeAC (rowT T F γ L e c h Tt)),
      SlicesOnGuardG (rowT T F γ L e c h Tt) x b) ∧
    (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowT T F γ L e c h Tt).clock,
      QRD7.TabCanonG (rowT T F γ L e c h Tt) (modeOf (rowT T F γ L e c h Tt).tst) x j) :=
  ⟨ctx_of_zoneOn (ρ := rowT T F γ L e c h Tt) (zoneCtxGOn_withTst _ Tt hz),
    QRM12.tc_of_loc (ρ := rowT T F γ L e c h Tt) hD hloc⟩

end TypeII

end QRM12Z
