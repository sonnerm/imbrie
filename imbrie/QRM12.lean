import imbrie.QPGeoFzRows
import imbrie.QRRAEnd
import imbrie.QRRAGauge
import imbrie.QRM11
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPDRA2Ext
import imbrie.QPFRowRad
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QXFinal3
import imbrie.QPSpineSel
import imbrie.QPBXTCLinkF3

/-! # QRM12 · M12: `FrozenRowsJD` on ONE generic row, reduced to named leaves; the Type II instance

Round of 2026-12-09, prefix `QRM12`. Log: `QR_M12_log.md`. Work order: `QRM12_workorder.md`. New file; no
existing file edited.

**Route (decision: generic row, not a port).** The decay bundle `QPGeoFz.RowBoundD` is already stated on a
generic `QPFRow.FormalRow`, a generic point set `D` and a generic pair set `Pr`. So the frame route is proved
ONCE here, at an arbitrary row, on the repaired route `QRRA.routeAC ρ` (tested births frozen with the aligned
provider, canonical tables at the frozen births), and instantiated at `rowII` with `D = D_c^{gap}`,
`Pr = JointP` (the joint pairs of `v`'s group). The Type I instance is the same theorem at `rowI` with radial
pairs (`QPFRowRad.radP_eq_jointP`).

**What is proved.**
* §1 joint pairs: `jointP_dom` (both points in `D_c`), `jointP_off` (the points agree off the group's pivot
  blocks, so `ρ_S` sees every coordinate that moves).
* §2 `endGR_P6_ACD`: P6 on `routeAC` with every hypothesis asked only on the point set `D` (the gap test, the
  slice context and (TC) at the base points), instead of on all of `ρ.dom`. This is what makes the gap test
  available at Type II: `testGap2_domRGap` holds on `D_c^{gap}`, not on `D_c`.
* §3 `RowData` (the per-row leaf bundle) and **`rowBoundD_of_data`**: `RowBoundD ρ D Pr lead S kind C d* Ld`
  from a `RowData`, at any row.
* §4 `sensPsiGR_of_split` (S2's Φ part from `QRRA.sensGR_AC` plus a frame-sensitivity bound of `Lam`; see the
  log, §2.3, for why this split is NOT expected to suffice for `WDecay` at a core own block),
  `gaugeGR_of_loc` (the gauge field from `LocRunHypG` and (S) on `D_c`, through `QRRA.gaugeG_routeAC`),
  `tc_of_loc` ((TC) on `D` from `LocRunHypG` on `D`).
* §5 Type II: `FrozenDataII` (FROZEN leaf: a `RowData` at every admissible plan, row and own-block witness),
  **`frozenRowsJD_of_data`**, and **`geoOpenRg_of_data`** / `geoOpenR_of_data`: the `geo` input of the top
  theorem from `SliceHomR` (M11) and `FrozenDataII` (M12).

The fields of `RowData` are the M12 leaves (work order): `gauge` (D7 at `rowII`), `lead` (state-level lead
gauge, new), `sens` (S2 in Ψ form at joint pairs), `ctx`, `tc`, `rel` (S3 residuals at `rowII`), `frozen` (S4 at
joint pairs, at the frozen shares `betaFz`), `decay` (`WDecay`, M12 proper).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRM12
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a QPFRow QPFRowGen QPRun QPDRA2

/-! ## 1. Joint pairs -/

section Joint
variable {κ ι : Type*}

/-- **The points of a joint pair agree off the pivot blocks.** -/
theorem jointP_off {D : Set (κ → ℝ)} {b : κ → Option ι} {x y : κ → ℝ}
    (h : QPFRowRad.JointP D b x y) (k : κ) (hk : b k = none) : x k = y k := by
  obtain ⟨-, -, u, -, rfl⟩ := h
  simp [SLRows.dilB, hk]

/-- A joint pair on a smaller set is a pair of points of the larger set. -/
theorem jointP_dom {D D' : Set (κ → ℝ)} (hD : D ⊆ D') {b : κ → Option ι} {x y : κ → ℝ}
    (h : QPFRowRad.JointP D b x y) : x ∈ D' ∧ y ∈ D' :=
  ⟨hD h.1, hD h.2.1⟩

end Joint

/-! ## 2. P6 on `routeAC` with the hypotheses on a point set -/

section End
variable (ρ : FormalRow)

/-- The endpoint moduli of P6 at gap factor `c` from a relative modulus `θ`. -/
def Mθ (c : ℝ) (θ : Bix → ρ.κ → ℝ) : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ :=
  fun b _ c' => 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c'

/-- **P6 on `routeAC`, hypotheses on a point set `D`** (`QRRA.endGR_P6_AC` with the gap test, the slice
context and (TC) asked only at the base points of `D`; the Hermitian start is unconditional,
`QPS3.herm_start`). -/
theorem endGR_P6_ACD {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θ : Bix → ρ.κ → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hrel : QRRA.RelModGC ρ Pr S θ) :
    QPFRowRad.EndGR (QRRA.routeAC ρ) Pr S (Mθ ρ c θ) := by
  intro x y hxy b hb
  obtain ⟨hx, -⟩ := hPd x y hxy
  have hbx := Finset.mem_filter.1 hb
  have hT : ρ.tst b := hbx.2
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 hbx.1).1
  have hx0 := QPS3.herm_start ρ x
  have hπx : ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = refG ρ x b := by
    rw [QRRA.piR_routeAC ρ x x hT]
    have hK : QRRA.KgCG ρ x x b = KbG ρ x b := by
      show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
      rw [QRRA.zgCG_base ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc))]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
  have hg : 0 < gLG ρ x b := (hgap x hx b hbx.1 hT).1
  have hmain := endpoint_testedG ρ hc hD (hgap x hx b hbx.1 hT) (hctx x hx b hb) hx0
    (QRRA.KgCG ρ x y b) (QRRA.kgCG_herm ρ x y b)
  have e2 : dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) =
      ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (QRRA.KgCG ρ x y b)).val - (refG ρ x b).val‖ := by
    show dist ((piR (QRRA.routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ)
      ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = _
    rw [QRRA.piR_routeAC ρ x y hT, hπx]
    exact QUO2b.dist_unitary _ _
  show dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) ≤
    QPDRA2.rho S (fun c' => 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') x y
  rw [e2, QUO2b.rho_smul]
  refine hmain.trans ?_
  rw [div_le_iff₀ hg]
  calc 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
        ‖QRRA.KgCG ρ x y b - KbG ρ x b‖
      ≤ 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
          (gLG ρ x b * QPDRA2.rho S (θ b) x y) := by
        gcongr
        exact hrel x y hxy b hb
    _ = _ := by ring

end End

/-! ## 3. The per-row leaf bundle and the generic reduction -/

section Generic
open QPFRowRad QPGeoFz QUBxRowsDR

/-- **The M12 leaves at one row** (generic row `ρ`, point set `D`, pair set `Pr`, leading part `lead`,
coordinates `S`, kinds `kind`), on the repaired route `routeAC ρ`. Data: a frame-dependent leading part `Lam`,
sensitivity weights `J` of `Ψ = Φ − Lam`, and the relative modulus `θ` of P6. Fields: the gauge (D7), the lead
gauge, S2 in Ψ form, the three S3 residuals on `D` (slice context, (TC), relative modulus), S4 at the frozen
shares of the kinds, and the decay form of the weights (M12 proper) with the P6 moduli at gap factor `2`. -/
structure RowData (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (kind : ρ.κ → PK) (C : I1BRun.Consts) (dstar : ℝ)
    (Ld : Ledg) where
  Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ
  J : Bix → (ρ.κ → ℝ) → ℝ
  θ : Bix → ρ.κ → ℝ
  gauge : GaugeGR (QRRA.routeAC ρ) D Pr
  leadG : LeadGaugeGR (QRRA.routeAC ρ) D Pr Lam lead
  sens : SensPsiGR (QRRA.routeAC ρ) D Pr Lam J
  ctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b
  tc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j
  rel : QRRA.RelModGC ρ Pr S θ
  frozen : FrozenPsiGR (QRRA.routeAC ρ) Pr Lam S (fun k => betaFz C dstar (kind k))
  decay : WDecay (QRRA.routeAC ρ) D S J (Mθ ρ 2 θ) Ld (fun k => floorK C dstar (kind k))

/-- **The frame route at a generic row** (proved once; Type I and Type II are instances): a `RowData` gives
the decay bundle, under the canonical rule, the gap test at factor `2` on `D`, and pairs inside `D`. -/
theorem rowBoundD_of_data {ρ : FormalRow} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts} {dstar : ℝ}
    {Ld : Ledg} (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) (d : RowData ρ D Pr lead S kind C dstar Ld) :
    RowBoundD ρ D Pr lead S kind C dstar Ld :=
  ⟨QRRA.routeAC ρ, d.Lam, d.J, Mθ ρ 2 d.θ, fun k => betaFz C dstar (kind k), d.gauge, d.leadG, d.sens,
    endGR_P6_ACD ρ (by norm_num) hD hgap d.θ hPd d.ctx d.tc d.rel, d.frozen, fun _ _ => le_rfl, d.decay⟩

end Generic

/-! ## 4. Short reductions of single fields -/

section Fields
open QPFRowRad
variable {ρ : FormalRow} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}

/-- **S2 in Ψ form from the Φ part and a frame-sensitivity bound of `Lam`** (sufficient, triangle
inequality). The Φ part is `QRRA.sensGR_AC` (S2's residual `S2Res`). The split loses the cancellation
between `Φ` and `Lam`; see the log, §2.3. -/
theorem sensPsiGR_of_split {rt : RouteG ρ} {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ}
    {JΦ JL : Bix → (ρ.κ → ℝ) → ℝ} (hΦ : SensGR rt D Pr JΦ)
    (hL0 : ∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ JL b y)
    (hL : ∀ x y, Pr x y → |Lam y (piR rt x y) - Lam y (piR rt x x)| ≤
      ∑ b ∈ IxG rt, JL b y * dist (piR rt x y b) (piR rt x x b)) :
    SensPsiGR rt D Pr Lam (fun b y => JΦ b y + JL b y) := by
  refine ⟨fun b hb y hy => add_nonneg (hΦ.1 b hb y hy) (hL0 b hb y hy), fun x y hxy => ?_⟩
  have h1 := hΦ.2 x y hxy
  have h2 := hL x y hxy
  have e : (PhiR rt y (piR rt x y) - Lam y (piR rt x y)) - (PhiR rt y (piR rt x x) - Lam y (piR rt x x)) =
      (PhiR rt y (piR rt x y) - PhiR rt y (piR rt x x)) - (Lam y (piR rt x y) - Lam y (piR rt x x)) := by
    ring
  rw [e]
  calc _ ≤ |PhiR rt y (piR rt x y) - PhiR rt y (piR rt x x)| + |Lam y (piR rt x y) - Lam y (piR rt x x)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h1 h2
    _ = ∑ b ∈ IxG rt, (JΦ b y + JL b y) * dist (piR rt x y b) (piR rt x x b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The gauge field from D7's local-run hypotheses** (`QRRA.gaugeG_routeAC`), for any `D ⊆ ρ.dom` and
pairs inside `ρ.dom`. -/
theorem gaugeGR_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (h0 : ρ.clock ≠ 0)
    (hloc : ∀ y ∈ ρ.dom, QRD7.LocRunHypG ρ y)
    (hS : ∀ y ∈ ρ.dom, ∀ j < ρ.clock, QRD7.SimpleG ρ ρ.tst y j)
    (hDd : D ⊆ ρ.dom) (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) :
    GaugeGR (QRRA.routeAC ρ) D Pr :=
  gaugeGR_of_G hDd hPd (QRRA.gaugeG_routeAC ρ hD h0 hloc hS)

/-- **(TC) on `D` from `LocRunHypG` on `D`** (`QRRA.tabCanonG_of_loc`). -/
theorem tc_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (hloc : ∀ x ∈ D, QRD7.LocRunHypG ρ x) :
    ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j :=
  fun x hx _ hj => QRRA.tabCanonG_of_loc ρ hD _ x (hloc x hx) hj

/-- **The slice context on `D` from the zone hypothesis on `ρ.dom`** (`QPS3.ctxG_of_zoneCtx`; `routeAC` and
`routeARTG` have the same frozen births). -/
theorem ctx_of_zone (hDd : D ⊆ ρ.dom) (hz : QPS3.ZoneCtxG ρ) :
    ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b :=
  fun x hx b hb => QPS3.ctxG_of_zoneCtx ρ hz x (hDd hx) b hb

end Fields

/-! ## 5. The Type II instance -/

section TypeII
open QPFRowRad QPGeoFz QPBXTCCertP QPBXTCCert QPT2Cat QUBxRowsDR
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
  (Ld : Ledg)

/-- **The M12 leaf at a record** (FROZEN, not proved): for every admissible plan, row `v` and own-block
witness `o`, the leaf bundle `RowData` at the Type II row of `v`, on `D_c^{gap}`, at the joint pairs of `v`'s
group, with the witness's leading part, the group's pivot coordinates and the plan's kinds. -/
def FrozenDataII (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    Nonempty (RowData (rowII T F γ L e c (c.rows.get v)) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) (P.kind v) C dstar Ld)

variable {T F γ G Λp C dstar Ld}

/-- **`FrozenRowsJD` from the M12 leaf** (gap test at factor 2 on `D_c^{gap}` proved by
`testGap2_domRGap`). -/
theorem frozenRowsJD_of_data (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} (hD : QPGauge.Canon (F.D L)) {e : CD.Key} {n : ℕ}
    {c : T2Class} (h : FrozenDataII T F γ G Λp C dstar Ld L e n c) :
    FrozenRowsJD T F γ G Λp C dstar Ld L e n c := by
  intro P hA v o ho
  obtain ⟨d⟩ := h P hA v o ho
  exact rowBoundD_of_data hD (fun x hx b _ hb => testGap2_domRGap hϑ (c.rows.get v) x hx b hb)
    (fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩) d

/-- `frozenRowsJD_of_data` at every record. -/
theorem allRec_frozenRowsJD_of_data {cut : QPBXTCStop.CutFam F γ} (hϑ : T.ϑ = T.fp.ϑ)
    (hD : ∀ L, QPGauge.Canon (F.D L)) (h : AllRec F γ cut (FrozenDataII T F γ G Λp C dstar Ld)) :
    AllRec F γ cut (FrozenRowsJD T F γ G Λp C dstar Ld) :=
  QRM11.allRec_mono (fun L _ _ _ h' => frozenRowsJD_of_data hϑ (hD L) h') h

end TypeII

/-! ## 6. The `geo` input of the top theorem -/

section Top
open QXFinal3 QPSpine QPBXTCLink QPGeoFz QPBXTCCertP

/-- **`GeoOpenR` at `F3 P qStar`** from M11's `SliceHomR` and M12's `FrozenDataII`, at M11's provider. -/
theorem geoOpenR_of_data (P : DisorderLaw) (G : DRGeoP) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (Ld : Ledg)
    (hS : AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G (QUFin.Cs hγ) 2))
    (hJ : AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (FrozenDataII (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G
        (QRM11.prov (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ) (QUFin.Cs hγ) 2 Ld)) :
    GeoOpenR P G hγ Ld :=
  QRM11.geoOpenR_of P G hγ Ld hS
    (allRec_frozenRowsJD_of_data rfl (fun L => QPDFull.Dfull_canon L) hJ)

/-- **`GeoOpenRg` at `F3g Crec P qStar`** (the `geo` field of `QREBRotC.TopInputsQC`) from M11's `SliceHomR`
and M12's `FrozenDataII`, at M11's provider. -/
theorem geoOpenRg_of_data (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hJ : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (FrozenDataII (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G
        (QRM11.prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) (QUFin.Csg Crec hγ) 2 Ld)) :
    GeoOpenRg Crec P G hγ Ld :=
  QRM11.geoOpenRg_of Crec P G hγ Ld hS
    (allRec_frozenRowsJD_of_data rfl (fun L => QPDFull.Dfull_canon L) hJ)

end Top

end QRM12
