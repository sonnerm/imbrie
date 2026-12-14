import imbrie.QRM12I
import imbrie.QUO2aRun
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QUBxRowsDR
import imbrie.QRM12
import imbrie.QXFinal3

/-! # QRM12W0 · M12 W0: instance plumbing at `F3g`

Facts about the current target row `withTst (rowII T F γ L e c (c.rows.get v)) (inCone sp (c.rows.get v))`
at `T3g Crec P qStar`, `F3g Crec P qStar`, on `QPGateL.domRGap`. Log: `QR_M12W0_log.md`.
New file; no existing file edited.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QRM12W0
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUO2aRun QPFRow QPFRowGen
  QPRun QPT2Cat QPBXTCCertP QPBXTCCert QPFRowRad QPGeoFz QUBxRowsDR
  QRM12 QXFinal3

/-- The current target row at `F3g`. -/
abbrev rowW0 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) (sp : ℕ → ℝ) : FormalRow :=
  withTst (rowII (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c h) (inCone sp h)

/-! ## 1. The rule -/

/-- `ρ.F.D ρ.L = Dfull ρ.L` at the un-demoted row. -/
theorem rowII_D (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) :
    (rowII (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c h).F.D
      (rowII (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c h).L = QPDFull.Dfull L :=
  QUP3.F3_Dg P QUConst.qStar L

/-- `ρ.F.D ρ.L = Dfull ρ.L` at the cone-demoted row. -/
theorem rowW0_D (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) (sp : ℕ → ℝ) :
    (rowW0 Crec P γ L e c h sp).F.D (rowW0 Crec P γ L e c h sp).L = QPDFull.Dfull L :=
  QUP3.F3_Dg P QUConst.qStar L

/-- `QPGauge.Canon` of the rule, at the cone-demoted row. -/
theorem rowW0_canon (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) (sp : ℕ → ℝ) :
    QPGauge.Canon ((rowW0 Crec P γ L e c h sp).F.D (rowW0 Crec P γ L e c h sp).L) := by
  rw [rowW0_D]; exact QPDFull.Dfull_canon L

/-- `ϑ = fp.ϑ` at `T3g` (input of `frozenRowsJD_of_dataC`). -/
theorem t3g_theta (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    (T3g Crec P QUConst.qStar).ϑ = (T3g Crec P QUConst.qStar).fp.ϑ := rfl

/-! ## 2. The clock -/

theorem rowW0_clock (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) (h : KRow) (sp : ℕ → ℝ) : (rowW0 Crec P γ L e c h sp).clock = h.t := rfl

/-- **A core own block forces `h.t ≠ 0`** (`b.k < h.t`). -/
theorem clock_ne_zero_of_core {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {b : PX.FH.BirthRec} (hb : CoreOwnAtP G P v b) :
    (c.rows.get v).t ≠ 0 := by
  have := hb.2.1
  omega

/-- **At clock `0` the own block is free** (so only free-site rows can have `h.t = 0`; nothing in
`Plan`, `AdmP`, `OwnAt` excludes it for them). -/
theorem own_free_of_clock_zero {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {o : OwnW} (ho : OwnAt G P v o) (h0 : (c.rows.get v).t = 0) :
    ∃ s, o = .free s := by
  cases o with
  | free s => exact ⟨s, rfl⟩
  | core b => exact absurd h0 (clock_ne_zero_of_core ho)

/-- **Fallback at `h.t = 0`**: `RowBoundD` of the un-demoted row from the plain joint pair bound
(`QPGeoFzRows.rowBoundD_of_pair`), on `D_c^{gap}`. -/
theorem rowBoundD_clock0 {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}
    {h : KRow} {Pr : (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → Prop}
    {lead : (crd (QuC e) → ℝ) → ℝ} {S : Finset (crd (QuC e))} {kind : crd (QuC e) → PK}
    {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg} (hDb : 0 ≤ Ld.Dbar)
    (hPd : ∀ x y, Pr x y → x ∈ (rowII T F γ L e c h).dom ∧ y ∈ (rowII T F γ L e c h).dom)
    (hpair : ∀ x y, Pr x y → |(val (rowII T F γ L e c h) y - lead y) - (val (rowII T F γ L e c h) x - lead x)| ≤
      QPDRA2.rho S (fun k => QPGeoFz.betaFz C dstar (kind k)) x y) :
    QPGeoFz.RowBoundD (rowII T F γ L e c h) (QPGateL.domRGap T F γ L e c) Pr lead S kind C dstar Ld :=
  QPGeoFz.rowBoundD_of_pair hDb (QPGateL.domRGap_sub T F γ L e c) hPd hpair

/-! ## 3. Domain facts -/

section Dom
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- `D ⊆ ρ.dom` at any `withTst` of `rowII`. -/
theorem domRGap_sub_dom (h : KRow) (Tt : Bix → Prop) :
    QPGateL.domRGap T F γ L e c ⊆ (withTst (rowII T F γ L e c h) Tt).dom :=
  QPGateL.domRGap_sub T F γ L e c

/-- Joint pairs on `D_c^{gap}` lie in `ρ.dom`. -/
theorem jointP_dom_row {ι : Type*} (h : KRow) (Tt : Bix → Prop) {b : crd (QuC e) → Option ι}
    {x y : crd (QuC e) → ℝ}
    (hxy : JointP (QPGateL.domRGap T F γ L e c) b x y) :
    x ∈ (withTst (rowII T F γ L e c h) Tt).dom ∧ y ∈ (withTst (rowII T F γ L e c h) Tt).dom :=
  jointP_dom (QPGateL.domRGap_sub T F γ L e c) hxy

end Dom

/-! ## 4. The witness: `gaugeGR_of_loc`, `tc_of_loc`, `ctx_of_zone` at the target row -/

section Witness
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}
  (h : KRow) (sp : ℕ → ℝ)

/-- **The gauge field at the target row**, from `LocRunHypG`, (S) on `ρ.dom` and `h.t ≠ 0`, on
`D_c^{gap}` and its joint pairs (any pair set `Pr` inside `D_c^{gap}`, e.g. `JointP`). -/
theorem gaugeGR_target (h0 : h.t ≠ 0)
    (hloc : ∀ y ∈ (rowW0 Crec P γ L e c h sp).dom, QRD7.LocRunHypG (rowW0 Crec P γ L e c h sp) y)
    (hS : ∀ y ∈ (rowW0 Crec P γ L e c h sp).dom, ∀ j < h.t,
      QRD7.SimpleG (rowW0 Crec P γ L e c h sp) (rowW0 Crec P γ L e c h sp).tst y j)
    {Pr : (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → Prop}
    (hPr : ∀ x y, Pr x y → x ∈ QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c ∧
      y ∈ QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c) :
    GaugeGR (QRRA.routeAC (rowW0 Crec P γ L e c h sp))
      (QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c) Pr :=
  gaugeGR_of_loc (rowW0_D Crec P γ L e c h sp) h0 hloc hS
    (domRGap_sub_dom h _) (fun x y hxy => ⟨QPGateL.domRGap_sub _ _ _ _ _ _ (hPr x y hxy).1,
      QPGateL.domRGap_sub _ _ _ _ _ _ (hPr x y hxy).2⟩)

/-- **The gauge field at the target row for a core own block** (`h.t ≠ 0` from `CoreOwnAtP`) at the joint
pairs of the plan's group. -/
theorem gaugeGR_target_core {n : ℕ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {Pl : Plan (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e n c C dstar}
    {v : Fin c.rows.length} {b : PX.FH.BirthRec} (hb : CoreOwnAtP G Pl v b)
    (hloc : ∀ y ∈ (rowW0 Crec P γ L e c (c.rows.get v) sp).dom,
      QRD7.LocRunHypG (rowW0 Crec P γ L e c (c.rows.get v) sp) y)
    (hS : ∀ y ∈ (rowW0 Crec P γ L e c (c.rows.get v) sp).dom, ∀ j < (c.rows.get v).t,
      QRD7.SimpleG (rowW0 Crec P γ L e c (c.rows.get v) sp) (rowW0 Crec P γ L e c (c.rows.get v) sp).tst y j) :
    GaugeGR (QRRA.routeAC (rowW0 Crec P γ L e c (c.rows.get v) sp))
      (QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c)
      (JointP (QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c)
        (Pl.d.pivot (Pl.d.group v))) :=
  gaugeGR_target Crec P _ sp (clock_ne_zero_of_core hb) hloc hS fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩

/-- **(TC) at the target row** from `LocRunHypG` on `D_c^{gap}`. -/
theorem tc_target
    (hloc : ∀ x ∈ QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c,
      QRD7.LocRunHypG (rowW0 Crec P γ L e c h sp) x) :
    ∀ x ∈ QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c,
      ∀ j < (rowW0 Crec P γ L e c h sp).clock,
        QRD7.TabCanonG (rowW0 Crec P γ L e c h sp) (modeOf (rowW0 Crec P γ L e c h sp).tst) x j :=
  tc_of_loc (rowW0_D Crec P γ L e c h sp) hloc

/-- **The slice context at the target row** from `ZoneCtxG` (W3). -/
theorem ctx_target (hz : QPS3.ZoneCtxG (rowW0 Crec P γ L e c h sp)) :
    ∀ x ∈ QPGateL.domRGap (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ L e c,
      ∀ b ∈ IxG (QRRA.routeAC (rowW0 Crec P γ L e c h sp)),
        SlicesOnGuardG (rowW0 Crec P γ L e c h sp) x b :=
  ctx_of_zone (domRGap_sub_dom h _) hz

end Witness

end QRM12W0
