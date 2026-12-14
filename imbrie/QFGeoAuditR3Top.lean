import imbrie.QFGeoAuditR3
import imbrie.QFGeoLedP
import imbrie.QFGeoAggTop
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRGeoKP
import imbrie.QRM12N
import imbrie.QRM12N2
import imbrie.QUBxRowsDR
import imbrie.QUO2aRun
import imbrie.QXFinal3

/-! # QFGeoAuditR3Top · geo round 3, lead's audit: the row leaf of record and its consumer check up to the `geo` field

QA workflow, geo, round 3, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r3F.md` part B §B7. New file; no
existing file edited.

The round's pieces are joined here, so that what is left of `geo` is stated once.

* §2 one Type II row. `LedS` (the side conditions of the free ledger, implied by `LedgOK`: `ledS_of_ok`);
  `RowLeafP` (FROZEN, the row leaf of record after round 3): weights `J` with P5 at ALL frozen births, a relative
  modulus `θ`, W6 at a share `β'` with `β' + frameFz ≤ betaFz`, and the product form OFF the clocked group set
  `HomGrpC`. `restLeafS_of_rowLeafP`: with (TC) and `HomAt` at `HomGrpC` it gives `QFGeoAgg.RestLeafS`.
  `tagB_ge_40`: every tag of an `F3g` row is `≥ 40` (the hypothesis `40 ≤ P` of the `up` bookkeeping).
* §3 record classes of `F3g`. `RowRecP`; `restRecS_of_rowRecP`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace QFGeoAuditR3Top

/-! ## 2. One Type II row -/

section Row
open ImbrieModel QUO2aRun QPRun QRM12N
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QUBxRowsDR

/-- **The side conditions of the free ledger of the product form** at run constants `C`, `dstar`: those of
`QFGeoLedP.restLeafS_of_prod`, and `ε^{r·floor} ≤ frameFz` at every kind. -/
structure LedS (Ld : Ledg) (C : I1BRun.Consts) (dstar : ℝ) : Prop where
  eps_pos : 0 < Ld.ε
  eps_lt : Ld.ε < 1
  A_nonneg : 0 ≤ Ld.A
  D_nonneg : 0 ≤ Ld.Dbar
  r_nonneg : 0 ≤ Ld.r
  r_le : Ld.r ≤ Ld.us
  lam_lt : Ld.lam < Ld.us - Ld.r
  const : Ld.Dbar * Ld.A * Ld.ε ^ (Ld.us - Ld.r) ≤ 1 - Ld.ε ^ (Ld.us - Ld.r - Ld.lam)
  fr : ∀ k : PK, Ld.ε ^ (Ld.r * floorK C dstar k) ≤ frameFz C dstar k

/-- The consumer's ledger conditions give them. -/
theorem ledS_of_ok {Ld : Ledg} {C : I1BRun.Consts} (dstar : ℝ) (h : LedgOK Ld C) : LedS Ld C dstar :=
  ⟨h.eps_pos, h.eps_lt, h.A_nonneg, h.D_nonneg, h.r_nonneg, h.r_le, h.lam_lt, h.const,
    frameFz_ge dstar h⟩

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **The analytic leaf of one row after round 3 (FROZEN; the row leaf of record of `geo`)**: at the
cone-demoted row of spread `sp`, on `D_c^{gap}` and the joint pairs of the row's group, there are weights `J` with
P5 at ALL frozen births (W5, `SensGR`), a relative modulus `θ` (W4), a share `β'` with P4 in Φ form (W6) and
`β' + frameFz ≤ betaFz` on the pivot coordinates, and the product form of `J · Mθ` at the ledger `Ld`, OFF the
clocked group set `QFGeoAuditR2.HomGrpC` (W7). -/
def RowLeafP (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ) (β' : ρ.κ → ℝ),
    SensGR (QRRA.routeAC ρ) D Pr J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenGR (QRRA.routeAC ρ) Pr (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      β' ∧
    (∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      β' k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k)) ∧
    QFGeoLedP.WProdOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v)

variable {T F γ Λp C dstar sp}

/-- **Consumer check: the row leaf gives `QFGeoAgg.RestLeafS`**, with (TC) on `D_c^{gap}` and `HomAt` at the
clocked group set (`Hom := HomGrpC`; W5 off `Hom` is `QRM12N.sensOff_of_sensGR`). -/
theorem restLeafS_of_rowLeafP {G : DRGeoP} {Ld : Ledg} {L : ℕ} (hD : QPGauge.Canon (F.D L))
    (hLd : LedS Ld C dstar) {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hH : HomAt (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QFGeoAuditR2.HomGrpC T F γ G P v))
    (h : RowLeafP T F γ Λp C dstar sp G Ld P v o) :
    QFGeoAgg.RestLeafS T F γ Λp C dstar sp P v o := by
  obtain ⟨J, θ, β', hs, hr, hf, hβ, hw⟩ := h
  have hPd : ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      x ∈ QPGateL.domRGap T F γ L e c ∧ y ∈ QPGateL.domRGap T F γ L e c :=
    fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩
  exact QFGeoLedP.restLeafS_of_prod T F γ Λp C dstar sp P v o Ld hLd.eps_pos hLd.eps_lt hLd.A_nonneg
    hLd.D_nonneg hLd.r_nonneg hLd.r_le hLd.lam_lt hLd.const (QFGeoAuditR2.HomGrpC T F γ G P v) J θ β'
    (sensOff_of_sensGR hD hPd htc hH hs) hr hf hw
    (fun k hk => by
      have h1 := hβ k hk
      have h2 := hLd.fr (P.kind v k)
      linarith)

/-- **The same at one class, from the class's `HomAt` statement and the support leaf** (all hypotheses typed at a
generic class, so that the record-level proof only instantiates). -/
theorem restLeafS_of_class {G : DRGeoP} {Ld : Ledg} {L : ℕ} (hD : QPGauge.Canon (F.D L))
    (hDs : QRM11L.DScale (F.D L)) (hLd : LedS Ld C dstar) {e : CD.Key} {n : ℕ} {c : T2Class}
    (hHall : ∀ (_ : QPGauge.Canon (F.D L)) (_ : QRM11L.DScale (F.D L)) (Pl : Plan T F γ L e n c C dstar)
      (_ : AdmP G Pl) (v : Fin c.rows.length)
      (_ : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
          (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j),
      HomAt (rowC T F γ sp L e c (c.rows.get v))
        (JointP (QPGateL.domRGap T F γ L e c) (Pl.d.pivot (Pl.d.group v)))
        (QFGeoAuditR2.HomGrpC T F γ G Pl v))
    (P : Plan T F γ L e n c C dstar) (hP : AdmP G P) (v : Fin c.rows.length) (o : OwnW)
    (hS : SuppLeaf T F γ C dstar sp P v) (h : RowLeafP T F γ Λp C dstar sp G Ld P v o) :
    QFGeoAgg.RestLeafS T F γ Λp C dstar sp P v o := by
  obtain ⟨-, -, t1⟩ := hS
  exact restLeafS_of_rowLeafP hD hLd P v o t1 (hHall hD hDs P hP v t1) h

/-- **Every tag of an `F3g` row is at least `40`** (`aT (n+1) ≥ 40`): the hypothesis `40 ≤ P` of
`QFGeoExp.up_exp` / `QFGeoExpMax.up_exp_max` holds at every birth. -/
theorem tagB_ge_40 {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ)
    (e : CD.Key) (c : T2Class) (h : KRow) (b : Bix) :
    40 ≤ tagB (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c h) b := by
  show 40 ≤ QPConstEx.aT (b.1 + 1)
  exact QPConstEx.aT_ge b.1

end Row

/-! ## 3. The record classes of `F3g`, and the `geo` field -/

section Rec
open ImbrieModel
open QPGeoFz QPBXTCCertP QXFinal3
open QPBXTCCert
open QRGeoKP

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **OPEN (the analytic leaf of record of `geo` after round 3)**: `RowLeafP` at every record class, admissible
plan, row and own witness, at the cone spread `sp` and the ledger `Ld`. -/
def RowRecP (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c => ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar,
    AdmP G Pl → ∀ v o, OwnAt G Pl v o →
      RowLeafP (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar sp G Ld
        Pl v o

/-- **`RestRecS` from the row leaves and the clocked gauge-side facts** ((TC) from the step-form strip; `HomAt` at
`HomGrpC` from `QFGeoAuditR3.allRec_homAt_grpC_F3g`; `Canon`, `DScale` of the rule `Dfull`). -/
theorem restRecS_of_rowRecP (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (T3g Crec P q).fp γ)
    (hl : QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    {cut : QPBXTCStop.CutFam (F3g Crec P q) γ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)
    (Ld : Ledg) (hLd : LedS Ld C dstar) (hz : QRM12N.ZoneRec P q γ cut)
    (hG : AllRec (F3g Crec P q) γ cut
      fun L e n c => QFGeoAuditR3.GaugeFactsC (T3g Crec P q) (F3g Crec P q) γ sp G C dstar L e n c)
    (hR : RowRecP P q γ cut G C dstar Ld sp) :
    QFGeoAggTop.RestRecS P q γ cut G C dstar sp := by
  intro L ω j i t hcap pv τ hτ hne keep Pl hP v o ho
  have hrow := List.get_mem (recC (F3g Crec P q) γ L ω j i pv keep τ).rows v
  have hzr := hz L ω j i t hcap pv τ hτ keep _ hrow
  have hS : QRM12N.SuppLeaf (T3g Crec P q) (F3g Crec P q) γ C dstar sp Pl v :=
    QFT2sKeyCGeo.fields_recC_F3g'S P q hγ hs hcap.1 i pv keep hτ _ hrow _
      (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) hzr
  have hRl : RowLeafP (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar
      sp G Ld Pl v o := hR L ω j i t hcap pv τ hτ hne keep Pl hP v o ho
  refine restLeafS_of_class (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ)
    (Λp := QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) (C := C) (dstar := dstar) (sp := sp) (G := G)
    (QPDFull.Dfull_canon L) (QRM11L.dScale_FX _ _ L) hLd ?_ Pl hP v o hS hRl
  exact QFGeoAuditR3.allRec_homAt_grpC_F3g G C dstar P q sp hγ cut hl hG L ω j i t hcap pv τ hτ hne keep

end Rec

end QFGeoAuditR3Top
