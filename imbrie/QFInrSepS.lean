import imbrie.QFInrSepII
import imbrie.QFGeoAggTop
import imbrie.QUO2aRun
import imbrie.QPT2CatCode
import imbrie.QXFinal3
import imbrie.QPBXTCCert
import imbrie.QPRun
import imbrie.QPBXTCCertPL
import imbrie.QPFRowRad

/-! # QFInrSepS · (SEP) against geo's round-3 leaf `RestLeafS` (sum form): the ring-frozen forms

Inert lead (Opus), round 3. New file; nothing existing is edited. Log: `QF_INR_log_r3.md` §2.

Geo's round 3 (decision D-G1, `QF_GEO_log_r3F.md`) replaced its analytic leaf `QRM12N.RestLeaf` (per-birth W7
`WDecayOff`) by `QFGeoAgg.RestLeafS` (W5 `SensOff`, W4 `RelModGC`, W6 `FrozenGR` at a share `β'`, and W7 in sum
form `WSumOff` with room `betaFz − β'`), and `QRM12N.RestRec` by `QFGeoAggTop.RestRecS`. Round 2's ring-frozen
forms (`QFInrSepII.RestLeafRing`, `RestRecRing`) were stated for the old leaf. This file restates them for the new
one; the two row-level equivalences of round 2 (`QFInrSepII.sensOff_iff_ring`, `frozenGR_iff_ring`) apply
unchanged, W4 and the sum form are read verbatim (they do not read `Φ`).

* `RestLeafSRing`: `RestLeafS` with W5, W6 in ring-frozen form (`SensRingOff`, `FrozenRingGR` at the share `β'`);
* `restLeafS_iff_ring`: under `SepRow` at the row, `RestLeafS ↔ RestLeafSRing`;
* `RestRecSRing` (the quantifiers of `RestRecS`), `restRecS_of_ring`, `restRecSRing_of`: under `SepRec`,
  `RestRecS ↔ RestRecSRing` (both directions; nothing is lost).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace QFInrSepS
open ImbrieModel QUO2aRun QPRun

/-! ## 1. One row -/

section Leaf
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QUBxRowsDR

/-- **`QFGeoAgg.RestLeafS` with W5 and W6 in ring-frozen form** (W4 `RelModGC` and the sum form `WSumOff`
verbatim). The ring births are `QFInrSepII.RingQ F γ L e` (birth box not inside `Qu e`). -/
def RestLeafSRing (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
    (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := QRM12N.rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ) (β' : ρ.κ → ℝ),
    QFInrSepII.SensRingOff (QRRA.routeAC ρ) D Pr (QFInrSepII.RingQ F γ L e) Hom J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    QFInrSepII.FrozenRingGR (QRRA.routeAC ρ) Pr (QFInrSepII.RingQ F γ L e)
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) β' ∧
    QFGeoAgg.WSumOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Hom
      (fun k => betaFz C dstar (P.kind v k) - β' k)

/-- **Consumer check at one row**: under (SEP) at the row, geo's `RestLeafS` is `RestLeafSRing`. -/
theorem restLeafS_iff_ring (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts)
    (dstar : ℝ) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (h : QFInrSepII.SepRow (QRRA.routeAC (QRM12N.rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QFInrSepII.RingQ F γ L e)) :
    QFGeoAgg.RestLeafS T F γ Λp C dstar sp P v o ↔ RestLeafSRing T F γ Λp C dstar sp P v o := by
  constructor
  · rintro ⟨Hom, J, θ, β', hs, hr, hf, hw⟩
    exact ⟨Hom, J, θ, β', (QFInrSepII.sensOff_iff_ring h Hom J).1 hs, hr,
      (QFInrSepII.frozenGR_iff_ring h _ _ _).1 hf, hw⟩
  · rintro ⟨Hom, J, θ, β', hs, hr, hf, hw⟩
    exact ⟨Hom, J, θ, β', (QFInrSepII.sensOff_iff_ring h Hom J).2 hs, hr,
      (QFInrSepII.frozenGR_iff_ring h _ _ _).2 hf, hw⟩

end Leaf

/-! ## 2. Every record class -/

section Rec
open QPBXTCCert QPBXTCCertP QXFinal3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QFGeoAggTop.RestRecS` with W5 and W6 in ring-frozen form** (same quantifiers). -/
def RestRecSRing (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c =>
    ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar, AdmP G Pl → ∀ v o, OwnAt G Pl v o →
      RestLeafSRing (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar sp
        Pl v o

/-- **Consumer check at every record class**: (SEP) and the ring-frozen sum-form leaves give geo's `RestRecS`. -/
theorem restRecS_of_ring (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)
    (hS : QFInrSepII.SepRec P q γ cut G C dstar sp) (hR : RestRecSRing P q γ cut G C dstar sp) :
    QFGeoAggTop.RestRecS P q γ cut G C dstar sp := by
  intro L ω j i t hf pv τ hτ hl keep Pl hA v o ho
  exact (restLeafS_iff_ring _ _ _ _ _ _ _ Pl v o (hS L ω j i t hf pv τ hτ hl keep Pl hA v)).2
    (hR L ω j i t hf pv τ hτ hl keep Pl hA v o ho)

/-- **The converse**: under (SEP), `RestRecS` gives the ring-frozen sum-form leaves. -/
theorem restRecSRing_of (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)
    (hS : QFInrSepII.SepRec P q γ cut G C dstar sp) (hR : QFGeoAggTop.RestRecS P q γ cut G C dstar sp) :
    RestRecSRing P q γ cut G C dstar sp := by
  intro L ω j i t hf pv τ hτ hl keep Pl hA v o ho
  exact (restLeafS_iff_ring _ _ _ _ _ _ _ Pl v o (hS L ω j i t hf pv τ hτ hl keep Pl hA v)).1
    (hR L ω j i t hf pv τ hτ hl keep Pl hA v o ho)

end Rec

end QFInrSepS
