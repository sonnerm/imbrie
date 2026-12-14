import imbrie.QFGeoAuditR1
import imbrie.QFT2sKeyC
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTerms
import imbrie.QPGeoFzRows
import imbrie.QPRLT1
import imbrie.QPT1Price
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRM12N
import imbrie.QRM12N2
import imbrie.QXFinal3

/-! # QFT2sKeyCGeo · geo's chain re-proved with the step-form point strip (Part A, second half)

Log: `QF_T2S_KEYC_log.md`. New file; nothing existing is edited.

The only place where geo's chain applies the strip is `QRM12ZL.locRunHypG_locData_F3g` (through `locRunHyp_pt`), at
the class key `key (F3g Crec P q) γ ω L j i` and the point `extB e x`, `x ∈ D_c^{gap}`. There `KeyBdK` is
`QRCSD.KeyB.keyBdK_key` and the point has `PtD` (`QRCSP.ptD_of_dom`). Three restated intermediates and the headline:

1. `locRunHypG_recC_F3gS`   (the former QRCSD.KeyB.locRunHypG_recC_F3gDK, removed as unused and now in the attic, with `CollarStripPtS`)
2. `fields_recC_F3g'S`      (QRGC.fields_recC_F3g'_gc with `CollarStripPtS`)
3. `allRec_frozenDataIIC_F3g_S` (QRGC.allRec_frozenDataIIC_F3g_gc with `CollarStripPtS`)
4. `geoOpenRg_F3g_of_t2s_S` (QFGeoAuditR1.geoOpenRg_F3g_of_t2s with `CollarStripPtS`; the wrappers
   `geoOpenRg_F3g_locQ'`, `_locQ`, `QRGL.geoOpenRg_F3g_gl`, `QRGC.geoOpenRg_F3g_gc` are inlined).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sKeyCGeo

open ImbrieModel PX QPT2Cat QPT2Cover QPBXTCCert QPBXTCCertP QPBXT QXFinal3 QPGeoFz QRM12N QPT1Price QPRLT1
  QPT2Code

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(1) `LocRunHypG` at the record classes, step-form strip.** The former `QRCSD.KeyB.locRunHypG_recC_F3gDK` (removed as unused, now in the attic), the strip
replaced by `CollarStripPtS` (no `CompPrimFlipS` argument). The key is `key F γ ω L j i` (`KeyBdK`:
`QRCSD.KeyB.keyBdK_key`), the point has `PtD` (`QRCSP.ptD_of_dom`). -/
theorem locRunHypG_recC_F3gS (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω)
    {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hxD : x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ))
    (hx : QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRD7.LocRunHypG (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) x := by
  have hcd := QRM12ZL.locData_recC (F3g Crec P q) γ L ω j i pv keep τ
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hk := QRCSD.KeyB.keyBdK_key (F3g Crec P q) γ ω L j i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
  have hm := QRCC0.maskFn_eq_maskL hcd
    (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hy := QRCSP.ptD_of_dom (par' := (T3g Crec P q).fp) hm hxD.1 hx
  have hl := QFT2sKeyC.locRunHyp_ptS P q (T3g Crec P q).fp hγ hs hW hk hy
  refine QRM12ZL.locRunHypG_of_local h hm.symm (fun k hk' => ?_) (by rw [hJ]; exact ht) hl
  have h1 := decH_of_rowWit hW
  rw [hcd.1, h1]
  unfold locHist
  exact (QRM12ZL.birthsAt_restrict_le (QRCC0.key_lo_le i) _ (hk'.trans ht)).symm

/-- **(2) The three `RowData` fields at the record classes, step-form strip, without `ClsTestsIn`**
(`QRGC.fields_recC_F3g'_gc` with `CollarStripPtS`; its proof is that of `QRM12ZC.fields_recC_F3g'`). -/
theorem fields_recC_F3g'S (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω)
    {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) {cut : QPBXTCStop.CutFam (F3g Crec P q) γ}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    {τ : QPBXTC.CLEx L} (hτ : τ ∈ QPBXTCStop.ltYCx (F3g Crec P q) γ cut L ω j i t)
    (h : KRow) (hrow : h ∈ (recC (F3g Crec P q) γ L ω j i pv keep τ).rows) (Tt : QUGCaRoot.Bix → Prop)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y →
      x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) ∧
      y ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ))
    (hz : QRM12Z.ZoneCtxGOn (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ))) :
    QPFRowRad.GaugeGR (QRRA.routeAC (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt))
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)) Pr ∧
    (∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      ∀ b ∈ QPFRow.IxG (QRRA.routeAC (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L
          (key (F3g Crec P q) γ ω L j i) (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt)),
        QPFRowGen.SlicesOnGuardG (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt) x b) ∧
    (∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      ∀ k < (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).clock,
        QRD7.TabCanonG (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt)
          (QUO2aRun.modeOf (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) := by
  have ht : h.t ≤ j := QRM12ZC.row_clock_le hτ pv keep hrow
  have hloc := fun x hxD => locRunHypG_recC_F3gS (x := x) P q hγ hs hu i pv keep τ h ht hxD
    (QRGC.clsTestsIn_recC_F3g P q hγ hu i pv keep τ hxD)
  by_cases h0 : h.t = 0
  · refine ⟨?_, QRM12Z.ctxTc_rowT rfl h Tt hz hloc⟩
    exact QRM12ZC.gaugeGR_clock_zero _ _ h0 (QRM12W0.domRGap_sub_dom h Tt)
      (fun x y hxy => ⟨QRM12W0.domRGap_sub_dom h Tt (hPd x y hxy).1,
        QRM12W0.domRGap_sub_dom h Tt (hPd x y hxy).2⟩)
  · exact ⟨QRM12Z.gaugeGR_rowT rfl rfl h h0 Tt hPd hz hloc, QRM12Z.ctxTc_rowT rfl h Tt hz hloc⟩

/-- **(3) `FrozenDataIIC` at every record class of `F3g`, step-form strip** (`QRGC.allRec_frozenDataIIC_F3g_gc`). -/
theorem allRec_frozenDataIIC_F3g_S (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (T3g Crec P q).fp γ)
    {cut : QPBXTCStop.CutFam (F3g Crec P q) γ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg)
    (sp : ℕ → ℝ) (hz : ZoneRec P q γ cut) (hR : RestRec P q γ cut G C dstar Ld sp) :
    AllRec (F3g Crec P q) γ cut (QRM12.FrozenDataIIC (T3g Crec P q) (F3g Crec P q) γ G
      (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar Ld sp) := by
  intro L ω j i t hcap pv τ hτ hne keep
  refine frozenDataIIC_of_leaves _ _ γ G _ C dstar Ld sp (fun Pl _ v => ?_)
    (hR L ω j i t hcap pv τ hτ hne keep)
  have hrow := List.get_mem (recC (F3g Crec P q) γ L ω j i pv keep τ).rows v
  exact fields_recC_F3g'S P q hγ hs hcap.1 i pv keep hτ _ hrow _
    (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) (hz L ω j i t hcap pv τ hτ keep _ hrow)

/-- **(4) THE `geo` FIELD with the step-form strip.** `QFGeoAuditR1.geoOpenRg_F3g_of_t2s` with
`hs : QRM12ZL.CollarStripPt …` replaced by `hs : QFT2sStepF.CollarStripPtS …` (same `γ`, same `T3g` parameters);
the other hypotheses are unchanged. -/
theorem geoOpenRg_F3g_of_t2s_S (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (QXFinal3.T3g Crec P QUConst.qStar).fp γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ 0 4000)
    (hR : QRM12N.RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRM12.geoOpenRg_of_dataC Crec P G hγ Ld sp
    (QFGeoConsSlice.allRec_sliceHomR_of_runQ
      (QFGeoAuditR1.allRec_birthLocOwnRQ_F3g_of_t2s G (QUFin.Csg Crec hγ) 2 P QUConst.qStar hγ _ hl)
      (QRGLScl.runScl_F3g' P QUConst.qStar γ)
      (QFGeoConsLink.gapQDom_F3g P QUConst.qStar γ) (QFGeoConsLink.gapQScl_F3g P QUConst.qStar γ))
    (allRec_frozenDataIIC_F3g_S P QUConst.qStar hγ hs G _ 2 Ld sp
      (QRGL.zoneRec_F3g P QUConst.qStar hγ _) hR)

end QFT2sKeyCGeo
