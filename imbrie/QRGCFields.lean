import imbrie.QRGCBridge
import imbrie.QRM12ZZ
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTerms
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRM12ZL
import imbrie.QXFinal3
import imbrie.QRM12N2

/-! # QRGCFields · the M12 field theorems without `ClsTestsIn` / `ClsRec` (`QR_GAPC_log.md`)

`QRGCBridge.clsTestsIn_of_domRGap` discharges `ClsTestsIn` on `D_c^{gap}` from the re-frozen `GapClause`. Here:
`clsTestsIn_recC_F3g` (at the record classes of `F3g`), the restatements of `QRM12ZZ.fields_recC_F3g''`,
`QRM12ZC.fields_recC_F3g'` and `QRM12N.allRec_frozenDataIIC_F3g`, `geoOpenRg_F3g`
without the `ClsTestsIn` / `ClsRec` hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRGC

open ImbrieModel PX QPT2Cat QPT2Cover QPBXTCCert QPBXTCCertP QPBXT QRM12ZL QXFinal3 QPFRowRad QPGeoFz QPFRow QRM12N

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ClsTestsIn` on `D_c^{gap}` at every record class of `F3g`** (needs `UnitBox ω` for the canonical row
witness, `QPD4.rowWit_canon`). -/
theorem clsTestsIn_recC_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hxD : x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)) :
    ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x := by
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  exact clsTestsIn_of_domRGap rfl hQ (locData_recC (F3g Crec P q) γ L ω j i pv keep τ)
    (QPRLT1.decH_of_rowWit hW) hxD

/-- `QRM12ZZ.fields_recC_F3g''` without `ClsTestsIn`. -/
theorem fields_recC_F3g_gc (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : QRM12ZL.CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} (hL0 : 0 < L) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) (h0 : h.t ≠ 0) (Tt : QUGCaRoot.Bix → Prop)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y →
      x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) ∧
      y ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ)) :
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
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) :=
  QRM12ZZ.fields_recC_F3g'' P q hγ hP hs hL0 hu i pv keep τ h ht h0 Tt hPd
    (fun _ hx => clsTestsIn_recC_F3g P q hγ hu i pv keep τ hx)

/-- `QRM12ZC.fields_recC_F3g'` without `ClsTestsIn`. -/
theorem fields_recC_F3g'_gc (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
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
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) :=
  QRM12ZC.fields_recC_F3g' P q hγ hP hs hu i pv keep hτ h hrow Tt hPd hz
    (fun _ hx => clsTestsIn_recC_F3g P q hγ hu i pv keep _ hx)

/-- `QRM12N.allRec_frozenDataIIC_F3g` without `ClsRec`. -/
theorem allRec_frozenDataIIC_F3g_gc (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hP : QRCLP.CompPrimFlipS) (hs : QRM12ZL.CollarStripPt Crec P q (T3g Crec P q).fp γ)
    {cut : QPBXTCStop.CutFam (F3g Crec P q) γ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg)
    (sp : ℕ → ℝ) (hz : ZoneRec P q γ cut) (hR : RestRec P q γ cut G C dstar Ld sp) :
    AllRec (F3g Crec P q) γ cut (QRM12.FrozenDataIIC (T3g Crec P q) (F3g Crec P q) γ G
      (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar Ld sp) := by
  intro L ω j i t hcap pv τ hτ hne keep
  refine frozenDataIIC_of_leaves _ _ γ G _ C dstar Ld sp (fun Pl _ v => ?_)
    (hR L ω j i t hcap pv τ hτ hne keep)
  have hrow := List.get_mem (recC (F3g Crec P q) γ L ω j i pv keep τ).rows v
  exact fields_recC_F3g'_gc P q hγ hP hs hcap.1 i pv keep hτ _ hrow _
    (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) (hz L ω j i t hcap pv τ hτ keep _ hrow)

/-- `QRM12N.geoOpenRg_F3g` without `ClsRec`. -/
theorem geoOpenRg_F3g_gc (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hP : QRCLP.CompPrimFlipS) (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hz : ZoneRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hR : RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRM12.geoOpenRg_of_dataC Crec P G hγ Ld sp hS
    (allRec_frozenDataIIC_F3g_gc P QUConst.qStar hγ hP hs G _ 2 Ld sp hz hR)

end QRGC
