import imbrie.QRM12N
import imbrie.QRM12ZC
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTerms
import imbrie.QXFinal3
import imbrie.QPGeoFzRows
import imbrie.QPFRowII

/-! # QRM12N2 · M12 W8 at `F3g`: `AllRec FrozenDataIIC` and the `geo` input from named leaves

Log: `QR_M12N_log.md`. New file; no existing file edited.

`allRec_frozenDataIIC_F3g`: at `F3g Crec P q`, at every record class (every pivot rule `pv`, every `keep`,
every term `τ ∈ ltYCx`), `FrozenDataIIC` holds, from
* the support leaves through `QRM12ZC.fields_recC_F3g'` (W2/W3): `CompPrimFlipS`, `CollarStripPt`, the zone
  context on `D_c^{gap}` (`ZoneRec`, OPEN: Sonnet on `ZoneCtxGOn`) and `ClsTestsIn` on `D_c^{gap}` (`ClsRec`, OPEN:
  Z5, closed by the `GapClause` re-freeze (a));
* the reduced analytic leaves `QRM12N.RestLeaf` (W4–W7) at every admissible plan, row and own witness
  (`RestRec`, OPEN);
* W1 is closed (`Lam := lead`).
`geoOpenRg_F3g`: the `geo` field of the top from M11's `SliceHomR` and the same leaves.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12N
open MBL ImbrieModel PX QPT2Cat QPT2Cover QPBXTCCert QPBXTCCertP QPBXT QXFinal3 QPGeoFz QPFRow

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **OPEN (W3, `ZoneCtxGOn`)**: the zone context of every kept row of every record class, on `D_c^{gap}`. -/
def ZoneRec (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), CapFail (F3g Crec P q) γ L ω j i t →
    ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ QPBXTCStop.ltYCx (F3g Crec P q) γ cut L ω j i t,
    ∀ keep : SInfo L → Bool, ∀ h ∈ (recC (F3g Crec P q) γ L ω j i pv keep τ).rows,
      QRM12Z.ZoneCtxGOn (rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
        (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ))

/-- **OPEN (Z5, `ClsTestsIn`)** on `D_c^{gap}` at every record class. -/
def ClsRec (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), CapFail (F3g Crec P q) γ L ω j i t →
    ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ QPBXTCStop.ltYCx (F3g Crec P q) γ cut L ω j i t,
    ∀ keep : SInfo L → Bool,
    ∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x

/-- **OPEN (W4–W7)**: the reduced analytic leaves at every record class, admissible plan, row, own witness. -/
def RestRec (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c => ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar,
    AdmP G Pl → ∀ v o, OwnAt G Pl v o →
      RestLeaf (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar Ld sp Pl v o

/-- **W8 at `F3g`**: `FrozenDataIIC` at every record, from the open leaves. -/
theorem allRec_frozenDataIIC_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hP : QRCLP.CompPrimFlipS) (hs : QRM12ZL.CollarStripPt Crec P q (T3g Crec P q).fp γ)
    {cut : QPBXTCStop.CutFam (F3g Crec P q) γ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg)
    (sp : ℕ → ℝ) (hz : ZoneRec P q γ cut) (hx : ClsRec P q γ cut) (hR : RestRec P q γ cut G C dstar Ld sp) :
    AllRec (F3g Crec P q) γ cut (QRM12.FrozenDataIIC (T3g Crec P q) (F3g Crec P q) γ G
      (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar Ld sp) := by
  intro L ω j i t hcap pv τ hτ hne keep
  refine frozenDataIIC_of_leaves _ _ γ G _ C dstar Ld sp (fun Pl _ v => ?_)
    (hR L ω j i t hcap pv τ hτ hne keep)
  have hrow := List.get_mem (recC (F3g Crec P q) γ L ω j i pv keep τ).rows v
  exact QRM12ZC.fields_recC_F3g' P q hγ hP hs hcap.1 i pv keep hτ _ hrow _
    (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) (hz L ω j i t hcap pv τ hτ keep _ hrow)
    (hx L ω j i t hcap pv τ hτ keep)

/-- **The `geo` input of the top** (`GeoOpenRg` at `F3g Crec P qStar`) from M11's `SliceHomR` and the open M12
leaves (zone context, `ClsTestsIn`, the reduced analytic leaves). -/
theorem geoOpenRg_F3g (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hP : QRCLP.CompPrimFlipS) (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (T3g Crec P QUConst.qStar).fp γ)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hz : ZoneRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hx : ClsRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hR : RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRM12.geoOpenRg_of_dataC Crec P G hγ Ld sp hS
    (allRec_frozenDataIIC_F3g P QUConst.qStar hγ hP hs G _ 2 Ld sp hz hx hR)

end QRM12N
