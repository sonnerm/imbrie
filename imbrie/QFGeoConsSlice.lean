import imbrie.QFGeoFrz
import imbrie.QRYShH
import imbrie.QRGLSclAll
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L

/-! # QFGeoConsSlice · consumer check: `SliceHomR` and the `geo` field from the restricted locality leaf

Log: `imbrie/QF_GEO_CONS_log.md`. New file; no existing file edited. Imports the lead's frozen `QFGeoFrz`.

`QRM11L.sliceHomR_of_L` goes through `SliceLocOwnR` (all samples) and `SliceGlobR`; the restricted leaf
`QFGeoFrz.BirthLocOwnRQ` (locality only between `GapQ` disorders) cannot feed that route. Here `SliceHomR` is
assembled directly: at a joint pair `x`, `y = dilB u x` of `D_c^{gap}` the two disorders compared are
`ω₁ = ofSample y` (a domain point) and `ω₂ = smulD (u v) (ofSample x)` (a positive dilation of a domain point);
`GapQ ω₁` is link 1, `GapQ ω₂` is link 2 after link 1 (`u v > 0`). Then `QRYShH.agree_dil` (read set),
`BirthLocOwnRQ` (locality), `kbHomU_of_runScl` (homogeneity), `QRM11W.sgap_of_smul`.

* `sliceHomR_of_LQ` (A1): `QRM11.SliceHomR` from `BirthLocOwnRQ`, `RunScl`, `PivInQuC`, `ActInLam`, links 1 and 2.
* `allRec_sliceHomR_of_runQ` (A2): the `AllRec` form.
* `geoOpenRg_F3g_locQ` (A3): the top's `geo` field from `CollarStripPt`, `AllRec BirthLocOwnRQ`, links 1 and 2,
  `RestRec` (`RunScl` discharged by `QRGLScl.runScl_F3g'`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT1Def

namespace QFGeoConsSlice
open SLRows QPBXTCCertP QPT2Cat QPBXTC QPBXTCStop QRM11L

/-- **Values-locality at the birth gives equality of the birth matrices** (`QRM11L.kbLoc_of_birthLoc` at one pair). -/
theorem kbd_eq_of_birthLoc {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}
    {b : PX.FH.BirthRec} {ω ω' : Disorder}
    (h : QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
      b.C b.B) :
    KBd T F γ L e c b ω = KBd T F γ L e c b ω' := by
  obtain ⟨K, el, hv, hA, hA'⟩ := h
  exact (QPGLoc.birthOp_eq (P := (WT F T.fp γ ω).P) (P' := (WT F T.fp γ ω').P) el hv
    (QPGLoc.b_eq_of rfl el.k_eq) hA hA').symm

/-- **(A1) `SliceHomR` from the restricted locality leaf.** -/
theorem sliceHomR_of_LQ {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hL : QFGeoFrz.BirthLocOwnRQ T F γ G C dstar L e n c) (hR : ∀ L e c, QRM11L.RunScl T F γ L e c)
    (hB : QRM11L.PivInQuC F γ L e c) (hA : QRM11N.ActInLam L c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ) :
    QRM11.SliceHomR T F γ G C dstar L e n c := by
  intro P hP v b hb
  refine ⟨QRM11N.n1_nonempty hA P hP v b hb, fun x hx u hu hy y a a' => ?_⟩
  refine QRM11W.sgap_of_smul T F γ e c (c.rows.get v) b x _ (hu v) ?_ y a a'
  rw [birthOp_row_eq, birthOp_row_eq]
  have hag := QRYShH.agree_dil hb (subset_rfl : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L b.k b.S)
    (hB b hb.1) u x
  have h1 : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x)) :=
    hD L e c _ hy
  have h2 : QFGeoFrz.GapQ T F γ L e c (smulD (u v) (ofSample (QuC e) x)) :=
    hS L e c _ (u v) (hu v) (hD L e c x hx)
  have hloc := hL P hP v b hb _ _ h1 h2 hag
  rw [kbd_eq_of_birthLoc hloc]
  exact kbHomU_of_runScl hR L e c b _ (u v) (hu v)

/-- **(A2) `AllRec SliceHomR` from `AllRec BirthLocOwnRQ`**, `RunScl` and the two links. -/
theorem allRec_sliceHomR_of_runQ {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts}
    {dstar : ℝ} {cut : CutFam F γ}
    (hL : AllRec F γ cut (QFGeoFrz.BirthLocOwnRQ T F γ G C dstar))
    (hR : ∀ L e c, QRM11L.RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ) :
    AllRec F γ cut (QRM11.SliceHomR T F γ G C dstar) :=
  fun L ω j i t hf pv τ hτ hl keep =>
    sliceHomR_of_LQ (hL L ω j i t hf pv τ hτ hl keep) hR
      (QRM11P.pq_allRec_pivInQuC F γ cut L ω j i t hf pv τ hτ hl keep)
      (QRM11A.allRec_actInLam F γ cut L ω j i t hf pv τ hτ hl keep) hD hS

section Geo
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(A3) The top's `geo` field** from `CollarStripPt`, `AllRec BirthLocOwnRQ`, the two `GapQ` links and
`RestRec` (`RunScl` discharged: `QRGLScl.runScl_F3g'`). -/
theorem geoOpenRg_F3g_locQ (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) (Ld : QPGeoFz.Ledg) (sp : ℕ → ℝ)
    (hs : QRM12ZL.CollarStripPt Crec P QUConst.qStar (QXFinal3.T3g Crec P QUConst.qStar).fp γ)
    (hL : AllRec (QXFinal3.F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3))
      (QFGeoFrz.BirthLocOwnRQ (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ G
        (QUFin.Csg Crec hγ) 2))
    (hD : QFGeoFrz.GapQDomStmt (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ)
    (hS : QFGeoFrz.GapQSclStmt (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ)
    (hR : QRM12N.RestRec P QUConst.qStar γ (QPBXTCLink.cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) G
      (QUFin.Csg Crec hγ) 2 Ld sp) :
    QPSpine.GeoOpenRg Crec P G hγ Ld :=
  QRGL.geoOpenRg_F3g_gl P G hγ Ld sp hs
    (allRec_sliceHomR_of_runQ hL (QRGLScl.runScl_F3g' P QUConst.qStar γ) hD hS) hR

end Geo

end QFGeoConsSlice
