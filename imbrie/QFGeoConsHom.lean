import imbrie.QFGeoFrz
import imbrie.QRLEHom
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowII
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QRM12N3
import imbrie.QUO2aRun

/-! # QFGeoConsHom · consumer check: `HomOwnStmt'` from the restricted leaves

Log: `imbrie/QF_GEO_CONS_log.md`. New file; no existing file edited. Imports the lead's frozen `QFGeoFrz`.

* `kbG_dilQ` (A4, (b) restricted): `QRGLHom.kbG_dil` at `x` and `dilB u x` both in `D_c^{gap}`, from
  `QFGeoFrz.BirthLocHomRQ`, `RunScl` and the two `GapQ` links. The two disorders compared are `ofSample (dilB u x)`
  (a domain point) and `smulD (u v) (ofSample x)` (a positive dilation of a domain point).
* `homOwnDilQ_of`: it is exactly `QFGeoFrz.HomOwnDilQ`.
* `homOwnStmt'_of_Q`: `QRLE.HomOwnStmt'` from `HomGaugeStmtQ` (the re-frozen (a)), `BirthLocHomRQ`, `RunScl`, the two
  links, `Canon`, `DScale`, `AdmP` and (TC); the analogue of `QRGLHom.homOwnStmt_of_gauge` / the former `QRLE.homOwnStmt'_of` (removed as unused, now in the attic).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT1Def QUO2aRun

namespace QFGeoConsHom
open QPFRow QPFRowGen SLRows QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QRM11L QRM12N

/-- **Values-locality at the birth gives equality of the birth matrices** (`QRM11L.kbLoc_of_birthLoc` at one pair). -/
theorem kbd_eq_of_birthLoc {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}
    {b : PX.FH.BirthRec} {ω ω' : Disorder}
    (h : QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
      b.C b.B) :
    KBd T F γ L e c b ω = KBd T F γ L e c b ω' := by
  obtain ⟨K, el, hv, hA, hA'⟩ := h
  exact (QPGLoc.birthOp_eq (P := (WT F T.fp γ ω).P) (P' := (WT F T.fp γ ω').P) el hv
    (QPGLoc.b_eq_of rfl el.k_eq) hA hA').symm

section B
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **(b) at joint pairs of `D_c^{gap}`**: `QRGLHom.kbG_dil` with `x` and `dilB u x` in `D_c^{gap}` instead of
`BirthLocHomR` at arbitrary disorders. -/
theorem kbG_dilQ (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v : Fin c.rows.length} {bv : PX.FH.BirthRec}
    (hb : CoreOwnAtP G P v bv) (u : Fin c.rows.length → ℝ) (hu : ∀ w, 0 < u w) (x : crd (QuC e) → ℝ)
    (hx : x ∈ QPGateL.domRGap T F γ L e c)
    (hy : dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c)
    {kb : Bix} (hkb : kb ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))))
    (hH : HomOwn F γ L e (.core bv) (bixRec kb)) :
    KbG (rowC T F γ sp L e c (c.rows.get v)) (dilB (P.d.pivot (P.d.group v)) u x) kb =
      (u v : ℂ) • KbG (rowC T F γ sp L e c (c.rows.get v)) x kb := by
  have hmem := (mem_bixG _).1 (Finset.mem_filter.1 hkb).1
  have hhist : bixRec kb ∈ c.hist := by
    obtain ⟨j, q⟩ := kb
    exact QRGLHom.mem_hist_of_birthsAt hmem.2
  have hagree := QRYShH.agree_dil hb hH.1 hH.2 u x
  have h1 : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x)) :=
    hD L e c _ hy
  have h2 : QFGeoFrz.GapQ T F γ L e c (smulD (u v) (ofSample (QuC e) x)) :=
    hS L e c _ (u v) (hu v) (hD L e c x hx)
  have hloc := hL P hP v bv hb (bixRec kb) hhist hmem.1 hH.1 _ _ h1 h2 hagree
  rw [QRGLHom.kbG_rowC, QRGLHom.kbG_rowC, kbd_eq_of_birthLoc hloc]
  exact kbHomU_of_runScl hR L e c (bixRec kb) _ (u v) (hu v)

/-- `kbG_dilQ` is `QFGeoFrz.HomOwnDilQ`. -/
theorem homOwnDilQ_of (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v : Fin c.rows.length} {bv : PX.FH.BirthRec}
    (hb : CoreOwnAtP G P v bv) : QFGeoFrz.HomOwnDilQ T F γ sp P v bv :=
  fun u hu x hx hy _ hkb hH => kbG_dilQ hL hR hD hS hP hb u hu x hx hy hkb hH

/-- **(A4) `HomOwnStmt'` from the re-frozen (a), the restricted locality and the two links.** -/
theorem homOwnStmt'_of_Q (hA : QFGeoFrz.HomGaugeStmtQ T F γ sp G C dstar L e n c)
    (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    (hCan : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L)) {P : Plan T F γ L e n c C dstar} (hP : AdmP G P)
    {v : Fin c.rows.length}
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j) (bv : PX.FH.BirthRec) :
    QRLE.HomOwnStmt' T F γ sp G P v bv := by
  intro hb
  have hGa : QRGLHom.HomGaugeAt T F γ sp P v bv :=
    hA hCan hDs P hP v bv hb htc (homOwnDilQ_of hL hR hD hS hP hb)
  intro x y hxy kb hkb hH
  obtain ⟨hx, hy, u, hu, hyu⟩ := hxy
  refine ⟨u v, hu v, ?_⟩
  rw [hGa x y ⟨hx, hy, u, hu, hyu⟩ kb hkb hH, hyu]
  refine kbG_dilQ hL hR hD hS hP hb u hu x hx ?_ hkb hH
  rw [← hyu]
  exact hy

end B

end QFGeoConsHom
