import imbrie.QFGeoAuditR2
import imbrie.QFGeoHA
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowII
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.QRM12N3
import imbrie.QUO2aRun

/-! # QFGeoDX · geo, round 3: the dilation half of the cross case, `HomOwnDilX` at `w ≠ v`

Log: `imbrie/QF_GEO_geo-r3-dx.md`. New file; no existing file edited.

* `HomOwnDilXC`: `QFGeoHA.HomOwnDilX` with the extra premise `kb.1 < (c.rows.get w).t`.
* `kbG_dilXC`, `homOwnDilXC_of`: for `w` in the group of `v` with own core `bw` (`CoreOwnAtP G P w bw`), the
  statement, from the round-1 inputs of `QFGeoConsHom.kbG_dilQ` (`BirthLocHomRQ`, `RunScl`, the two `GapQ` links,
  `AdmP`). The proof is round 1's with `v := w` (the birth matrix at the row of `v` is the class's, `kbG_rowC`),
  the group equation `P.d.group w = P.d.group v` moving the pivot, and the clock clause supplying `b.k < t_w`.
  Membership of `kb` in the cone of `w` is not read: `kb ∈ IxG ρ_v` is used only for `kb ∈ c.hist`.
* `homCrossC_of_halvesC`: the consumer check. The former `QFGeoAuditR2.homCrossC_of_halves` (unused, now in
  `imbrie_attic/_removed_decls/QFGeoAuditR2.lean`) took its halves unconditionally in `(group, core)`, which is
  false for arbitrary `(w, bw)`; this lemma takes both halves under those two premises.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QUO2aRun

namespace QFGeoDX
open QPFRow QPFRowGen SLRows QPBXTCCertP QPBXTCCert QPT2Cat QPBXTC QRM11L QRM12N QFGeoHA

section Stmt
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- `QFGeoHA.HomOwnDilX` for the births born before the clock of `w`. -/
def HomOwnDilXC {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) (v w : Fin c.rows.length)
    (bw : PX.FH.BirthRec) : Prop :=
  ∀ u : Fin c.rows.length → ℝ, (∀ w', 0 < u w') → ∀ x : crd (QuC e) → ℝ,
    x ∈ QPGateL.domRGap T F γ L e c → dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c →
    ∀ kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)), HomOwn F γ L e (.core bw) (bixRec kb) →
      kb.1 < (c.rows.get w).t →
      KbG (rowv T F γ sp L e c v) (dilB (P.d.pivot (P.d.group v)) u x) kb =
        (u w : ℂ) • KbG (rowv T F γ sp L e c v) x kb

end Stmt

section B
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **The dilation half at `w ≠ v`**: round 1's `kbG_dilQ` at the row of `w`, read at the row of `v`. -/
theorem kbG_dilXC (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v w : Fin c.rows.length} {bw : PX.FH.BirthRec}
    (hg : P.d.group w = P.d.group v) (hb : CoreOwnAtP G P w bw)
    (u : Fin c.rows.length → ℝ) (hu : ∀ w', 0 < u w') (x : crd (QuC e) → ℝ)
    (hx : x ∈ QPGateL.domRGap T F γ L e c)
    (hy : dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c)
    {kb : Bix} (hkb : kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)))
    (hH : HomOwn F γ L e (.core bw) (bixRec kb)) (hclk : kb.1 < (c.rows.get w).t) :
    KbG (rowv T F γ sp L e c v) (dilB (P.d.pivot (P.d.group v)) u x) kb =
      (u w : ℂ) • KbG (rowv T F γ sp L e c v) x kb := by
  have hmem := (mem_bixG _).1 (Finset.mem_filter.1 hkb).1
  have hhist : bixRec kb ∈ c.hist := by
    obtain ⟨j, q⟩ := kb
    exact QRGLHom.mem_hist_of_birthsAt hmem.2
  have hagree := QRYShH.agree_dil hb hH.1 hH.2 u x
  rw [hg] at hagree
  have h1 : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x)) :=
    hD L e c _ hy
  have h2 : QFGeoFrz.GapQ T F γ L e c (smulD (u w) (ofSample (QuC e) x)) :=
    hS L e c _ (u w) (hu w) (hD L e c x hx)
  have hloc := hL P hP w bw hb (bixRec kb) hhist hclk hH.1 _ _ h1 h2 hagree
  unfold rowv
  rw [QRGLHom.kbG_rowC, QRGLHom.kbG_rowC, QFGeoConsHom.kbd_eq_of_birthLoc hloc]
  exact kbHomU_of_runScl hR L e c (bixRec kb) _ (u w) (hu w)

/-- The statement `HomOwnDilXC` at `w` in the group of `v` with own core `bw`. -/
theorem homOwnDilXC_of (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v w : Fin c.rows.length} {bw : PX.FH.BirthRec}
    (hg : P.d.group w = P.d.group v) (hb : CoreOwnAtP G P w bw) :
    HomOwnDilXC T F γ sp P v w bw :=
  fun u hu x hx hy _ hkb hH hclk => kbG_dilXC hL hR hD hS hP hg hb u hu x hx hy hkb hH hclk

/-- **Consumer check**: `HomCrossStmtC` from the two halves, each asked under `(group w = group v, CoreOwnAtP w bw)`
and the dilation half in the clocked form `HomOwnDilXC`. -/
theorem homCrossC_of_halvesC {P : Plan T F γ L e n c C dstar} (v w : Fin c.rows.length) (bw : PX.FH.BirthRec)
    (hA : P.d.group w = P.d.group v → CoreOwnAtP G P w bw → HomGaugeCrossAt T F γ sp P v w bw)
    (hB : P.d.group w = P.d.group v → CoreOwnAtP G P w bw → HomOwnDilXC T F γ sp P v w bw) :
    QFGeoAuditR2.HomCrossStmtC T F γ sp G P v w bw := by
  intro hg hc x y hxy kb hkb hH
  obtain ⟨hx, hy, u, hu, hyu⟩ := hxy
  refine ⟨u w, hu w, ?_⟩
  rw [hA hg hc x y ⟨hx, hy, u, hu, hyu⟩ kb hkb hH.1 hH.2, hyu]
  exact hB hg hc u hu x hx (by rw [← hyu]; exact hy) kb hkb hH.1 hH.2

end B

end QFGeoDX
