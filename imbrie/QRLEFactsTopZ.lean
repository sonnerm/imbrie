import imbrie.QRLEFactsTop
import imbrie.QRLEFactsZoneAsm
import imbrie.QRLEFactsZoneMetaF3

/-! # QRLEFactsTopZ · ZONE at `F3g` from J5-through-the-pass, and the `BirthLocOwnR` top lemma (log `QR_HLF2_log.md`)

`hlfZone_of` (assembly of the joint induction) with ZONEMETA (`Cw = cellB`, `Dr = 313 a`), ZONEARITH (proved at
`Cw = gk`, transported to `Cw = cellB ≤ gk`), GUARD, GUARDLEFT, GUARDLENALL. Remaining hypotheses of the top lemmas:
`HLFZoneJ5PassStmt` and `HLFGuardAsgStmt` at every record class. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QRLE
open QPBXTCCertP QPT2Cat QPBXTC QPBXTCStop

/-- `ZoneArith` is antitone in the cell width. -/
theorem zoneArith_cw {F : RuleFam} {γ : ℝ} {Da Cw Cw' Dr : ℕ → ℕ} (h : ZoneArith F γ Da Cw Dr)
    (hc : ∀ j, Cw' j ≤ Cw j) : ZoneArith F γ Da Cw' Dr := by
  intro b
  obtain ⟨h1, h2, h3, h4⟩ := h b
  refine ⟨fun j hj => ?_, h2, h3, fun j => (hc j).trans (h4 j)⟩
  have := h1 j hj
  have := hc j
  omega

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **ZONE at every record class of `F3g`**, from J5 through the pass and GUARD's assignment clause. -/
theorem allRec_hlfZone_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hj : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFZoneJ5PassStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFZoneStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  have hz := zoneArith_cw (zoneArith_F3g (Crec := Crec) P q γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le (QXFinal3.F3g Crec P q) k)
  exact hlfZone_of T _ γ G C dstar L _ _ _ _ _ _ hz
    (allRec_hlfZoneMeta_F3g T G C dstar P q cut hL hfp L ω j i t hcap pv τ hτ hne keep)
    (hj L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuard_of_asg T G C dstar cut hL hfp ha L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocOwnR` at every record class of `F3g`** (same hypotheses). -/
theorem allRec_birthLocOwnR_F3g' (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hj : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFZoneJ5PassStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRM11L.BirthLocOwnR T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  allRec_birthLocOwnR_F3g T G C dstar P q cut hL hfp
    (allRec_hlfZone_F3g T G C dstar P q cut hL hfp hj ha) ha

end Top

end QRLE
