import imbrie.QRLEFactsZoneMeta
import imbrie.QPRun
import imbrie.QPBXTCCertP
import imbrie.QPT2CatDef
import imbrie.QPBXTCStopRule
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QRLEFactsZoneMetaF3 · ZONEMETA at every record class of `F3g`

`zm_selD_313` (selected-record diameter `313 a_{t+1}` of the class run) and `allRec_hlfZoneMeta_F3g`
(`Da j = 617 a_{j+1}`, `Cw = cellB`, `Dr j = 313 a_{j+1}`). The twin at `F3` was removed as unused. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QRLE
open QPBXTCCertP QPT2Cat QPBXTCStop

section Sel313
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
  (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **The selected-record diameter `313 a_{t+1}` of the class run** (any family with `C_ph = 8844/51` and
`5 a_{t+2} ≤ 9 a_{t+1}`; QUZi's `recD_loc_F3` on the class run). -/
theorem zm_selD_313 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hcph : 4 / 3 * ((PP.sCells : ℝ) + F.par.G / F.par.qm) = 8844 / 51)
    (h9 : ∀ t, 5 * F.par.a (t + 2) ≤ 9 * F.par.a (t + 1)) (t : ℕ) :
    ∀ i ∈ Weak.sel (wpar T F γ ω').P (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st,
    ∀ y ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.phys
      ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).book,
    ∀ z ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.phys
      ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).book,
      z.val ≤ y.val + 313 * F.par.a (t + 1) := by
  intro i hi a ha b hb
  obtain ⟨hg, hd⟩ := zm_selD (T := T) L ω' μ' Q hL hA t (8844 / 51) hcph.le hi
  have h := hd a ha b hb
  have hg' : ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).grade + 1 ≤
      F.par.a (t + 2) := hg
  have h9R : 5 * (F.par.a (t + 2) : ℝ) ≤ 9 * F.par.a (t + 1) := by exact_mod_cast h9 t
  have hgR : (((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).grade : ℝ) + 1 ≤
      F.par.a (t + 2) := by exact_mod_cast hg'
  have hgr0 : (0 : ℝ) ≤ ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 313 * F.par.a (t + 1) := by nlinarith
  exact_mod_cast hR

end Sel313

section F3g
open QPConstEx QXFinal3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **ZONEMETA at every record class of `F3g`.** -/
theorem allRec_hlfZoneMeta_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (cut : CutFam (F3g Crec P q) γ)
    {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) C' θ0 β' Kc)
    (hfp : T.fp.ϑ = T.ϑ) :
    AllRec (F3g Crec P q) γ cut fun L e n c => HLFZoneMetaStmt T (F3g Crec P q) γ G C dstar L e n c
      (fun j => 617 * aT (j + 1)) (QUZi.cellB (F3g Crec P q)) (fun j => 313 * aT (j + 1)) := by
  refine allRec_hlfZoneMeta_of T G C dstar cut hL hfp (I1HistAdm.ofReg_mono _) _ _ _
    (fun k => le_rfl) ?_ ?_
  · intro L g hard H hA Q ω' μ' k
    have hW := WT_eq_wpar T (F3g Crec P q) γ ω' hfp
    have h := QULt.allDiam_complCg (L := L) (Crec := Crec) P q T.fp hL hA Q ω' μ' k
    show QLPass.AllDiam _ (FC.wRunC T.fp (wpar T (F3g Crec P q) γ ω') _ ω' 0 _ _ _ k).Y
    rw [← hW]
    exact h
  · intro L g hard H hA Q ω' μ' k
    exact zm_selD_313 L ω' μ' Q hL hA (QUZi.cph_F3g (Crec := Crec) P q) (fun t => by
      show 5 * aT (t + 2) ≤ 9 * aT (t + 1)
      rw [aT_succ_succ]; omega) k

end F3g
end QRLE
