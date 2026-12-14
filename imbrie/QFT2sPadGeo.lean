import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFT2sPadGeoAbs
import imbrie.QFT2sStepF
import imbrie.QFTyISpanGen
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRCSDStmt
import imbrie.QRFreeDown
import imbrie.QUGCbStmt
import imbrie.QXFinal3

/-! # QFT2sPadGeo · the geometric step of the pad leaf: `PadGeoStmt`

Task `t2s-r2-padgeo` (Sonnet worker of the t2s lead). Log: `QF_T2S_PADGEO_log.md`. New file; nothing existing
is edited.

**Headline `padGeo`**: `QFT2sStepF.PadGeoStmt Crec s P q par' γ`, for both sides `s`, verbatim.

Route: the abstract geometry `QFT2sPadGeoAbs.padGeo_abs` (one state, one key, one birth) and the discharge of its
hypotheses at the point data of `PadBookFullS`:
* `isBooking_passD`: every non-table atom of the local pass state has an interval booking (`IsBooking`): the
  non-positive atoms by `QFTyISpanGen.H2Inv.bk` (`h2Inv_wRunC`, `h2Inv_cpassC`), the old positive atoms by the
  roster's `posBk`, the promoted atoms by `ordBk` (no `OpBelow`, no `SInv`);
* `cell_cover`: a non-free site of the local pass state lies in the clip of a stored local cell `d = S_β` of a
  birth of a clock `< t` (hence `d` meets `Q`, `Bundle.histQ`), `d` is a cell of the witness register of clock `t`
  and `S_τ` is a union of those cells (`guardIv = snap`), so `clip d ⊆ clip S_τ` or `clip d` is disjoint from it;
* `clip B ⊆ clip S`, the witness sites in `clip S` (`QRCLS.wSites_sub_tS`), `S` meets `Q` (`Bundle.histQ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sPadGeo

open ImbrieModel PX PX.RS I1OpRun I1OpStep QPRun QPT1Def QPT1Price QPRLT1 QXFinal3
open QRCSD QFT2sPadGeoAbs QFTyISpanGen QUGCbStmt

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **Bookings of the atoms of the local pass state are intervals** (every non-table atom). -/
theorem isBooking_passD {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (hL0 : 0 < L) (D : Diag L) (y : coords e → ℝ) {t : ℕ}
    (ht : t ≤ jOf F.par e) (a : (QUGCdStmt.passD F par' γ L e r D y t).st.aIdx) :
    ¬ ((QUGCdStmt.passD F par' γ L e r D y t).st.atom a).IsPos →
      (QUGCdStmt.passD F par' γ L e r D y t).st.part.IsBooking
        ((QUGCdStmt.passD F par' γ L e r D y t).st.atom a).book := by
  intro hp
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  obtain ⟨hfd, hck⟩ := QUGCdReg.hfd_hck hW (by omega)
  have hvalid : (F.Pr γ (ofBox e y)).Valid := PX.SH.withRq_valid F.bp hL.valid
  have hstart := QUSur.zone_start (F := F) (par' := par') (L := L) (e := e) (r := r) hL y
  have hA := QUGSep.hAL_wit hW
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := D)
    (ω := ofBox e y) (o := 0) hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
  have hInv : H2Inv (runLD F par' γ L e r D y t).Y.st :=
    h2Inv_wRunC (par := par') (W := WT F par' γ (ofBox e y)) (D := D) (ω := ofBox e y) (o := 0)
      hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
      (h2Inv_fstartY _ _ _ _ _ _ hL0) t ht
  have hpass : H2Inv (QUGCdStmt.passD F par' γ L e r D y t).st :=
    h2Inv_cpassC (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r D y t).Y _ _ hInv
      (hM t ht).roster.st.ordAnc
  exact hpass.bk a hp

/-- Positive atoms: the old ones by the roster's `posBk`, the promoted ones by `ordBk`. -/
theorem isBooking_passD_pos {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (y : coords e → ℝ) {t : ℕ}
    (ht : t ≤ jOf F.par e) (a : (QUGCdStmt.passD F par' γ L e r D y t).st.aIdx) :
    ((QUGCdStmt.passD F par' γ L e r D y t).st.atom a).IsPos →
      (QUGCdStmt.passD F par' γ L e r D y t).st.part.IsBooking
        ((QUGCdStmt.passD F par' γ L e r D y t).st.atom a).book := by
  intro hp
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  obtain ⟨hfd, hck⟩ := QUGCdReg.hfd_hck hW (by omega)
  have hvalid : (F.Pr γ (ofBox e y)).Valid := PX.SH.withRq_valid F.bp hL.valid
  have hstart := QUSur.zone_start (F := F) (par' := par') (L := L) (e := e) (r := r) hL y
  have hA := QUGSep.hAL_wit hW
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := D)
    (ω := ofBox e y) (o := 0) hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
  rcases a with j' | i
  · obtain ⟨p, x, α, I0, hk⟩ := hp
    exact (hM t ht).roster.st.posBk j' p x α I0 hk
  · exact (hM t ht).roster.st.ordBk i.1

/-- **Cell coverage of the local pass state.** A non-free site `z` of the pass state of clock `t` lies in the clip
of an interval `d` (a stored local cell, the guard of a local birth of a clock `< t`) that meets `Q`, and either
`clip d ⊆ clip S_τ` or `clip d` is disjoint from `clip S_τ` (`S_τ` is a union of cells of the witness register). -/
theorem cell_cover (hW : RowWit F par' γ L e r ω H μ j) (hlh : CD.lo e + 1 ≤ CD.hi e) (D : Diag L)
    (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) (τ : TIx L (birthsAt (decH r.1) t)) :
    ∀ z : Fin L, ¬ FreeAt (QUGCdStmt.passD F par' γ L e r D x t) z →
      ∃ d : PP.Iv, z ∈ clip L d ∧ d.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ d.hi ∧
        (clip L d ⊆ clip L (I1VCompose.tS τ) ∨ Disjoint (clip L d) (clip L (I1VCompose.tS τ))) := by
  intro z hz
  have hA := QUGSep.admG_wit hW
  obtain ⟨τ', hB, hS⟩ := QUSw.witTIx hW τ
  have hg := GF.guard_of_admC hW.2.1 t τ'
  rw [hB, hS] at hg
  have hRW : (runT F par' γ L ω μ H t).F = I1Geom.fReg F.par H t := (QULj.F_runT L ω μ H hA.1 t).1
  have hdis : (runT F par' γ L ω μ H t).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hRW]
    exact (I1Geom.fwf hA t).cells_disjoint
  have hP := QUGCdReg2.pcoh_runLD hW D x t ht
  have hFL : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t :=
    QUGCdPair.runLD_F (F := F) (par' := par') (γ := γ) (e := e) (r := r) D x t
  have hp : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.isPart
      ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cellOf z) = true := by
    have h : ¬ ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.isPart
      ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cellOf z) = false) := hz
    simpa using h
  obtain ⟨d, hdm, hcell⟩ := hP.stored _ hp
  have hz1 : z ∈ clip L d := by
    have : z ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell
        ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cellOf z) :=
      (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.mem_cellOf z
    rw [hcell] at this
    exact this
  rw [hFL] at hdm
  obtain ⟨β, hβ, hβk, hdS⟩ := QRCSD.FD.mem_fReg_cells hdm
  have hQ := QRCSD.Bundle.histQ hW hlh β.k (β.C, β.B, β.S) (I1TAdm.mem_birthsAt.2 ⟨β, hβ, rfl, rfl⟩)
  have hdm' : d ∈ (runT F par' γ L ω μ H t).F.cells := by
    rw [hRW]
    have h2 := hdm
    rw [QUGCdReg.fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).2] at h2
    exact (List.mem_filter.1 h2).1
  have hU : PP.UnionOfCells (runT F par' γ L ω μ H t).F.cells (I1VCompose.tS τ) := by
    rw [hg]
    exact (PP.unionOfCells_snap _ hdis _).1
  refine ⟨d, hz1, ?_, ?_, ?_⟩
  · rw [hdS]; exact hQ.1
  · rw [hdS]; exact hQ.2
  · by_cases hm : d.Meets (I1VCompose.tS τ)
    · exact Or.inl (clip_mono (hU d hdm' hm))
    · refine Or.inr (Finset.disjoint_left.2 fun w hw1 hw2 => hm ?_)
      have h1 := mem_clip.1 hw1
      have h2 := mem_clip.1 hw2
      exact ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩

end Gen

section Main
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **HEADLINE. The geometric step: `QFT2sStepF.PadGeoStmt`, verbatim, both sides.** -/
theorem padGeo {s : QRCSD.Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    QFT2sStepF.PadGeoStmt Crec s P q par' γ := by
  intro hγ hbook L e r ω H μ j hW hk y t ht ht1 hy hop τ i hpad hb ha hnt h0
  have hPad := hbook L e r ω H μ j hW hk y t ht ht1 hy hop τ i hpad hb ha hnt h0
  have hL := QUDRFin.legal_F3g (Crec := Crec) P q hγ
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit hL hW
  have hlh : CD.lo e + 1 ≤ CD.hi e := hk.2.1
  have hL0 : 0 < L := by
    have h1 := hk.1
    have h2 := hk.2.2
    omega
  have hbk : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.IsBooking
      ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book := by
    by_cases hp : ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsPos
    · exact isBooking_passD_pos hL hW _ y ht i hp
    · exact isBooking_passD hL hW hL0 _ y ht i hp
  have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) :=
    (QRCSD.clip_sub_wSites _ _ _).trans (QRCLS.wSites_sub_tS hW τ)
  have hSQ := QRCSD.Bundle.histQ hW hlh t _
    (List.get_mem (birthsAt (decH r.1) t) τ.1 : (birthsAt (decH r.1) t).get τ.1 ∈ birthsAt (decH r.1) t)
  have hcell := cell_cover hW hlh ((F3g Crec P q).D L) y (by omega) τ
  have key := padGeo_abs i hpad ha hnt hbk hBS hSQ (QRCLS.wSites_sub_tS hW τ)
    (QRCSD.clip_sub_wSites _ _ _) hlh hPad hcell
  intro z hz
  have hz' := key hz
  simp only [Finset.mem_union] at hz' ⊢
  tauto

end Main

end QFT2sPadGeo
