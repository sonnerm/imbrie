import imbrie.QULkAsm
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULkPos · the witness's clocks in the positive-volume shapes; the local diameter (worker QULk)

Round of 2026-12-07 20:00; log `QU_LK_log.md` §3. QULc's F1 (`QU_LC_log.md`): the clause `iv` of every
`T1Runs` variant is false at `L = 0`; QULm (`QU_LM_log.md`) and QULi (`QULiFam.T1RunsPos`) restate the
Type I clauses under `0 < L`. The witness's clocks `QULkAsm.w_F3` hold at EVERY `L`; here they are
given in the positive-volume shapes (`w_F3_pos`: the field `w` of `QULi.T1RunsPos` and the hypothesis `hw`
of `QULi.ivmid_fam`; `wRun_F3_pos`: the field `w` of QULm's `T1RunsWRp`).

`allDiam_runT_of_adm` bounds every atom of the completed run of `F3` at ANY sample, mask and `FH.Adm`
clock-sorted history (LR's invariants with `KindInv`, then QULe's `sameRoster_run`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULk

open ImbrieModel PX QPT1Def QPRLT1 QPConstEx QXFinal3

section Pos
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

/-- **The witness's clocks on positive volume** (the field `w` of `QULi.T1RunsPos`, the hypothesis `hw`
of `QULi.ivmid_fam`, and the clock form of QULm's `T1RunsDRp.w`), at the families of `QULkBox` at `F3`. -/
theorem w_F3_pos (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j) k :=
  fun L e r ω H μ j hW _ => w_F3 P q hcp hL r0 L e r ω H μ j hW

/-- **The witness's run on positive volume** (the field `w` of QULm's `T1RunsWRp`). -/
theorem wRun_F3_pos (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → 0 < L →
      QULb.CRunCFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j) (j + 1) :=
  fun L e r ω H μ j hW _ => wRun_F3 P q hcp hL r0 L e r ω H μ j hW

end Pos

/-! ## The diameter of any completed run of `F3` at an `FH.Adm` history -/

/-- **Every atom of the completed run of `F3` has diameter at most `617 a_{k+1}`**, at ANY sample, mask
and clock-sorted history that is `FH.Adm` for some oracles, at every clock. -/
theorem allDiam_runT_of_adm (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) {L : ℕ}
    (ω : Disorder) (μ : ℤ → Bool) {H : I1Hist.Hist} {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} (hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3 P q).par) guard hard PX.FH.CC.empty H)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3 P q) par' γ L ω μ H k).Y := by
  have hp := lrParHyp_F3 P q γ hL ω
  have h1 : QLPass.AllDiam (sT.c * sT.a k) (PX.LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
      ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k) :=
    allDiam_fRun hp ((F3 P q).D L) μ ω 0 ((F3 P q).plus L) hA k (cph_F3 P q γ ω k)
  have h1' : QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3 P q) par' γ ω) ((F3 P q).D L)
      (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k) := h1
  have hgf : I1QPass.PendGF (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)).st :=
    (PX.LR.minv_fstartY_aux hp.run μ ω 0 ((F3 P q).plus L)).pendGF
  have hR : I1QRel.SameRoster (runT (F3 P q) par' γ L ω μ H k).Y
      (QPLR.fZ (WT (F3 P q) par' γ ω) ((F3 P q).D L)
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k) :=
    (QULe.sameRoster_run
      (show (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)).st.k = 1 from rfl)
      hs hp.run.valid hgf k).1
  obtain ⟨e⟩ := hR
  exact allDiam_of_rIso e h1'

end QULk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX QPT1Def QPConstEx QXFinal3

theorem allDiam_runT_of_admg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc) {L : ℕ}
    (ω : Disorder) (μ : ℤ → Bool) {H : I1Hist.Hist} {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} (hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3g Crec P q).par) guard hard PX.FH.CC.empty H)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3g Crec P q) par' γ L ω μ H k).Y := by
  have hp := lrParHyp_F3g P q γ hL ω
  have h1 : QLPass.AllDiam (sT.c * sT.a k) (PX.LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
      ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k) :=
    allDiam_fRun hp ((F3g Crec P q).D L) μ ω 0 ((F3g Crec P q).plus L) hA k (cph_F3g (Crec := Crec) P q γ ω k)
  have h1' : QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
      (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H k) := h1
  have hgf : I1QPass.PendGF (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)).st :=
    (PX.LR.minv_fstartY_aux hp.run μ ω 0 ((F3g Crec P q).plus L)).pendGF
  have hR : I1QRel.SameRoster (runT (F3g Crec P q) par' γ L ω μ H k).Y
      (QPLR.fZ (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
        (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H k) :=
    (QULe.sameRoster_run
      (show (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)).st.k = 1 from rfl)
      hs hp.run.valid hgf k).1
  obtain ⟨e⟩ := hR
  exact allDiam_of_rIso e h1'

end QULk
