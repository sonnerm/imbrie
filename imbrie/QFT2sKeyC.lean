import imbrie.I1WRun
import imbrie.QFT2sStepF
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRCLPComp
import imbrie.QRCSP
import imbrie.QXFinal3

/-! # QFT2sKeyC · consumer check of the step-form point strip at geo's call site (Part A)

Log: `QF_T2S_KEYC_log.md`. New file; nothing existing is edited.

`locRunHyp_ptS`: `QRCSP.locRunHyp_ptD` with `QRCSP.CollarStripPtD` replaced by the step form
`QFT2sStepF.CollarStripPtS` and the hypothesis `CD.lo e + 1 ≤ CD.hi e` replaced by `KeyBdK L e`
(the zone form and the clock-0 base case are those of `QRCSP.opInLoc_at_ptD`; the induction hypothesis is
passed to the strip, as in the former `QFT2sStepF.opLocUpToK_of_S`, removed as unused and now in the attic).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sKeyC

open ImbrieModel PX PX.RS I1WRun QPT1Def QPT1Price QPRLT1 QXFinal3

section Joint
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **Stage 6 at one clock at a point with `PtD`, strip in step form** (`QRCSP.opInLoc_at_ptD` with
`CollarStripPtS`; the operator clause below `t` is a hypothesis). -/
theorem opInLoc_at_ptS (hγ : (F3g Crec P q).InRange γ) (hs : QFT2sStepF.CollarStripPtS Crec P q par' γ)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hk : QRCSD.KeyB.KeyBdK L e) {y : coords e → ℝ}
    (hy : QRCSP.PtD (F3g Crec P q) par' γ L e r y) {t : ℕ} (ht : t ≤ jOf (F3g Crec P q).par e)
    (hlow : QFT2sStepF.OpBelow Crec P q par' γ L e r y t)
    (he : QRCLP.EdgeReadsAt (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hQ : CD.lo e + 1 ≤ CD.hi e := hk.2.1
    have hC : QUSw.Chain0 (F3g Crec P q) par' γ L e ω μ H :=
      QRCol0.chain0_of _ par' γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide) (QRCC0.a12_F3g P q γ ω)
    exact QRCC0.opInLoc0_F3g_of_chain P q hγ hW hQ hC ((F3g Crec P q).D L) y
  have hz := QRM12ZL.opInLoc_zone_tests P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.2.2 (k := t) (by omega)
  intro τ i hi hnt
  by_cases hb : (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆
      resBox e
  · refine hz.2 τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j
      (ofBox e y) t (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e r ω H μ j hW hk y t ht ht1
      (QFTyIPC.ptDLt_of_ptD hy t) hlow τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- **`QUGCdRun.LocRunHyp` of the local run at a point with `PtD`, strip in step form.** The statement of
`QRCSP.locRunHyp_ptD` with `CollarStripPtD` replaced by `CollarStripPtS`, `hQ` by `KeyBdK L e`, and
`CompPrimFlipS` (now a theorem) discharged. -/
theorem locRunHyp_ptS (hγ : (F3g Crec P q).InRange γ) (hs : QFT2sStepF.CollarStripPtS Crec P q par' γ)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hk : QRCSD.KeyB.KeyBdK L e) {y : coords e → ℝ}
    (hy : QRCSP.PtD (F3g Crec P q) par' γ L e r y) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y := by
  have hL := QUDRFin.legal_F3g P q hγ
  have hCA := QUSur.hCA_F3g (Crec := Crec) P q γ
  have hε : 0 ≤ ((F3g Crec P q).P γ).ε := hL.valid.ε_pos.le
  have hst := QUSup.locRun_start (F3g Crec P q) γ L e r y
  have key : ∀ t, t < jOf (F3g Crec P q).par e →
      QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htK
      have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit hL hW
      have hbelow : QFT2sStepF.OpBelow Crec P q par' γ L e r y t := fun s hs' => ih s hs' (by omega)
      have hlow := QUSur.clockLoc_upto hL hCA hW ((F3g Crec P q).D L) y hst (M := t) (by omega) hbelow
      have he := QRCLP.edgeReadsAt_low hε QRCLP.compPrimFlipS hW ((F3g Crec P q).D L) y (by omega) hlow
      exact opInLoc_at_ptS P q par' hγ hs hW hk hy htK.le hbelow he
  exact QUSur.locRunHyp_of_opIn hL hCA hW ((F3g Crec P q).D L) y hst key

end Joint

end QFT2sKeyC
