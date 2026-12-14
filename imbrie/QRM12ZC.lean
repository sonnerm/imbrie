import imbrie.QRM12ZL
import imbrie.QRM12W0
import imbrie.QRL6D
import imbrie.QRL6F
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QXFinal3

/-! # QRM12ZC · M12 zone bundle: the two clock hypotheses of `fields_recC_F3g`

Log: `QR_M12ZC_log.md`. New file; nothing existing edited.

1. `row_clock_le`: every row `r` of a record class `recC … pv keep τ`, `τ ∈ ltYCx`, has `r.t ≤ j`
   (rows are tagged rows of shells, `tagged_spec`/`pfTagP_clock`; shells of the root have clock `< j + 1`,
   `QRL6D.ok_rootC`, `tagP_A`).
2. `gaugeG_clock_zero`: P3b is TRIVIAL at clock `0` (both runs are the start state), so `h.t ≠ 0` is not needed.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12ZC

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
open PX.FH QPBXTC CLEx QPBXTCCert QPBXTCCertYC

/-- **Row clocks of a record class are `≤ j`.** -/
theorem row_clock_le {F : RuleFam} {γ : ℝ} {cut : QPBXTCStop.CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) {r : KRow}
    (hr : r ∈ (recC F γ L ω j i pv keep τ).rows) : r.t ≤ j := by
  have hp := hRecRowsCC F γ L ω j i t (cut L ω j i t) (fun σ _ => keep σ)
    (QPBXY.pivOf F γ L ω j i pv) τ hτ
  have hr' : r ∈ keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => keep σ) (toL τ) :=
    hp.subset hr
  obtain ⟨p, hpm, hpr⟩ := List.mem_flatMap.mp hr'
  obtain ⟨hr2, -⟩ := List.mem_filter.mp hpr
  have hx : (p.1, r) ∈ tagged (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) :=
    List.mem_flatMap.mpr ⟨p, hpm, List.mem_map.mpr ⟨r, hr2, rfl⟩⟩
  rw [← QRL6F.pfTagP_map_snd _ _ τ []] at hx
  obtain ⟨e, he, hex⟩ := List.mem_map.mp hx
  have hinv : QRL6D.Inv j (texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
  have hok : QRL6D.Ok (j + 1) (texShellAtC F γ ω L j i t) := QRL6D.ok_rootC _ _ hinv 1 i t
  have hl := QRL6D.lok_labelings (stdPlanC (cut L ω j i t)) _ _ hok τ hτ
  have h1 := (QRL6D.tagP_A _ _ τ _ hl [] e he).1
  have h2 := QRL6F.pfTagP_clock _ _ τ [] e he
  have : e.2.2 = r := congrArg Prod.snd hex
  rw [this] at h2
  omega

/-! ## 2. P3b at clock 0 is trivial -/

section Clock0
open QPFRow QPFRowRad

/-- At clock `0` the run of `FeG` is the start state for every provider and tables, so `GaugeG` holds for every
route. -/
theorem gaugeG_clock_zero (ρ : FormalRow) (rt : RouteG ρ) (h0 : ρ.clock = 0) : GaugeG rt := by
  intro x _ y _
  unfold val FeG
  rw [h0]
  rfl

/-- **`GaugeGR` at clock `0`** on any `D`, pairs inside `ρ.dom`. -/
theorem gaugeGR_clock_zero (ρ : FormalRow) (rt : RouteG ρ) (h0 : ρ.clock = 0)
    {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hDd : D ⊆ ρ.dom)
    (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) : GaugeGR rt D Pr :=
  gaugeGR_of_G hDd hPd (gaugeG_clock_zero ρ rt h0)

end Clock0

/-! ## 3. `fields_recC_F3g` without the clock hypotheses -/

section Fields
open QPT2Cat QPT2Cover QPBXTCCert QPBXT QXFinal3 QRM12ZL
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`fields_recC_F3g'`**: `QRM12ZL.fields_recC_F3g` with `h.t ≤ j` and `h.t ≠ 0` removed. `h` is a row of the
record class of a term `τ` of the labelings `ltYCx` of a shell (the quantification of `AllRec`/`FrozenDataIIC`). -/
theorem fields_recC_F3g' (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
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
        (recC (F3g Crec P q) γ L ω j i pv keep τ)))
    (hx : ∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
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
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) := by
  have ht : h.t ≤ j := row_clock_le hτ pv keep hrow
  by_cases h0 : h.t = 0
  · have hloc := fun x hxD => locRunHypG_recC_F3g P q hγ hP hs hu i pv keep τ h ht (hx x hxD)
    refine ⟨?_, QRM12Z.ctxTc_rowT rfl h Tt hz hloc⟩
    exact gaugeGR_clock_zero _ _ h0 (QRM12W0.domRGap_sub_dom h Tt)
      (fun x y hxy => ⟨QRM12W0.domRGap_sub_dom h Tt (hPd x y hxy).1,
        QRM12W0.domRGap_sub_dom h Tt (hPd x y hxy).2⟩)
  · exact fields_recC_F3g P q hγ hP hs hu i pv keep τ h ht h0 Tt hPd hz hx

end Fields

end QRM12ZC
