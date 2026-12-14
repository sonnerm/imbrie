import imbrie.QAGaugeAlignedRel
import imbrie.QAGaugeDomain
import imbrie.QAGaugeDomainKept

/-! # The phase relation on all retained classes -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem kept_rel (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ) :
    QAGauge.Box.Kept (F₀) γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII (T₀) (F₀) γ L e c r
      let D := QAGauge.Box.dom (T₀) (F₀) γ L e c
      ∀ x ∈ D, ∀ y ∈ D,
        (∀ k ≤ ρ.clock, ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y k) ((pair ρ x y).rB k)) ∧
          QPFRow.readG ρ ((pair ρ x y).rB ρ.clock) = QPFRow.val ρ y := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy
  let pv := fun _ : PX.FH.BirthRec => true
  have hl : ∀ z ∈ D, QRD7.LocRunHypG ρ z := fun z h =>
    QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u r
      (hlt r hr).le h.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u h.1)
  have hz := QRGL.zoneRec_F3g P QUConst.qStar hγ cut L ω j i t hcap pv u hu keep r hr
  refine rel_read (ρ := ρ) rfl (hl x hx) (hl y hy) ?_
  exact QRM12Z.simpleG_on ρ two_pos
    (fun z h b _ hb => QPGeoFz.testGap2_domRGap rfl r z h b hb)
    (QRM12Z.ctx_of_zoneOn hz) y hy.1

end QAAligned
