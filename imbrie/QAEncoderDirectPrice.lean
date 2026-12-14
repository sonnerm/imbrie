import imbrie.QAEncoderDirectPay
import imbrie.QAWidePos

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

theorem direct_price {Ld : QPGeoFz.Ledg} {C : I1BRun.Consts} {dstar ε : ℝ} {P : DisorderLaw}
    (h : QAGauge.Ranges Ld C dstar ε) (hs : Small P ε)
    (hw : 4/ε ≤ ε ^ (-(2:ℝ))) (k : QUBxRowsDR.PK) :
    QAGauge.lowCost k + QPGeoFz.frameFz C dstar k * (1/100) +
        QAGauge.posContribution (4/ε) ε 150 (Ld.r / 512) 101024 (512 * QPGeoFz.floorK C dstar k) ≤
      QPGeoFz.betaFz C dstar k := by
  have hW : (0:ℝ) ≤ 4 / ε := div_nonneg (by norm_num) hs.pos.le
  have hu : 2 + 2 ≤ 150 - Ld.r / 512 * (↑(101024 : ℕ) : ℝ) / 2 := by
    norm_num
    linarith only [h.rate]
  have hf : 0 ≤ QPGeoFz.frameFz C dstar k := (Real.rpow_nonneg h.ok.eps_pos.le _).trans (h.ok.fr k)
  have hT := QAWide.row_scalar (βN := 0) (βT := QPGeoFz.frameFz C dstar k * (1/100))
    h hs.raw hW (by norm_num : 101024 ≤ (200000 : ℕ)) (by norm_num) hw hu k (by linarith)
  linarith only [hf,hT]

end QAAligned
