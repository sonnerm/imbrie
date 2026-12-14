import imbrie.QAEncoderProtectedSample
import imbrie.QAGaugeWeightRows

/-! # Both local inventories on the Type I radial comparison -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

open QAGauge.Budget

theorem local_weights (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) :
    Weights TG J₀ Z₀ V₀ ε₀ := by
  constructor
  · intro j hj U he hu
    obtain ⟨ω,hω,Z,_,⟨a⟩,hZ,_,_⟩ := physical_samples (x := x) (y := y) hγ hr hj
    exact Before.of_witness hγ hω j he ⟨Z,hZ,⟨a.mono hu⟩⟩
  · intro j hj U he hu
    obtain ⟨ω,hω,_,Z,_,_,⟨a⟩,hZ⟩ := physical_samples (x := x) (y := y) hγ hr hj
    exact After.of_witness hγ hω j he ⟨Z,hZ,⟨a.mono hu⟩⟩

end Prices
end QAProtected
