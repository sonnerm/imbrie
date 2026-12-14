import imbrie.QAEncoderProtectedHistory
import imbrie.QAEncoderProtectedSource
import imbrie.QAEncoderProtectedWeights
import imbrie.QAGaugeGateRegion
import imbrie.QAGaugeWeightHistory

/-! # Energy inputs on the active radial pass -/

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
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

omit [QRPC.Adm Crec] in
theorem reach_full (hj : j < J₀) :
    ∀ z ∈ V₀ j, ∀ w : Fin L, QAGauge.Triangle.within z w (833 * QPConstEx.aT (j+1)) → w ∈ Z₀ j := by
  rw [Local.window_step hj]
  intro z hz w h
  exact QULk.reachMargin 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀ j z hz w h.1 h.2

theorem history_I (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) :
    QAGauge.Budget.History TG J₀ Z₀ V₀ V₀ ε₀ := by
  refine ⟨source_I hγ hx, local_weights hγ hr, fun _ hj _ hk => nested_before hj.le hk,
    fun _ _ => Finset.Subset.refl _, fun _ hj _ hu => floors_before hs hγ hr hx hj.le hu, ?_⟩
  intro k hk U hne hu p hp
  exact QAProtected.Local.table_sample hγ hr x y hk hne hu hp

end Prices
end QAProtected
