import imbrie.QAEncoderProtectedCharges
import imbrie.QAEncoderProtectedScope
import imbrie.QAEncoderUniform
import imbrie.QAGaugeWeightAnchors
import imbrie.QAShellScope

/-! # The local Type I comparison, including all later clocks -/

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
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

variable {S : Finset (QPT1Price.coords e)}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀
local notation "W₀" => ((4:ℝ) / ε₀)

theorem priced_I (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (F₀).InRange γ) (htiny : QAShell.Tiny ε₀) (hc : QAGauge.Budget.Constants ε₀)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀)
    (hoff : ∀ c, c ∉ S → x c = y c) (hj : j < J₀)
    (hp : Past TG V₀ W₀ ε₀ S φ₀ d₀ j)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y}
    (h : Prior TG Z₀ W₀ ε₀ S φ₀ d₀ j E) :
    Priced TG (shifted_ok hγ hr hx hy) j hj E (V₀ j) W₀ S φ₀ d₀ := by
  have ok := shifted_ok hγ hr hx hy
  have hsc := scope_I hs hγ htiny hc hr hx hy hj hp h
  have hloc := local_I hγ hr hx hy hj h hsc
  have hwid := width_I hγ hr hx hy hj hoff E
  have hpre := prepare_pair hs hγ hr hx hy hj
  have hrd := pair_ready hs hγ hr hx hy hj
  have hd := distances_I (S := S) hγ hr hx hy hj
  have hg := gates_I (S := S) hs hγ hr hx hy hj
  have hpart := parts_I h
  have hga := QFEcSplit.gateAll_rA TG hpre.ϑ j
  have hgb := QFEcSplit.gateAll_rB TG hpre.ϑ' j
  obtain ⟨hmotion,hanchor⟩ := QAShell.pass_of_scope hsc ok hpre.valid hpre.grade hrd hpart
    hga hgb hpre.left hpre.right h.high hwid hloc hd hg
  exact ⟨hsc.residual_of_anchors ok hpre.valid hpre.heq hpre.nn hrd h.high
    ⟨E,h.low⟩ hwid hanchor,hmotion⟩

theorem historic_I (hs : QFTyIR3.StripNeedC Crec P) (hu : QAShell.UniformSmall P) :
    Historic Crec P := by
  unfold Historic
  intro F γ hγ L e n r hr x hx y hy S hoff K T φ dv j hj hp E h
  obtain ⟨htiny,hc⟩ := hu hγ
  exact priced_I hs hγ htiny hc hr hx hy hoff hj hp h

theorem local_costs (hs : QFTyIR3.StripNeedC Crec P) (hu : QAShell.UniformSmall P) :
    Local.Costs Crec P :=
  costs_of_historic hs (historic_I hs hu)

end Prices
end QAProtected
