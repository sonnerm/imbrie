import imbrie.QAEncoderScope
import imbrie.QAEncoderProtectedSpatial
import imbrie.QAEncoderProtectedEnergy
import imbrie.QAEncoderProtectedProfile

/-! # Active-cost and energy data for Type I -/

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

theorem scope_I (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (F₀).InRange γ) (htiny : QAShell.Tiny ε₀) (hc : QAGauge.Budget.Constants ε₀)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (hp : Past TG V₀ W₀ ε₀ S φ₀ d₀ j)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y}
    (h : Prior TG Z₀ W₀ ε₀ S φ₀ d₀ j E) :
    QAGauge.Budget.Scope TG J₀ j Z₀ V₀ V₀ P.densityBound ε₀ S φ₀ d₀ := by
  have hm := (register_before (y := y) hγ hr hx hj).2.2
  have hd := (both_access hs hγ hr hx hy hj).1.diam
  have hb := ((shifted_ok hγ hr hx hy).okA j hj).book
  exact QAShell.scope_of_history hγ htiny hc (history_I hs hγ hr hx) hj rfl
    (normal_grades hγ hr hx hy hj) hm.k hd hb hm.roster (reach_full hj)
    (fun _ => abs_nonneg _) (spatial hγ hx hy S)
    (QAGauge.Budget.mild (by norm_num : (100000:ℝ) ≤ 1000000)) h.major (earlier_major hp)

theorem local_I (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y}
    (h : Prior TG Z₀ W₀ ε₀ S φ₀ d₀ j E)
    (hp : QAGauge.Budget.Scope TG J₀ j Z₀ V₀ V₀ P.densityBound ε₀ S φ₀ d₀) :
    QAShell.LocalBound TG j (Z₀ j) (V₀ j) E (QAGauge.Budget.high ε₀ j) S φ₀ d₀ P.densityBound := by
  have hm := (register_before (y := y) hγ hr hx hj).2.2
  have hv := (grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := j) hγ).valid
  exact QAShell.local_of_scope hγ hp hv (normal_grades hγ hr hx hy hj) hm.k
    (QAGauge.Triangle.dist_slow (by norm_num : (100000:ℝ) ≤ 1000000)) h.high

end Prices
end QAProtected
