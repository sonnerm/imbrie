import imbrie.QAEncoderProtectedDual
import imbrie.QAEncoderProtectedGateZero
import imbrie.QAEncoderProtectedSharp
import imbrie.QAEncoderWidthI
import imbrie.QAGaugeWeightScope
import imbrie.QAShellPaid

/-! # Radial bounds used by the actual shell comparison -/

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

theorem distances_I (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    QAShell.Distances (TG).W.P ((TG).rA j).Y j S φ₀ (V₀ j) :=
  fun a _ c _ => sharp_before hγ hr hx hy hj a c

theorem gates_I (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    QAGauge.Triangle.GateShift TG j (V₀ j)
      (QAGauge.Triangle.toll j * (QAGauge.Budget.high ε₀ (j+1)/4))
      (QAGauge.Budget.anchorW ε₀ j) S φ₀ d₀ := by
  have hε := QPConstEx.epsOf_pos hγ.1
  have hW : ∀ k, 0 ≤ QAGauge.Budget.high ε₀ k := by
    intro k
    unfold QAGauge.Budget.high QADual.reserve
    positivity
  exact gate_shift_I hs hγ hr hx hy hj (fun _ => abs_nonneg _)
    (mul_nonneg (QADual.toll_bounds j).1 (div_nonneg (hW _) (by norm_num)))
    (fun m => mul_nonneg (hW j) (Real.rpow_nonneg hε.le _))

omit [QRPC.Adm Crec] in
theorem parts_I {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y}
    (h : Prior TG Z₀ W₀ ε₀ S φ₀ d₀ j E) :
    ((TG).rB j).Y.st.part = ((TG).rA j).Y.st.part :=
  QAShell.part_of_reg (T := TG) (same_part0 (F := F₀) (p := p₀) (γ := γ) (n := n) (r := r)
    (L := L) (x := x) (y := y)) h.reg

end Prices
end QAProtected
