import imbrie.QAEncoderProtectedProfile
import imbrie.QAEncoderProtectedReady
import imbrie.QAPairGeoFee
import imbrie.QAShellSharp

/-! # At a Type I pass the profile loss is measured at the current clock -/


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

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))

theorem sharp_before (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (a : QULocNF.AccN (TG).W.P ((TG).rA j).Y.st (QUNv.lF (TG).W.P ((TG).rA j).Y))
    (c : QPT1Price.coords e) :
    let p := (TG).W.P
    let Y := ((TG).rA j).Y
    let g := Y.st.ord.entry a.1.1
    QAGauge.leastProfile p Y (φ₀ c) a ≤ max (QULocNF.tgN p Y.st (QUNv.lF p Y) a : ℝ)
      (φ₀ c g.anchor + (37/10000)*(QPConstEx.aT (j+1):ℝ)) := by
  obtain ⟨hw,hrg,hm⟩ := register_before (y := y) hγ hr hx hj
  have hv := (grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := j) hγ).valid
  exact QAShell.sharp (Y := ((TG).rA j).Y) (P := (TG).W.P) hw hm.pcoh hv rfl rfl hm.roster hrg
    (normal_grades hγ hr hx hy hj) (earlier_shell (x := x) (y := y) (L := L) (e := e)
      (r := r) (n := n) (j := j) hγ) hm.k rfl (by norm_num : (100000:ℝ) ≤ 1000000) c.1.1 a

end Prices
end QAProtected
