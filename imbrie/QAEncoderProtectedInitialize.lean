import imbrie.QAEncoderProtectedDual
import imbrie.QAEncoderProtectedRadius
import imbrie.QAEncoderProtectedStart
import imbrie.QAGaugeGateRun

/-! # The initial scale has enough weight for both rates -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

variable {A u : ℕ → ℝ} {S : Finset (QPT1Price.coords e)} {v : ℝ}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

local notation "rL" => (fun _ : ℕ => (150 : ℝ))
local notation "rH" => (fun _ : ℕ => (157 : ℝ))
local notation "W₀" => ((4:ℝ) / ε₀)

omit [QRPC.Adm Crec] in
theorem small_eps (hγ : (F₀).InRange γ) : ε₀ ≤ 1/32 :=
  (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).2.le.trans ((QPConstEx.εb_le_δT _).trans
    (QPConstEx.δT_le_θT.trans (QPConstEx.θT_le_small.trans (by norm_num : (1:ℝ)/10^12 ≤ 1/32))))

omit [QRPC.Adm Crec] in
theorem weight_range (hγ : (F₀).InRange γ) : 4 ≤ W₀ ∧ W₀ ≤ ε₀ ^ ((93:ℝ)-150) := by
  have hε := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1
  have h4 : ε₀ ≤ 1/4 := (small_eps hγ).trans (by norm_num)
  have he : ε₀ ≤ 1 := h4.trans (by norm_num)
  refine ⟨(QAGauge.Triangle.broad_funds hε he (show (43000:ℝ) ≤ 1000000 by norm_num)).1,?_⟩
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hε he
    (by norm_num : (93:ℝ)-150 ≤ -(2:ℝ)))
  rw [Real.rpow_neg hε.le,Real.rpow_two,← one_div]
  field_simp
  linarith only [h4]

theorem start_dual {T : QUNv.TwoRun L} {K : ℕ → Finset (Fin L)} {W ε : ℝ}
    {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA 0).Y (T.rB 0).Y)
    (hm : QAGauge.Major (K 0) T.Y0 T.W.P.Γ)
    (hl : QAGauge.Monitor (K 0) (QAGauge.Triangle.funds W 0) ε 150 S φ dv ((QAGauge.rateLedger T (QAGauge.Triangle.funds W) rL ε φ).a 0) e)
    (hh : QAGauge.Monitor (K 0) (QADual.reserve W ε 0) ε 157 S φ dv ((QAGauge.rateLedger T (QADual.reserve W ε) rH ε φ).a 0) e) :
    ∃ e, Prior T K W ε S φ dv 0 e :=
  ⟨e,rfl,hm.strip,hl,hh⟩

omit [QRPC.Adm Crec] in
theorem initialize_pair (hγ : (F₀).InRange γ) (hx : x ∈ D₀) (hc : QAPair.Together S)
    (hv : 0 < v) (hy : SLPolar.dil S v x ∈ D₀) :
    let y := SLPolar.dil S v x
    ∃ e', Prior (shifted F₀ p₀ γ L e n r x y) Z₀ W₀ ε₀ S φ₀
      (fun c => |x c - y c|) 0 e' := by
  let z := SLPolar.dil S v x
  have hε := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1
  have he : ε₀ ≤ 1 := (small_eps hγ).trans (by norm_num)
  have hC : (43000:ℝ) ≤ 1000000 := by norm_num
  obtain ⟨hW,hw⟩ := QAGauge.Triangle.broad_funds hε he hC
  have hw0 : 0 ≤ W₀ := by linarith only [hW]
  obtain ⟨hL,hL'⟩ := QAGauge.Triangle.broad_start hε he hC hW hw (by norm_num : (150:ℝ) ≤ 158)
  obtain ⟨hH,hH'⟩ := QAGauge.Triangle.broad_start hε he hC hW hw (by norm_num : (157:ℝ) ≤ 158)
  have h := (QAGauge.Triangle.fund_bounds hw0 0).2.trans (QADual.reserve_ge hw0 hε he 0)
  refine start_dual (T := shifted F₀ p₀ γ L e n r x z) (K := Z₀)
    (initial F₀ p₀ γ L e n r x z) (start_major (y := z) hγ hx) ?_ ?_
  · exact start (A := QAGauge.Triangle.funds W₀) (u := rL) hγ hx hc hv hy hL (by norm_num) (by norm_num) hL'
  · exact start (A := QADual.reserve W₀ ε₀) (u := rH) hγ hx hc hv hy (hH.trans h) (by norm_num)
      (by norm_num) (hH'.trans (mul_le_mul_of_nonneg_right h (by positivity)))

end Prices
end QAProtected
