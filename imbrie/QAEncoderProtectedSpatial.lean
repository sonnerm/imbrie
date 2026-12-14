import imbrie.QAGaugeWeightSpace

/-! # Summability at the radial coordinate scale -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QAGauge.Budget

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
  {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))

theorem coordinate_one (hx : x ∈ D₀) (c : QPT1Price.coords e) : |x c| ≤ 1 := by
  have h := QPDRA.Dr_sub F₀ p₀ γ L e r.1 hx.1.1 c
  unfold QPDRA.Ar at h
  split_ifs at h <;> first | exact h.2 | exact h

theorem coordinate_two (hx : x ∈ D₀) (hy : y ∈ D₀) (c : QPT1Price.coords e) : d₀ c ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (coordinate_one hx c) (coordinate_one hy c)).trans_eq (by norm_num))

theorem spatial (hγ : (F₀).InRange γ) (hx : x ∈ D₀) (hy : y ∈ D₀) (S : Finset (QPT1Price.coords e)) :
    Spatial ε₀ S φ₀ d₀ := by
  have hε := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1
  have hs := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).2.le.trans ((QPConstEx.εb_le_δT _).trans
    (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small))
  have hu : ε₀ ^ (1/10:ℝ) ≤ 1/2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (10:ℕ) ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_mul_natCast hε.le,show (1/10:ℝ)*(10:ℕ) = 1 by norm_num,Real.rpow_one]
    exact hs.trans (by norm_num)
  intro s
  refine le_trans ?_ (spatial_dist (by positivity) hu (by norm_num : (0:ℝ) < 100000) le_rfl
    (coordinate_two hx hy) S s)
  exact le_of_eq (Finset.sum_congr rfl fun c _ => by
    rw [← Real.rpow_mul hε.le]
    congr 2
    unfold QAPair.dist QFEgNeed.phiDist
    ring)

end Prices
end QAProtected
