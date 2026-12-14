import imbrie.QAGaugeGateBudget
import imbrie.QAGaugeGateReserve
import imbrie.QAGaugeFrontier

/-! # Explicit constants for the stronger joint comparison -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QAGauge
namespace QAWide

theorem rate_budget {ε τ M A : ℝ} (h : 0 < ε) (ht : ε ≤ 1/100)
    (hp : ε ≤ τ) (hm : M * ε ≤ 10) (ha : ε ^ (-(5:ℝ)) ≤ A) :
    4 / ε ≤ ε ^ (-(2:ℝ)) ∧
    ε ^ (-(20:ℝ)) * (12 * (ε ^ (-(20:ℝ)) + (2 * (4 / ε) * M / τ))) ≤
      A * ε ^ (-(100:ℝ)) := by
  have hs : ε ≤ 1 := by linarith
  have hb (c : ℝ) (hc : c ≤ 100) : c ≤ ε ^ (-(1:ℝ)) := by
    rw [Real.rpow_neg h.le, Real.rpow_one, ← one_div, le_div_iff₀ h]
    exact (mul_le_mul_of_nonneg_right hc h.le).trans (by linarith)
  constructor
  · rw [div_eq_mul_inv, show ε⁻¹ = ε ^ (-(1:ℝ)) by rw [Real.rpow_neg h.le,Real.rpow_one]]
    exact (mul_le_mul_of_nonneg_right (hb 4 (by norm_num)) (by positivity)).trans_eq (by
      rw [← Real.rpow_add h]
      norm_num)
  have he : 2 * (4 / ε) * M / τ ≤ ε ^ (-(20:ℝ)) := by
    rw [div_le_iff₀ (h.trans_le hp)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
    have hl : 2 * (4 / ε) * M ≤ 80 * ε ^ (-(2:ℝ)) := by
      rw [Real.rpow_neg h.le, Real.rpow_two]
      field_simp
      linarith
    refine hl.trans ((mul_le_mul_of_nonneg_right (hb 80 (by norm_num)) (by positivity)).trans ?_)
    nth_rw 4 [← Real.rpow_one ε]
    rw [← Real.rpow_add h, ← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_ge h hs (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  calc
    _ ≤ ε ^ (-(20:ℝ)) * (24 * ε ^ (-(20:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ε ^ (-(20:ℝ)) * (ε ^ (-(1:ℝ)) * ε ^ (-(20:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb 24 (by norm_num))
        (by positivity)) (by positivity)
    _ ≤ _ := by
      simp only [← Real.rpow_add h]
      exact Real.rpow_le_rpow_of_exponent_ge h hs (by norm_num)

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)

theorem rate_funds (P : DisorderLaw) {γ : ℝ} (hγ : (F₀ P).InRange γ) :
    let ε := ((F₀ P).P γ).ε
    let τ := min ((F₀ P).n γ).τ0 1
    let M := rawFactor ((F₀ P).P γ).Cres
    4 / ε ≤ ε ^ (-(2:ℝ)) ∧
    ε ^ (-(20:ℝ)) * (12 * (ε ^ (-(20:ℝ)) + (2 * (4 / ε) * M / τ))) ≤
      (QAExact.ledger P γ).A * ε ^ (-(100:ℝ)) := by
  intro ε τ M
  have hl := ledger_ranges P hγ
  have he : 0 < ε := hl.ok.eps_pos.trans_eq hl.eq
  have hb : ε ≤ QPConstEx.εb P.densityBound := (QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le
  have ht : ε ≤ 1 / 100 := hl.small.trans (by norm_num)
  have hu : ε ≤ 1 := by linarith
  have hp : ε ≤ τ := by
    refine le_min ?_ hu
    refine le_trans ?_ (Triangle.small_charge he (hb.trans (QPConstEx.εb_le_ePre _)))
    have hpow := Real.rpow_le_rpow_of_exponent_ge he hu (show (1/2:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))
  have ha := (QAExact.ledger_spec P γ hγ).2.2.2.2.2.2.2
  rw [hl.eq] at ha
  exact rate_budget he ht hp (Triangle.raw_factor_small he (hb.trans (QPConstEx.εb_le_δT _)))
    ha
end QAWide

