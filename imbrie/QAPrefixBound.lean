import imbrie.QUJetF3
import imbrie.QUConst

/-!
# Uniform control of the prefix on free radial lines

The prefix derivative estimate has slack from the growth exponent
117 versus 160. This leaves 3/8 of the slope budget for later clocks.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
open ImbrieModel.Prefix.Inventory (growth)

namespace QAPrefixBound

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem ready (hγ : (F₀).InRange γ) :
    let nm := (F₀).n γ
    let p := (F₀).P γ
    0 < nm.τ0 ∧ 0 < nm.ε ∧ nm.ε ^ nm.κpre ≤ 1 ∧
    |p.γ| * (3 * (1 + 24) / nm.ε ^ nm.κpre) * (144 * Real.exp 24) ^ PX.SB.K p ≤ 1 ∧
    ((PX.SB.K p : ℝ) + 1) * (|p.γ| * (144 * Real.exp 24) ^ PX.SB.K p) ≤
      nm.τ0 * nm.ε ^ nm.κpre / 80 := by
  dsimp only
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε0, hεb⟩ := QPConstEx.eps_of_inRange hFT
  have hτ0 : 0 < QPConstEx.τT P.densityBound := QPConstEx.τT_pos _
  have hτ1 : QPConstEx.τT P.densityBound ≤ 1 := (QPConstEx.τT_le _).trans (by norm_num)
  have hε1 : QPConstEx.epsOf γ ≤ 1 :=
    (hεb.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  have hpre : QPConstEx.epsOf γ ≤ (QPConstEx.τT P.densityBound / (8 * growth 1 ^ 40)) ^ 2 :=
    hεb.le.trans (QPConstEx.εb_le_ePre _)
  have hκ0 : (0 : ℝ) ≤ QPConstEx.κT := QPConstEx.κT_pos.le
  have hκ1 : QPConstEx.κT ≤ 1 := by unfold QPConstEx.κT; norm_num
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hκ1
    rwa [Real.rpow_one] at this
  have he1 : QPConstEx.epsOf γ ^ QPConstEx.κT ≤ 1 := Real.rpow_le_one hε0.le hε1 hκ0
  have hγε : |((F₀).P γ).γ| = QPConstEx.epsOf γ ^ (162 : ℕ) := by
    have h1 : ((F₀).P γ).γ = |γ| := QPConstEx.PT_coupling γ
    rw [h1, abs_abs, ← QPConstEx.epsOf_pow γ, ← Real.rpow_natCast]
    norm_num
  have hG := PX.SB.growth_one_ge
  let B : ℝ := (144 * Real.exp 24) ^ 39
  have hB : 0 < B := by unfold B; positivity
  have hB0 : (0 : ℝ) ≤ 16 * B := by positivity
  have hB1 : 16 * B ≤ growth 1 ^ 160 := by
    calc 16 * B ≤ (144 * Real.exp 24) * B := by
           apply mul_le_mul_of_nonneg_right _ hB.le
           linarith [Real.add_one_le_exp (24 : ℝ)]
      _ ≤ (growth 1 ^ 3) * (growth 1 ^ 3) ^ 39 :=
           mul_le_mul QUJetF3.base_le_growth
             (pow_le_pow_left₀ (by positivity) QUJetF3.base_le_growth 39) hB.le (by positivity)
      _ = growth 1 ^ 120 := by ring
      _ ≤ growth 1 ^ 160 := pow_le_pow_right₀ hG (by norm_num)
  obtain ⟨ha, hb⟩ := QUJetF3.arith hε0 hε1 hεe hτ0 hτ1 hG hB0 hB1 hpre
  have hK : PX.SB.K ((F₀).P γ) = 39 := rfl
  refine ⟨hτ0, hε0, he1, ?_, ?_⟩
  · rw [hγε, hK]
    change QPConstEx.epsOf γ ^ 162 * (3 * (1 + 24) / QPConstEx.epsOf γ ^ QPConstEx.κT) * B ≤ 1
    linarith only [ha]
  · rw [hγε, hK]
    push_cast
    change (39 + 1) * (QPConstEx.epsOf γ ^ 162 * B) ≤
      QPConstEx.τT P.densityBound * QPConstEx.epsOf γ ^ QPConstEx.κT / 80
    linarith only [hb]

end QAPrefixBound
