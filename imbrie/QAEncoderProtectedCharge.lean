import imbrie.QAEncoderProtectedInverse
import imbrie.QAGaugeGateBudget
import imbrie.QAGaugeGateSlope
import imbrie.QAGaugeWindowFresh

/-! # Paying a rotation on a record that reaches the new guard -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel

namespace QAProtected.Prices

variable {L i j m n : ℕ} {K D : Finset (Fin L)} {s : Fin L}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {ε W u δ g b d w : ℝ} {ρ : ℝ≥0}


theorem guard_slope (hu : 0 ≤ u) (hu' : u ≤ 158) (hD : D.card ≤ 512 * m)
    (hi : PKOutputs.IsInterval D) (hs : s ∈ D) (hh : (K ∩ D).Nonempty)
    (hK : K.card ≤ 216 * m) (hk : PKOutputs.IsInterval K) (z : ℤ) :
    QAGauge.Triangle.FitsSlope u m (fun y => |(((y.val : ℤ) - z : ℤ) : ℝ)| / 1000000) K s := by
  let ψ := fun y : Fin L => |(((y.val : ℤ) - z : ℤ) : ℝ)| / 1000000
  have hn : K.Nonempty := hh.mono Finset.inter_subset_left
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_inf' hn ψ
  obtain ⟨q,hq⟩ := hh
  obtain ⟨hqk,hqd⟩ := Finset.mem_inter.mp hq
  have hv : |((s.val : ℤ) - (t.val : ℤ) : ℤ)| ≤ (728 : ℤ) * m := by
    have h₁ := PX.LR.span_le_card hi hs hqd
    have h₂ := PX.LR.span_le_card hi hqd hs
    have h₃ := PX.LR.span_le_card hk ht hqk
    have h₄ := PX.LR.span_le_card hk hqk ht
    apply abs_le.2
    constructor <;> omega
  have ht' : |(((s.val : ℤ) - (t.val : ℤ) : ℤ) : ℝ)| ≤ 728 * (m : ℝ) := by exact_mod_cast hv
  have hw : ψ s ≤ m + ψ t := by
    unfold ψ
    have hu0 := abs_sub_le (s.val : ℝ) (t.val : ℝ) z
    push_cast at ht' ⊢
    linarith only [hu0,ht',Nat.cast_nonneg m (α := ℝ)]
  change u * max (m : ℝ) (ψ s) ≤ 158 * m + u * max 0 (QRS4C.sFloor ψ K)
  rw [QRS4C.sFloor,dite_eq_left hn,he,mul_max_of_nonneg _ _ hu]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hu (le_max_left ..)))
  refine (mul_le_mul_of_nonneg_left hw hu).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) hu)

theorem paid_once (hε : 0 < ε) (hu : ε ≤ 1) (hW : 0 ≤ W)
    (hd : ∀ c, 0 ≤ dv c) (hb : QAGauge.Triangle.stockFee 32 W ε m ≤ δ)
    (hf : ∀ c ∈ S, QAGauge.Triangle.FitsSlope u m (φ c) K s) :
    512 * (m:ℝ) * (2 * |w| * ((ε ^ (160:ℝ)) ^ m * QAGauge.Triangle.flat W ε u S φ dv m K)) ≤
      QAGauge.pay δ ε u S φ dv w m s := by
  have h0 : 0 ≤ QAGauge.Triangle.flat W ε u S φ dv m K := QAGauge.Triangle.flat_nonneg hW hε hd
  have h1 : 512 * (m:ℝ) * (2 * |w| * ((ε ^ (160:ℝ)) ^ m * QAGauge.Triangle.flat W ε u S φ dv m K)) ≤
      |w| * (366 * (m:ℝ) * (1+4*32) * (ε ^ (160:ℝ)) ^ m * QAGauge.Triangle.flat W ε u S φ dv m K) := by
    have hh : 0 ≤ |w| * (m:ℝ) * (ε ^ (160:ℝ)) ^ m * QAGauge.Triangle.flat W ε u S φ dv m K := by positivity
    linarith only [hh]
  refine h1.trans ?_
  unfold QAGauge.Triangle.flat QAGauge.pay
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have h := QAGauge.Triangle.stockFee_item hε hu (by norm_num) hW hb (hf c hc)
  rw [← mul_assoc,← mul_assoc,mul_assoc |w| _ (QPS2.env _ _ _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg w)) (hd c)).trans_eq ?_
  unfold QPS2.env
  rw [abs_one]
  ring

theorem guard_paid (hε : 0 < ε) (hsm : ε ≤ QPConstEx.δT) (hp : ε ≤ QPConstEx.ePre ρ)
    (hm : QPConstEx.aT (j+1) ≤ m) (hk : K.card ≤ 216 * m + 1) (hW : 0 ≤ W)
    (hg : QPConstEx.τT ρ * ε^(QPConstEx.κBT * (QPConstEx.aT (j+1):ℝ)) / 2 ≤ g)
    (hd : ∀ c, 0 ≤ dv c) (hf : ∀ c ∈ S, QAGauge.Triangle.FitsSlope u m (φ c) D s)
    (hb : b ≤ QAGauge.Triangle.flat W ε u S φ dv (QPConstEx.aT (j+1)) D)
    (hd' : d ≤ 4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside K)) * b / g)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) {a : ℝ} (ha : a ≤ |w| * (QPConstEx.PT ε).Γ ^ m) :
    512 * (m:ℝ) * (2 * a * d) ≤ QAGauge.pay (QAGauge.Triangle.toll j * W) ε u S φ dv w m s := by
  have h4 := hsm.trans (QPConstEx.δT_le_θT.trans (QPConstEx.θT_le_small.trans (by norm_num : _ ≤ (1:ℝ)/4)))
  have hu : ε ≤ 1 := by linarith
  have h := inverse_paid hε hu hp ((QPConstEx.aT_pos _).trans_le hm) hk hm hg hb0 hd'
  have h1 := h.trans (mul_le_mul_of_nonneg_left
    (hb.trans (stock_increase hε hu hW hd hm)) (by positivity))
  have h2 := (QAGauge.Triangle.stockFee_decay hε h4 (by norm_num : (0:ℝ) ≤ 32) hW
    ((QAGauge.Triangle.clock_room _).trans_le hm)).trans (QAGauge.Triangle.toll_reserve hε hsm hW j)
  refine le_trans ?_ (paid_once hε hu hW hd h2 hf)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc, mul_assoc 2 |w|]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact (mul_le_mul_of_nonneg_right ha hd0).trans ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))

end QAProtected.Prices
