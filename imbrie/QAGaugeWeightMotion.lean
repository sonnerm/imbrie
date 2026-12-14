import imbrie.QAShellEffect
import imbrie.QAShellSmall
import imbrie.QAEncoderWidthStock
import imbrie.QAGaugeGateBudget
import imbrie.QAGaugeWindowFresh
/-! # Paying for the local reference motion and gap read at the seed -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QAShell

namespace QAGauge.Budget
open Triangle

variable {L n : ℕ} {κ : Type} {W ε w C : ℝ} {U : Finset (Fin L)}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {s : Fin L}

def Mild (φ : κ → Fin L → ℝ) : Prop :=
  ∀ c, ∀ s z : Fin L, ∀ n : ℕ, within s z (1417*n) → φ c s ≤ φ c z + (n:ℝ)

theorem mild {Q : Finset ℤ} (hc : 100000 ≤ C) : Mild (QAPair.dist (L := L) (Q := Q) C) := by
  intro c s z n h
  have hc' : 0 < C := by linarith
  have ha := h.abs
  have hb : |(((s.val : ℤ) - (z.val : ℤ) : ℤ) : ℝ)| / C ≤ (n:ℝ) := by
    apply (div_le_iff₀ hc').2
    push_cast at ha ⊢
    linarith only [ha,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n : (0:ℝ) ≤ n),Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (add_le_add le_rfl hb)
  unfold QAPair.dist QFEgNeed.phiDist
  rw [add_comm,← add_div]
  apply div_le_div_of_nonneg_right _ hc'.le
  push_cast
  exact abs_sub_le _ _ _

theorem effect_pay (he : 0 < ε) :
    |w| * ε ^ (157*(n:ℝ)) * effect W ε S φ dv n s = pay W ε 157 S φ dv w n s := by
  unfold effect pay
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : max (max (n:ℝ) (0:ℕ)) (φ c s) = (n:ℝ) + max 0 (φ c s - n) := by
    rw [Nat.cast_zero,max_eq_left (Nat.cast_nonneg _),add_max,add_zero,show (n:ℝ) + (φ c s - n) = φ c s by ring]
  rw [QPS2.env,h,mul_add,Real.rpow_add he]
  ring

theorem flat_effect (hw : 0 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (hφ : Mild φ) (hn : U.Nonempty) (hh : ∀ z ∈ U, within s z (1417*n)) :
    flat W ε 157 S φ dv n U ≤ |stockBound ε n| * effect W ε S φ dv n s := by
  unfold flat effect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_eq_inf' hn (φ c)
  have hm : max 0 (φ c s - (n:ℝ)) ≤ max 0 (QRS4C.sFloor (φ c) U) := by
    rw [QRS4C.sFloor,dite_eq_left hn,hz']
    exact max_le_max le_rfl (sub_le_iff_le_add.2 (hφ c s z n (hh z hz)))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hd c)
  unfold QPS2.env
  rw [Nat.cast_zero,max_self]
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge he hu (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 157)))
    (show 0 ≤ W * |stockBound ε n| by positivity)).trans_eq (by ring)

theorem stock_drop (h : Tiny ε) (hs : ε ≤ QPConstEx.δT) (hn : 1 ≤ n) :
    ε ^ (161 * (n:ℝ)) * (16 * |stockBound ε n|) ≤ ε ^ (157 * (n:ℝ)) := by
  have he := h.pos
  have h₁ : 16 * rawFactor QPConstEx.CresT ≤ ε ^ (-(2:ℝ)) := by
    have h₂ := raw_factor_small he hs
    have h₃ := hs.trans (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small)
    rw [Real.rpow_neg he.le,← one_div,le_div_iff₀ (by positivity),Real.rpow_two]
    linarith only [mul_le_mul_of_nonneg_right h₂ he.le,h₃]
  have h₂ := QPConstEx.CresT_ge_two
  have hr : 0 ≤ stockBound ε n := by unfold stockBound rawFactor; positivity
  rw [abs_of_nonneg hr,stockBound,←mul_assoc (16:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)) ?_
  rw [←Real.rpow_add he,←Real.rpow_add he]
  exact h.power (by linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn])

theorem stock_pay (hw : 0 ≤ W) (h : Tiny ε) (hd : ∀ c, 0 ≤ dv c)
    (hs : ε ≤ QPConstEx.δT) (hn : 1 ≤ n) (Γ : ℝ) (hΓ : Γ = ε ^ (161:ℝ))
    {p : ℝ} (hp : p ≤ 16 * (|stockBound ε n| * effect W ε S φ dv n s)) :
    (|w| * Γ ^ n) * p ≤ pay W ε 157 S φ dv w n s := by
  have he := h.pos
  rw [←effect_pay he,hΓ,←Real.rpow_mul_natCast he.le]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  have hj := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (stock_drop h hs hn)
    (effect_pos (S := S) (φ := φ) (t := n) (s := s) hw he hd)) (abs_nonneg w)
  refine le_trans ?_ (hj.trans_eq (by ring))
  exact le_of_eq (by ring)

theorem layer_pay (hw : 0 ≤ W) (h : Tiny ε) (hd : ∀ c, 0 ≤ dv c)
    (hs : ε ≤ QPConstEx.δT) (hn : 1 ≤ n) (Γ : ℝ) (hΓ : Γ = ε ^ (161:ℝ))
    (hφ : Mild φ) (hne : U.Nonempty) (hh : ∀ z ∈ U, within s z (1417*n))
    {p : ℝ} (hp : p ≤ 16 * flat W ε 157 S φ dv n U) :
    (|w| * Γ ^ n) * p ≤ pay W ε 157 S φ dv w n s :=
  stock_pay hw h hd hs hn Γ hΓ
    (hp.trans (mul_le_mul_of_nonneg_left (flat_effect hw h.pos h.one hd hφ hne hh) (by norm_num)))

theorem gap_pay (hw : 1 ≤ W) (h : Tiny ε) (hd : ∀ c, 0 ≤ dv c)
    (hs : ε ≤ QPConstEx.δT) (hn : 1 ≤ n) (Γ : ℝ) (hΓ : Γ = ε ^ (161:ℝ)) :
    (|w| * Γ ^ n) * localMove S φ dv s n ≤ pay W ε 157 S φ dv w n s := by
  have h0 := zero_le_one.trans hw
  have hd' := stock_effect (n := n) (t := n) (φ := φ) (S := S) (s := s)
    h0 h.pos h.one hd (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  refine stock_pay h0 h hd hs hn Γ hΓ ?_
  exact ((localMove_stock h.pos h.one hw hd).trans hd').trans (le_mul_of_one_le_left
    (mul_nonneg (abs_nonneg _) (effect_pos h0 h.pos hd)) (by norm_num))

end QAGauge.Budget
