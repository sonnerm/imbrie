import imbrie.PRCodeCount
import imbrie.ReserveFunction
import Mathlib.Analysis.PSeries

/-! # PR: the potential for `card_codes_le`

With `ρ ∈ (0,1)` (the text uses `ρ = 2α`, `α = log₂ p`, and needs `2α < 1`, line 2751) and
per-node prices `exp (C (1 + min(u,v)^ρ))`, the potential
`Φ W = κ λ^W exp(-D W^ρ) / W²` satisfies the hypotheses of `card_codes_le`, and the codes of
weight `W` number at most `exp (E W)`.
-/

noncomputable section

namespace PR

open Finset Real

/-- `∑_{0<a<W} 1/(a²(W-a)²) ≤ 8/W²`. -/
theorem sum_inv_sq_split (W : ℕ) :
    ∑ a ∈ Ioo 0 W, ((a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2)⁻¹ ≤ 8 / (W : ℝ) ^ 2 := by
  have hterm : ∀ a ∈ Ioo 0 W, ((a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2)⁻¹ ≤
      (2 / (W : ℝ) ^ 2) * (((a : ℝ) ^ 2)⁻¹ + (((W - a : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ioo.1 ha
    have hx : (0 : ℝ) < a := by exact_mod_cast h1
    have hy : (0 : ℝ) < ((W - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2
    have hW : (W : ℝ) = a + ((W - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2.le]; ring
    generalize ((W - a : ℕ) : ℝ) = y at hy hW ⊢
    generalize (a : ℝ) = x at hx hW ⊢
    rw [hW, ← sub_nonneg]
    have key : 2 / (x + y) ^ 2 * ((x ^ 2)⁻¹ + (y ^ 2)⁻¹) - (x ^ 2 * y ^ 2)⁻¹ =
        (x - y) ^ 2 / ((x + y) ^ 2 * x ^ 2 * y ^ 2) := by
      field_simp; ring
    rw [key]; positivity
  have hrefl : ∑ a ∈ Ioo 0 W, (((W - a : ℕ) : ℝ) ^ 2)⁻¹ = ∑ a ∈ Ioo 0 W, ((a : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_nbij' (fun a => W - a) (fun a => W - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_Ioo] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioo] at ha ⊢; omega
    · intro a ha; simp only [mem_Ioo] at ha; omega
    · intro a ha; simp only [mem_Ioo] at ha; omega
    · intro a ha; rfl
  have hs : ∑ a ∈ Ioo 0 W, ((a : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 W
    simpa using this
  calc _ ≤ ∑ a ∈ Ioo 0 W, (2 / (W : ℝ) ^ 2) * (((a : ℝ) ^ 2)⁻¹ + (((W - a : ℕ) : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (2 / (W : ℝ) ^ 2) * (∑ a ∈ Ioo 0 W, ((a : ℝ) ^ 2)⁻¹ + ∑ a ∈ Ioo 0 W, (((W - a : ℕ) : ℝ) ^ 2)⁻¹) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 / (W : ℝ) ^ 2) * (2 + 2) := by
        rw [hrefl]
        gcongr
    _ = 8 / (W : ℝ) ^ 2 := by ring

/-- `G W = κ λ^W exp(-D W^ρ)`, with `κ = e^{-C}/32`, `λ = e^{C+D+2}·128·e^C`. -/
def Gf (C D ρ : ℝ) (W : ℕ) : ℝ :=
  exp (-C) / 32 * (exp (C + D + 2) * 128 * exp C) ^ W * exp (-D * (W : ℝ) ^ ρ)

/-- The potential `Φ W = G W / W²`. -/
def Phi (C D ρ : ℝ) (W : ℕ) : ℝ := Gf C D ρ W / (W : ℝ) ^ 2

lemma Gf_nonneg (C D ρ : ℝ) (W : ℕ) : 0 ≤ Gf C D ρ W := by
  unfold Gf; positivity

lemma Phi_nonneg (C D ρ : ℝ) (W : ℕ) : 0 ≤ Phi C D ρ W := by
  unfold Phi; have := Gf_nonneg C D ρ W; positivity

lemma lam_eq (C D : ℝ) :
    exp (C + D + 2) * 128 * exp C = exp (2 * C + D + 2 + log 128) := by
  rw [show (2 * C + D + 2 + log 128) = (C + D + 2) + log 128 + C by ring]
  simp only [exp_add, exp_log (by norm_num : (0 : ℝ) < 128)]

lemma Gf_ge {C D ρ : ℝ} (hC : 0 ≤ C) {W : ℕ} (hW : 1 ≤ W) :
    4 * exp ((C + D + 2) * W) * exp (-D * (W : ℝ) ^ ρ) ≤ Gf C D ρ W := by
  unfold Gf
  have h1 : (1 : ℝ) ≤ 128 * exp C := by
    have := Real.one_le_exp hC; linarith
  have h2 : 128 * exp C ≤ (128 * exp C) ^ W := le_self_pow₀ h1 (by omega)
  have h3 : exp (C + D + 2) ^ W = exp ((C + D + 2) * W) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hk : exp (-C) / 32 * (128 * exp C) = 4 := by
    rw [Real.exp_neg]; field_simp; norm_num
  calc 4 * exp ((C + D + 2) * W) * exp (-D * (W : ℝ) ^ ρ)
      = (exp (-C) / 32 * (128 * exp C)) * exp ((C + D + 2) * W) * exp (-D * (W : ℝ) ^ ρ) := by
        rw [hk]
    _ ≤ (exp (-C) / 32 * (128 * exp C) ^ W) * exp ((C + D + 2) * W) * exp (-D * (W : ℝ) ^ ρ) := by
        gcongr
    _ = _ := by
        have : (exp (C + D + 2) * 128 * exp C) ^ W = exp ((C + D + 2) * W) * (128 * exp C) ^ W := by
          rw [mul_assoc, mul_pow, h3]
        rw [this]; ring

lemma Phi_leaf {C D ρ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hρ : ρ ≤ 1) {W : ℕ} (hW : 1 ≤ W) :
    exp (C * W) ≤ Phi C D ρ W / 4 := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hG := Gf_ge (ρ := ρ) (D := D) hC hW
  have hrp : (W : ℝ) ^ ρ ≤ W := by
    have := Real.rpow_le_rpow_of_exponent_le hw hρ
    simpa using this
  have hexp : exp (-D * (W : ℝ)) ≤ exp (-D * (W : ℝ) ^ ρ) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hrp hD
    linarith
  have hsq : (W : ℝ) ^ 2 ≤ exp (2 * W) := by
    have h := Real.add_one_le_exp (W : ℝ)
    have h0 : (0 : ℝ) ≤ W := by linarith
    calc (W : ℝ) ^ 2 ≤ exp (W : ℝ) ^ 2 := by gcongr; linarith
      _ = exp (2 * W) := by rw [← Real.exp_nat_mul]; norm_num
  have hpos : (0 : ℝ) < (W : ℝ) ^ 2 := by positivity
  unfold Phi
  rw [div_div, le_div_iff₀ (by positivity)]
  calc exp (C * W) * ((W : ℝ) ^ 2 * 4)
      ≤ exp (C * W) * exp (2 * W) * 4 := by
        rw [← mul_assoc]
        gcongr
    _ = 4 * exp ((C + D + 2) * W) * exp (-D * (W : ℝ)) := by
        rw [← Real.exp_add, mul_comm _ (4 : ℝ), mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ 4 * exp ((C + D + 2) * W) * exp (-D * (W : ℝ) ^ ρ) := by gcongr
    _ ≤ Gf C D ρ W := hG

lemma Gf_prod {C D ρ : ℝ} (hD : 0 ≤ D) (hDC : D * (2 - (2 : ℝ) ^ ρ) = C)
    (h0 : 0 < ρ) (h1 : ρ < 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    exp (C * (1 + ((min a b : ℕ) : ℝ) ^ ρ)) * Gf C D ρ a * Gf C D ρ b ≤
      Gf C D ρ (a + b) / 32 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk : C * (1 + ((min a b : ℕ) : ℝ) ^ ρ) + -D * (a : ℝ) ^ ρ + -D * (b : ℝ) ^ ρ ≤
      C + -D * ((a : ℝ) + b) ^ ρ := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      have hab : (a : ℝ) ≤ b := by exact_mod_cast h
      have := ImbrieModel.ReserveFunction.rpow_step h0 h1 ha' hab
      rw [add_comm (b : ℝ)] at this
      have := mul_le_mul_of_nonneg_left this hD
      rw [← mul_assoc, hDC] at this
      linarith
    · rw [min_eq_right h]
      have hab : (b : ℝ) ≤ a := by exact_mod_cast h
      have := ImbrieModel.ReserveFunction.rpow_step h0 h1 hb' hab
      have := mul_le_mul_of_nonneg_left this hD
      rw [← mul_assoc, hDC] at this
      linarith
  have hexp := Real.exp_le_exp.2 hk
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at hexp
  unfold Gf
  simp only [Nat.cast_add]
  rw [pow_add]
  have hκ : exp (-C) / 32 * exp C = 1 / 32 := by
    rw [Real.exp_neg]; field_simp
  set lam := exp (C + D + 2) * 128 * exp C
  set κ := exp (-C) / 32
  have hlam : 0 ≤ lam ^ a * lam ^ b := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  calc exp (C * (1 + ((min a b : ℕ) : ℝ) ^ ρ)) * (κ * lam ^ a * exp (-D * (a : ℝ) ^ ρ)) *
        (κ * lam ^ b * exp (-D * (b : ℝ) ^ ρ))
      = (κ * κ * (lam ^ a * lam ^ b)) *
        (exp (C * (1 + ((min a b : ℕ) : ℝ) ^ ρ)) * exp (-D * (a : ℝ) ^ ρ) *
          exp (-D * (b : ℝ) ^ ρ)) := by ring
    _ ≤ (κ * κ * (lam ^ a * lam ^ b)) * (exp C * exp (-D * ((a : ℝ) + b) ^ ρ)) := by
        gcongr
    _ = (κ * exp C) * κ * (lam ^ a * lam ^ b) * exp (-D * ((a : ℝ) + b) ^ ρ) := by ring
    _ = _ := by rw [hκ]; ring

/-- Codes of weight `W` number at most `exp (E W)`, for prices of the stated form. -/
theorem codes_exp_bound (β : Bounds) {ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hKmono : Monotone β.Ks) (hBbmono : Monotone β.Bb)
    (hleaf : ∀ W, 1 ≤ W → (β.Lb W : ℝ) ≤ exp (C * W))
    (hnode : ∀ a b, 1 ≤ a → 1 ≤ b →
      (2 * (β.Pb a b : ℝ) + 1) * (2 * (β.Bb (min a b) : ℝ) + 1) ^ (β.Ks (min a b) + 1) ≤
        exp (C * (1 + ((min a b : ℕ) : ℝ) ^ ρ)))
    (hbirth : ∀ W, 1 ≤ W → (2 * (β.Bb W : ℝ) + 1) ^ (β.Ks W + 1) ≤ exp (C * W)) :
    ∀ W s, ((codes β W s).card : ℝ) ≤
      exp ((3 * C + C / (2 - (2 : ℝ) ^ ρ) + 2 + log 128) * W) := by
  have hpos : 0 < 2 - (2 : ℝ) ^ ρ := by linarith [ImbrieModel.ReserveFunction.two_rpow_lt_two hρ1]
  set D := C / (2 - (2 : ℝ) ^ ρ) with hDdef
  have hD : 0 ≤ D := div_nonneg hC hpos.le
  have hDC : D * (2 - (2 : ℝ) ^ ρ) = C := by rw [hDdef]; field_simp
  have hcard := card_codes_le β (Phi C D ρ) (fun W => 2 * (β.Bb W : ℝ) + 1)
    (Phi_nonneg C D ρ)
    (fun W => by have : (0 : ℝ) ≤ β.Bb W := Nat.cast_nonneg _; linarith)
    (fun a b h => by
      have : (β.Bb a : ℝ) ≤ β.Bb b := by exact_mod_cast hBbmono h
      show 2 * (β.Bb a : ℝ) + 1 ≤ 2 * (β.Bb b : ℝ) + 1
      linarith)
    hKmono (fun W => by simp)
    (fun W hW => by
      have := hleaf W hW
      have h2 := Phi_leaf (ρ := ρ) hC hD hρ1.le hW
      linarith)
    (fun W => by
      calc _ ≤ ∑ a ∈ Ioo 0 W, (Gf C D ρ W / 32) * ((a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro a ha
            obtain ⟨h1, h2⟩ := mem_Ioo.1 ha
            have h1' : 1 ≤ a := h1
            have h2' : 1 ≤ W - a := by omega
            have hn := hnode a (W - a) h1' h2'
            have hg := Gf_prod (ρ := ρ) hD hDC hρ0 hρ1 h1' h2'
            rw [Nat.add_sub_cancel' h2.le] at hg
            have hx : 0 ≤ (2 * (β.Pb a (W - a) : ℝ) + 1) *
                (2 * (β.Bb (min a (W - a)) : ℝ) + 1) ^ (β.Ks (min a (W - a)) + 1) := by positivity
            have hsq : (0 : ℝ) < (a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2 := by
              have : (0 : ℝ) < a := by exact_mod_cast h1'
              have : (0 : ℝ) < ((W - a : ℕ) : ℝ) := by exact_mod_cast h2'
              positivity
            have hGa := Gf_nonneg C D ρ a
            have hGb := Gf_nonneg C D ρ (W - a)
            unfold Phi
            rw [← div_eq_mul_inv, le_div_iff₀ hsq]
            calc (2 * (β.Pb a (W - a) : ℝ) + 1) * (Gf C D ρ a / (a : ℝ) ^ 2) *
                  (Gf C D ρ (W - a) / ((W - a : ℕ) : ℝ) ^ 2) *
                  (2 * (β.Bb (min a (W - a)) : ℝ) + 1) ^ (β.Ks (min a (W - a)) + 1) *
                  ((a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2)
                = ((2 * (β.Pb a (W - a) : ℝ) + 1) *
                  (2 * (β.Bb (min a (W - a)) : ℝ) + 1) ^ (β.Ks (min a (W - a)) + 1)) *
                  Gf C D ρ a * Gf C D ρ (W - a) := by
                  have : (a : ℝ) ≠ 0 := by
                    have : (0 : ℝ) < a := by exact_mod_cast h1'
                    exact this.ne'
                  have : ((W - a : ℕ) : ℝ) ≠ 0 := by
                    have : (0 : ℝ) < ((W - a : ℕ) : ℝ) := by exact_mod_cast h2'
                    exact this.ne'
                  field_simp
              _ ≤ exp (C * (1 + ((min a (W - a) : ℕ) : ℝ) ^ ρ)) * Gf C D ρ a *
                    Gf C D ρ (W - a) := by gcongr
              _ ≤ _ := hg
        _ = (Gf C D ρ W / 32) * ∑ a ∈ Ioo 0 W, ((a : ℝ) ^ 2 * ((W - a : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ (Gf C D ρ W / 32) * (8 / (W : ℝ) ^ 2) := by
            have := Gf_nonneg C D ρ W
            gcongr
            exact sum_inv_sq_split W
        _ = Phi C D ρ W / 4 := by unfold Phi; ring)
  intro W s
  have hc := hcard W s
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · have : Phi C D ρ 0 = 0 := by simp [Phi]
    rw [this, zero_mul] at hc
    exact hc.trans (by simp)
  · have hW1 : 1 ≤ W := hW
    have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW1
    have hΨ1 : (1 : ℝ) ≤ 2 * (β.Bb W : ℝ) + 1 := by
      have : (0 : ℝ) ≤ β.Bb W := Nat.cast_nonneg _; linarith
    have h1 : (2 * (β.Bb W : ℝ) + 1) ^ (min s (β.Ks W + 1)) ≤ exp (C * W) :=
      (pow_le_pow_right₀ hΨ1 (min_le_right _ _)).trans (hbirth W hW1)
    have hPhi : Phi C D ρ W ≤ exp ((2 * C + D + 2 + log 128) * W) := by
      unfold Phi Gf
      rw [lam_eq, ← Real.exp_nat_mul]
      have hk : exp (-C) / 32 ≤ 1 := by
        have : exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        linarith
      have he : exp (-D * (W : ℝ) ^ ρ) ≤ 1 := by
        apply Real.exp_le_one_iff.2
        have : 0 ≤ D * (W : ℝ) ^ ρ := by positivity
        linarith
      have hsq : (1 : ℝ) ≤ (W : ℝ) ^ 2 := one_le_pow₀ hw
      have hL : exp (↑W * (2 * C + D + 2 + log 128)) = exp ((2 * C + D + 2 + log 128) * W) := by
        rw [mul_comm]
      rw [hL]
      have hp := Real.exp_pos ((2 * C + D + 2 + log 128) * W)
      rw [div_le_iff₀ (by positivity)]
      calc exp (-C) / 32 * exp ((2 * C + D + 2 + log 128) * W) * exp (-D * (W : ℝ) ^ ρ)
          ≤ 1 * exp ((2 * C + D + 2 + log 128) * W) * 1 := by gcongr
        _ ≤ _ := by simpa using le_mul_of_one_le_right hp.le hsq
    calc ((codes β W s).card : ℝ) ≤ _ := hc
      _ ≤ exp ((2 * C + D + 2 + log 128) * W) * exp (C * W) := by
          gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end PR
