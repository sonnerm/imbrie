import Mathlib.Analysis.Complex.ExponentialBounds

/-! # QPCICompEps (package CI2, half CI2b): the finite ε choice of CP2-I §9

Round QA (2026-12-07), package **CI2**. Log: `QP_CI2_log.md`. Paper: `CP2_Interaction_Comparison.md`
§9, (27)–(29), in the repository's convention (CI1: the boundary error decays at the rate
`ν ≤ μ − 2S`, with the prefactor `e^{4S}`; the strip width is `β = K_strip a`, `K_strip ∈ ℕ`).

* `tail_exp` ((28), first): `Γ̄ ≤ ε^{(B−1)/2}`, `b ≥ q₋ a`, `(B−1)q₋/2 ≥ κ_B + 4` ⇒
  `Γ̄^b ≤ ε^{(κ_B+4)a}`.
* `strip_exp` ((28), second, repository form): `4(κ_B+4) log(1/ε) ≤ ν K_strip`, `K_strip ≥ 2` ⇒
  `e^{−ν ⌊K_strip a/2⌋} ≤ ε^{(κ_B+4)a}`.
* `budget` ((29) and the line after it): with `|J| ≤ C_cmp a`, `ε ≤ e^{−1}` and
  `4 C_err ε^4 ≤ 1`, `C_err = C_rem C_cmp + 128 e^{4S}(K_strip+1)`:
  `2(‖R‖ + ‖E_∂‖) ≤ ε^{κ_B a}/2`. -/

set_option autoImplicit false

noncomputable section

namespace QPCI

/-- `a ε^{4a} ≤ ε^4` for `a ≥ 1`, `0 < ε ≤ e^{−1}` (CP2 §9, after (29)). -/
theorem a_pow_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ Real.exp (-1)) {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) * ε ^ ((4 : ℝ) * a) ≤ ε ^ (4 : ℝ) := by
  have hε1 : ε ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    rw [e] at h1
    calc ε ≤ 1 / Real.exp 1 := h1
      _ ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith only [this]
  set t : ℝ := ε ^ (4 : ℝ) with ht
  have t0 : 0 ≤ t := (Real.rpow_pos_of_pos h0 _).le
  have t1 : t ≤ 1 / 2 := by
    rw [ht]
    calc ε ^ (4 : ℝ) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 (by linarith only [hε1]) (by norm_num)
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; exact hε1
  have e : ε ^ ((4 : ℝ) * a) = t ^ a := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  rw [e]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]
  have hm : ((m + 1 : ℕ) : ℝ) ≤ 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m)
    exact_mod_cast this
  have hp : t ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ t0 t1 m
  have h2 : ((m + 1 : ℕ) : ℝ) * t ^ m ≤ 1 := by
    calc ((m + 1 : ℕ) : ℝ) * t ^ m ≤ 2 ^ m * (1 / 2) ^ m :=
          mul_le_mul hm hp (pow_nonneg t0 m) (pow_nonneg (by norm_num) m)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc ((m + 1 : ℕ) : ℝ) * (t ^ m * t) = (((m + 1 : ℕ) : ℝ) * t ^ m) * t := by ring
    _ ≤ 1 * t := mul_le_mul_of_nonneg_right h2 t0
    _ = t := one_mul t

/-- **(28), first inequality, as used**: `Γ̄^b ≤ ε^{(κ_B+4)a}`. -/
theorem tail_exp {ε Gbar B qm κB : ℝ} {a b : ℕ} (h0 : 0 < ε) (h1 : ε < 1) (hG0 : 0 ≤ Gbar)
    (hG : Gbar ≤ ε ^ ((B - 1) / 2)) (hB : 1 ≤ B) (hb : qm * a ≤ b)
    (h28 : κB + 4 ≤ (B - 1) * qm / 2) (ha : 0 ≤ (a : ℝ)) :
    Gbar ^ b ≤ ε ^ ((κB + 4) * a) := by
  calc Gbar ^ b ≤ (ε ^ ((B - 1) / 2)) ^ b := pow_le_pow_left₀ hG0 hG b
    _ = ε ^ ((B - 1) / 2 * b) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    _ ≤ ε ^ ((κB + 4) * a) := by
        apply Real.rpow_le_rpow_of_exponent_ge h0 h1.le
        have hB' : 0 ≤ (B - 1) / 2 := by linarith only [hB]
        calc (κB + 4) * a ≤ (B - 1) * qm / 2 * a := mul_le_mul_of_nonneg_right h28 ha
          _ = (B - 1) / 2 * (qm * a) := by ring
          _ ≤ (B - 1) / 2 * b := mul_le_mul_of_nonneg_left hb hB'

/-- **(28), second inequality, repository form**: `e^{−ν⌊K_strip a/2⌋} ≤ ε^{(κ_B+4)a}`. -/
theorem strip_exp {ε ν κB : ℝ} {Ks a : ℕ} (h0 : 0 < ε) (h1 : ε < 1) (hK : 2 ≤ Ks) (ha : 1 ≤ a)
    (hν : 0 ≤ ν)
    (h28 : 4 * (κB + 4) * Real.log (1 / ε) ≤ ν * Ks) :
    Real.exp (-ν * (((Ks * a) / 2 : ℕ) : ℝ)) ≤ ε ^ ((κB + 4) * a) := by
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith only [h1])
  have hfl : (Ks : ℝ) * a ≤ 4 * (((Ks * a) / 2 : ℕ) : ℝ) := by
    have : Ks * a ≤ 4 * ((Ks * a) / 2) := by
      have : 2 ≤ Ks * a := le_trans hK (Nat.le_mul_of_pos_right Ks ha)
      omega
    exact_mod_cast this
  rw [Real.rpow_def_of_pos h0]
  apply Real.exp_le_exp.mpr
  have e : Real.log ε = - Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [e]
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hmain : (κB + 4) * a * Real.log (1 / ε) ≤ ν * (((Ks * a) / 2 : ℕ) : ℝ) := by
    have s1 : 4 * ((κB + 4) * a * Real.log (1 / ε)) ≤ ν * Ks * a := by
      have := mul_le_mul_of_nonneg_right h28 ha'
      linarith only [this]
    have s2 : ν * Ks * a ≤ ν * (4 * (((Ks * a) / 2 : ℕ) : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfl hν
    linarith only [s1, s2]
  have hcomm : -Real.log (1 / ε) * ((κB + 4) * a) = -((κB + 4) * a * Real.log (1 / ε)) := by ring
  linarith only [hmain, hcomm]

/-- **The budget (29)**: `2(η_t + η_b) ≤ ε^{κ_B a}/2` for the tail `η_t ≤ C_rem|J|ε^{(κ_B+4)a}` and
the boundary error `η_b ≤ 128(K_strip a + 1)e^{4S}ε^{(κ_B+4)a}`. -/
theorem budget {ε κB Crem Ccmp S Jlen ηt ηb : ℝ} {Ks a : ℕ} (h0 : 0 < ε)
    (h1 : ε ≤ Real.exp (-1)) (ha : 1 ≤ a) (hCrem : 0 ≤ Crem) (hCcmp : 0 ≤ Ccmp)
    (hJ : Jlen ≤ Ccmp * a)
    (ht : ηt ≤ Crem * Jlen * ε ^ ((κB + 4) * a))
    (hb : ηb ≤ 128 * ((Ks * a : ℕ) + 1) * Real.exp (4 * S) * ε ^ ((κB + 4) * a))
    (h29 : 4 * (Crem * Ccmp + 128 * Real.exp (4 * S) * (Ks + 1)) * ε ^ (4 : ℝ) ≤ 1) :
    2 * (ηt + ηb) ≤ ε ^ (κB * a) / 2 := by
  set p := ε ^ ((κB + 4) * a) with hp
  have p0 : 0 ≤ p := (Real.rpow_pos_of_pos h0 _).le
  have q0 : 0 ≤ ε ^ (κB * a) := (Real.rpow_pos_of_pos h0 _).le
  have hsplit : p = ε ^ (κB * a) * ε ^ ((4 : ℝ) * a) := by
    rw [hp, ← Real.rpow_add h0]; ring_nf
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set Cerr := Crem * Ccmp + 128 * Real.exp (4 * S) * (Ks + 1) with hC
  have hE : 0 ≤ Real.exp (4 * S) := (Real.exp_pos _).le
  have s1 : ηt + ηb ≤ Cerr * a * p := by
    have e1 : Crem * Jlen * p ≤ Crem * Ccmp * a * p := by
      have h1' := mul_le_mul_of_nonneg_left hJ hCrem
      have h2' := mul_le_mul_of_nonneg_right h1' p0
      have e1a : Crem * (Ccmp * a) * p = Crem * Ccmp * a * p := by ring
      linarith only [h2', e1a]
    have e2 : 128 * (((Ks * a : ℕ) : ℝ) + 1) * Real.exp (4 * S) * p ≤
        128 * Real.exp (4 * S) * (Ks + 1) * a * p := by
      have hka : ((Ks * a : ℕ) : ℝ) + 1 ≤ ((Ks : ℝ) + 1) * a := by push_cast; linarith only [ha']
      have h128 : (0 : ℝ) ≤ 128 * Real.exp (4 * S) := mul_nonneg (by norm_num) hE
      have h1' := mul_le_mul_of_nonneg_left hka h128
      have h2' := mul_le_mul_of_nonneg_right h1' p0
      have e2a : 128 * (((Ks * a : ℕ) : ℝ) + 1) * Real.exp (4 * S) * p =
          128 * Real.exp (4 * S) * (((Ks * a : ℕ) : ℝ) + 1) * p := by ring
      have e2b : 128 * Real.exp (4 * S) * (((Ks : ℝ) + 1) * a) * p =
          128 * Real.exp (4 * S) * (Ks + 1) * a * p := by ring
      linarith only [h2', e2a, e2b]
    rw [hC]; linarith only [ht, hb, e1, e2]
  have s2 : (a : ℝ) * ε ^ ((4 : ℝ) * a) ≤ ε ^ (4 : ℝ) := a_pow_le h0 h1 ha
  have hC0 : 0 ≤ Cerr := by
    rw [hC]
    exact add_nonneg (mul_nonneg hCrem hCcmp)
      (mul_nonneg (mul_nonneg (by norm_num) hE) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  have s3 : Cerr * a * p ≤ Cerr * ε ^ (4 : ℝ) * ε ^ (κB * a) := by
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left s2 (mul_nonneg hC0 q0)
    calc Cerr * a * (ε ^ (κB * a) * ε ^ ((4 : ℝ) * a))
        = Cerr * ε ^ (κB * a) * ((a : ℝ) * ε ^ ((4 : ℝ) * a)) := by ring
      _ ≤ Cerr * ε ^ (κB * a) * ε ^ (4 : ℝ) := hmul
      _ = Cerr * ε ^ (4 : ℝ) * ε ^ (κB * a) := by ring
  have s4 : Cerr * ε ^ (4 : ℝ) ≤ 1 / 4 := by linarith only [h29]
  have s5 : Cerr * ε ^ (4 : ℝ) * ε ^ (κB * a) ≤ 1 / 4 * ε ^ (κB * a) :=
    mul_le_mul_of_nonneg_right s4 q0
  linarith only [s1, s3, s5]

end QPCI
