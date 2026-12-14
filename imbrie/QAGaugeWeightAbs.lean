import imbrie.QAGaugeWeightSpace
import imbrie.QAGaugeGateReserve

/-! # Absolute comparison from a full collection of envelope coordinates -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal

namespace QAGauge.Budget

variable {κ : Type} {L : ℕ} {V : Finset (Fin L)} {ε W w r : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv d : κ → ℝ}
  {ρ : ℝ≥0} {p n : ℕ}

theorem Spatial.envelope (h : Spatial ε S φ dv)
    (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hε : 0 < ε) (hu : ε ≤ 1)
    (hv : ∀ c, ∃ s ∈ V, d c = φ c s) {a : ℝ}
    (ha : ∀ c, a + d c / 1000 ≤ r * max (max (p:ℝ) 0) (d c)) :
    ∑ c ∈ S, QPS2.env W ε r w p 0 (d c) * dv c ≤
      W * |w| * ε ^ a * (V.card * 2400000000) := by
  have h₁ : ∑ c ∈ S, ε ^ (d c / 1000) * dv c ≤ V.card * 2400000000 := by
    refine le_trans (b := ∑ c ∈ S, ∑ s ∈ V, ε ^ (φ c s / 1000) * dv c) ?_ ?_
    · apply Finset.sum_le_sum
      intro c hc
      obtain ⟨s,hs,he⟩ := hv c
      rw [he]
      exact Finset.single_le_sum (f := fun s => ε ^ (φ c s / 1000) * dv c)
        (fun s _ => mul_nonneg (by positivity) (hd _)) hs
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun s (_ : s ∈ V) => h s).trans (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [QPS2.env,Nat.cast_zero]
  rw [← mul_assoc, mul_assoc (W * |w|) (ε ^ a), ← Real.rpow_add hε]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hu (ha c)) (by positivity)) (hd c)

theorem floor_witness {U : Finset (Fin L)} (φ : κ → Fin L → ℝ)
    (h : U.Nonempty) (hu : U ⊆ V) (c : κ) :
    ∃ s ∈ V, QRS4C.sFloor (φ c) U = φ c s := by
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_inf' h (φ c)
  exact ⟨z,hu hz,by rw [QRS4C.sFloor,dite_eq_left h]; exact he⟩

theorem tiny (hε : 0 < ε) (hp : ε ≤ QPConstEx.ePre ρ) :
    64 * ε ^ (1/200:ℝ) ≤ 1 := by
  have h := (Triangle.small_charge hε hp).trans (QPConstEx.τT_le_one ρ)
  have h₁ : (64:ℝ)^100 ≤ 8 * 2 ^ 651 := by
    rw [show (64:ℝ) = 2^6 by norm_num,← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 6*100 ≤ 651)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₂ : (64 * ε ^ (1/200:ℝ)) ^ (100:ℕ) ≤ 1^100 := by
    rw [mul_pow,one_pow,← Real.rpow_mul_natCast hε.le,
      show (1/200:ℝ)*(100:ℕ) = 1/2 by norm_num]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h₂

theorem spatial_growth (hε : 0 < ε) (hp : ε ≤ QPConstEx.ePre ρ) (hn : 20 ≤ n)
    (hcard : V.card ≤ 10000*n) :
    (V.card:ℝ) * 2400000000 ≤ ε ^ (-(n:ℝ)/200) := by
  have hg : (10000:ℝ) * n * 2400000000 ≤ 64 ^ n := by
    clear hcard
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,show (20:ℝ) ≤ n by exact_mod_cast hn]
  have hv : (V.card:ℝ) ≤ 10000*n := by exact_mod_cast hcard
  refine ((mul_le_mul_of_nonneg_right hv (by norm_num)).trans hg).trans ?_
  have hh := pow_le_one₀ (by positivity) (tiny hε hp) (n := n)
  rw [mul_pow,← Real.rpow_mul_natCast hε.le] at hh
  rw [show -(n:ℝ)/200 = -(1/200 * n) by ring,Real.rpow_neg hε.le,← one_div]
  exact (le_div_iff₀ (by positivity)).2 hh

theorem Spatial.high (h : Spatial ε S φ dv)
    (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hε : 0 < ε) (hu : ε ≤ 1)
    (hp : ε ≤ QPConstEx.ePre ρ) (hn : 20 ≤ n) (hg : p ≤ 2*n)
    (hcard : V.card ≤ 10000*n) (hv : ∀ c, ∃ s ∈ V, d c = φ c s) :
    ∑ c ∈ S, QPS2.env W ε 157 w p 0 (d c) * dv c ≤
      |w| * ε ^ (157 * (p:ℝ)) * W * ε ^ (-(n:ℝ)/100) := by
  refine (h.envelope hW hd hε hu hv (a := 157 * (p:ℝ) - (n:ℝ)/200) ?_).trans ?_
  · intro c
    have h₁ : (p:ℝ) ≤ max (max (p:ℝ) 0) (d c) := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ := le_max_right (max (p:ℝ) 0) (d c)
    linarith only [h₁,h₂,show (p:ℝ) ≤ 2*n by exact_mod_cast hg,Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_left (spatial_growth hε hp hn hcard) (by positivity)).trans ?_
  rw [mul_assoc (W * |w|),← Real.rpow_add hε,
    show 157 * (p:ℝ) - (n:ℝ)/200 + -(n:ℝ)/200 = 157*p + -(n:ℝ)/100 by ring,Real.rpow_add hε]
  exact le_of_eq (by ring)

end QAGauge.Budget
