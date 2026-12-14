import imbrie.CDTarget
import imbrie.QPConstExFam
import imbrie.QPConstExGeom

/-! # One radius law for all physical readouts

In CDRadius and CDTarget the existential constants come after the law
and the machine. Here we separate the numerical sum from the event bound
and use the fixed price and geometric scale of QPConstEx.
-/

set_option autoImplicit false
noncomputable section
open ImbrieModel QPConstEx ReserveFunction MeasureTheory Real

namespace AstraRadius

/-- The power of the logarithm in the radius estimate. -/
def ζ : ℝ := (Real.logb 2 (13 / 10))⁻¹

theorem two_lt : 2 < ζ := by
  change 2 < (alpha MT.p)⁻¹
  rw [lt_inv_comm₀ (by norm_num) (alpha_pos MT.hp)]
  linarith [QPConstEx.hα]

/-- The numerical part of CDRadius.probability_on_nat. -/
private theorem series (k : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ m : ℕ,
      (∑' j : ℕ, ENNReal.ofReal (((2*(k:ℝ)+1)*C) *
        (1 + ((m/(k+1)+1):ℕ) + (j:ℝ)) * PJTails.T ζ c (((m/(k+1)+1):ℕ)+ (j:ℝ)))) ≤
        ENNReal.ofReal (A * PJTails.T ζ b m) := by
  have hz : 1 < ζ := by linarith [two_lt]
  obtain ⟨c1,D,hc1,hD,hs⟩ := PJTails.tails_sum (z := ζ) (c := c) (a := 1) (b := 0) (k := 1)
    hz hc one_pos le_rfl (by norm_num)
  obtain ⟨c0,E,hc0,hE,he⟩ := PJTails.tails_single (z := ζ) (c := c1)
    (a := 1/(2*((k:ℝ)+1))) (b := 0) (k := 0) hz hc1 (by positivity) le_rfl le_rfl
  refine ⟨(2*(k:ℝ)+1)*C*D*E,c0,by positivity,hc0,?_⟩
  intro m
  let t : ℝ := ((m/(k+1)+1):ℕ)
  let B : ℝ := (2*(k:ℝ)+1)*C
  have hB : 0 < B := by dsimp [B]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsum := hs t ht
  simp only [Real.rpow_one, one_mul, add_zero] at hsum
  have hseries : Summable (fun j : ℕ => B * (1+t+j) * PJTails.T ζ c (t+j)) := by
    simpa only [mul_assoc] using hsum.1.mul_left B
  have hnonneg : ∀ j : ℕ, 0 ≤ B * (1+t+j) * PJTails.T ζ c (t+j) := by
    intro j
    have := PJTails.T_pos ζ c (t+j)
    positivity
  have hrounded : (m:ℝ)/(2*((k:ℝ)+1)) ≤ t := by
    have hh : m < (k+1) * (m/(k+1)+1) := Nat.lt_mul_div_succ m (Nat.succ_pos k)
    have hh' : (m:ℝ) ≤ ((k:ℝ)+1)*t := by
      dsimp [t]
      exact_mod_cast hh.le
    apply (div_le_iff₀ (by positivity)).2
    linarith [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)+1 by positivity) ht]
  have htail : PJTails.T ζ c1 t ≤ E * PJTails.T ζ c0 m := by
    have hh := he m (by positivity)
    simp only [Real.rpow_zero, one_mul, add_zero] at hh
    have hh' : PJTails.T ζ c1 ((m:ℝ)/(2*((k:ℝ)+1))) ≤ E * PJTails.T ζ c0 m := by
      simpa [div_eq_mul_inv, mul_comm] using hh
    exact (PJTails.T_anti (by linarith) hc1.le (by positivity) hrounded).trans hh'
  calc
    _ = ENNReal.ofReal (∑' j : ℕ, B * (1+t+j) * PJTails.T ζ c (t+j)) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg hseries).symm
    _ ≤ ENNReal.ofReal (B * (D * PJTails.T ζ c1 t)) := by
      apply ENNReal.ofReal_le_ofReal
      have := mul_le_mul_of_nonneg_left hsum.2 hB.le
      simpa only [← tsum_mul_left, mul_assoc] using this
    _ ≤ ENNReal.ofReal ((2*(k:ℝ)+1)*C*D*E * PJTails.T ζ c0 m) := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left htail (show 0 ≤ B*D by positivity)
      dsimp [B] at hh ⊢
      simpa only [mul_assoc] using hh

/-- Only the fixed numerical data of the machine enter the constants. -/
def RadiusLaw (A b : ℝ) : Prop :=
  ∀ (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ) (H : CD.MachineReadout MT P R),
    H.lam = lamT → H.K = 216 → ∀ L (i : Fin L) (m : ℕ),
    law P {ω | m < R L i ω} ≤ ENNReal.ofReal (A * exp (-b * log (exp 1 + m) ^ ζ))

theorem uniform_law : ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ RadiusLaw A b := by
  set δ := lamT / 2 - MT.Ecount
  have hδ : 0 < δ := by unfold δ; linarith [lamT_gt]
  set C := 1 / (1 - exp (-δ))
  set c := δ / (MT.Bc * (log (exp 1 + 1) + MT.Cs) ^ ζ)
  have hq : exp (-δ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  have hC : 1 ≤ C := by
    simp only [C]
    rw [le_div_iff₀ (by linarith)]
    linarith [exp_pos (-δ)]
  have hL : 0 < log (exp 1 + 1) + MT.Cs := by
    have : 0 < log (exp 1 + 1) := log_pos (by linarith [exp_pos 1])
    linarith [MT.Cs_nonneg]
  have hc : 0 < c := by
    simp only [c]; exact div_pos hδ (mul_pos MT.Bc_pos (rpow_pos_of_pos hL _))
  have hC' : 0 < C * exp c := by positivity
  obtain ⟨A, b, hA, hb, bound⟩ := series 216 hC' hc
  refine ⟨A, b, hA, hb, ?_⟩
  intro P R H hl hk L i m
  refine le_trans ?_ (bound m)
  refine CD.radius_priced P R (fun l x n => CD.BigEv MT (H.Ev l) x n) 216 hC'.le ?_ ?_ L i m
  · intro l x n
    change law P (CD.BigEv MT (H.Ev l) x n) ≤
      ENNReal.ofReal (C * exp c * exp (-c * log (exp 1 + n) ^ ζ))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
      have : log (exp 1 + ((0 : ℕ) : ℝ)) ^ ζ = 1 := by simp
      rw [this, mul_one, mul_assoc, ← exp_add]
      simp only [add_neg_cancel, exp_zero, mul_one]
      exact hC
    · have t := CD.tail MT QPConstEx.hα (law P) (H.Ev l) H.lam_gt (H.indep l) (H.price l) x
        (R := (n : ℝ)) (by exact_mod_cast hn)
      rw [hl] at t
      refine t.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 1 ≤ exp c := one_le_exp hc.le
      have h2 : 0 ≤ exp (-c * log (exp 1 + n) ^ ζ) := (exp_pos _).le
      have e : -(δ / (MT.Bc * (log (exp 1 + 1) + MT.Cs) ^ ζ)) * log (exp 1 + n) ^ ζ =
          -c * log (exp 1 + n) ^ ζ := by simp only [c]
      rw [e]
      have hC0 : 0 ≤ C := by linarith
      change C * exp (-c * log (exp 1 + n) ^ ζ) ≤ C * exp c * exp (-c * log (exp 1 + n) ^ ζ)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 h1) h2
  · intro l j d ω h
    obtain ⟨n, x, hn, hd, hx, he⟩ := H.readout l j d ω h
    rw [hk] at hd hx
    refine ⟨n, x, hn, ?_, ?_, he⟩
    · exact_mod_cast hd
    · exact_mod_cast hx

end AstraRadius
