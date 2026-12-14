import imbrie.PJTails
import imbrie.AJTarget

noncomputable section

namespace ImbrieModel.CD

open MeasureTheory

/-- Outer-measure union bound for a radius detected by a tagged nearby anchor. -/
theorem radius_union (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ)
    (Big : ℕ → ℤ → ℕ → Set Disorder) (k : ℕ)
    (readout : ∀ L (i : Fin L) m ω, m < R L i ω →
      ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ m < k*n ∧
        |x - (i.val : ℤ)| ≤ (k*n : ℕ) ∧ ω ∈ Big L x n)
    (L : ℕ) (i : Fin L) (m : ℕ) :
    law P {ω | m < R L i ω} ≤
      ∑' j : ℕ, ∑ x ∈ Finset.Icc ((i.val : ℤ) - (k*((m/(k+1)+1)+j) : ℕ))
        ((i.val : ℤ) + (k*((m/(k+1)+1)+j) : ℕ)), law P (Big L x ((m/(k+1)+1)+j)) := by
  let t := m / (k+1) + 1
  have cover : {ω | m < R L i ω} ⊆
      ⋃ j : ℕ, ⋃ x ∈ Finset.Icc ((i.val : ℤ) - (k*(t+j) : ℕ))
        ((i.val : ℤ) + (k*(t+j) : ℕ)), Big L x (t+j) := by
    intro ω hω
    obtain ⟨n,x,hn,hm,hx,hbig⟩ := readout L i m ω hω
    have ht : t ≤ n := by
      dsimp [t]
      have hh : m < (k+1)*n := by nlinarith
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Nat.mul_comm] using hh))
    refine Set.mem_iUnion.mpr ⟨n-t, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
    · apply Finset.mem_Icc.mpr
      have := (abs_le.mp hx)
      simp only [Nat.add_sub_of_le ht]
      omega
    · simpa [Nat.add_sub_of_le ht] using hbig
  exact (measure_mono cover).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun j => measure_biUnion_finset_le _ _))


/-- Count the integer anchors and insert the uniform operational price. -/
theorem radius_priced (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ)
    (Big : ℕ → ℤ → ℕ → Set Disorder) (k : ℕ) {C c ζ : ℝ}
    (hC : 0 ≤ C) (price : ∀ L x n, law P (Big L x n) ≤
      ENNReal.ofReal (C * PJTails.T ζ c n))
    (readout : ∀ L (i : Fin L) m ω, m < R L i ω →
      ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ m < k*n ∧
        |x - (i.val : ℤ)| ≤ (k*n : ℕ) ∧ ω ∈ Big L x n)
    (L : ℕ) (i : Fin L) (m : ℕ) :
    law P {ω | m < R L i ω} ≤
      ∑' j : ℕ, ENNReal.ofReal (((2*(k:ℝ)+1)*C) *
        (1 + ((m/(k+1)+1):ℕ) + (j:ℝ)) * PJTails.T ζ c (((m/(k+1)+1):ℕ)+ (j:ℝ))) := by
  refine (radius_union P R Big k readout L i m).trans (ENNReal.tsum_le_tsum fun j => ?_)
  let n := (m/(k+1)+1)+j
  let S := Finset.Icc ((i.val : ℤ) - (k*n : ℕ)) ((i.val : ℤ) + (k*n : ℕ))
  have hc : S.card = 2*k*n+1 := by
    dsimp [S]
    rw [Int.card_Icc]
    have he : ((i.val : ℤ) + (k*n : ℕ) + 1 - ((i.val : ℤ) - (k*n : ℕ))) =
        ((2*k*n+1 : ℕ) : ℤ) := by push_cast; ring
    push_cast at he
    rw [he]
    norm_cast
  have hn : 0 ≤ C * PJTails.T ζ c n := mul_nonneg hC (PJTails.T_pos _ _ _).le
  calc
    _ ≤ ∑ _x ∈ S, ENNReal.ofReal (C * PJTails.T ζ c n) :=
      Finset.sum_le_sum (fun x _ => price L x n)
    _ = ENNReal.ofReal ((S.card : ℝ) * (C * PJTails.T ζ c n)) := by
      rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ S.card by positivity)]
      simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hc]
      push_cast
      dsimp [n] at hn ⊢
      push_cast at hn ⊢
      have hb : 2 * (k:ℝ) * (((m/(k+1)+1):ℕ) + (j:ℝ)) + 1 ≤
          (2*(k:ℝ)+1)*(1 + ((m/(k+1)+1):ℕ) + (j:ℝ)) := by
        have hk : (0:ℝ) ≤ k := by positivity
        have ht : (0:ℝ) ≤ ((m/(k+1)+1):ℕ) := by positivity
        have hj : (0:ℝ) ≤ j := by positivity
        nlinarith
      have hh := mul_le_mul_of_nonneg_right hb hn
      nlinarith



/-- Uniform logarithmic radius tail from the operational tail and geometric readout. -/
theorem probability_on_nat (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ)
    (Big : ℕ → ℤ → ℕ → Set Disorder) (k : ℕ) {C c ζ γ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hz : 1 < ζ)
    (price : ∀ L x n, law P (Big L x n) ≤
      ENNReal.ofReal (C * PJTails.T ζ c n))
    (readout : ∀ L (i : Fin L) m ω, m < R L i ω →
      ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ m < k*n ∧
        |x - (i.val : ℤ)| ≤ (k*n : ℕ) ∧ ω ∈ Big L x n) :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      AJTarget.ProbabilityOn (fun _ L i m => {ω | R L i ω ≤ m}) P γ ζ C₀ c₀ := by
  obtain ⟨c1,D,hc1,hD,hs⟩ := PJTails.tails_sum (z := ζ) (c := c) (a := 1) (b := 0) (k := 1)
    hz hc one_pos le_rfl (by norm_num)
  obtain ⟨c0,E,hc0,hE,he⟩ := PJTails.tails_single (z := ζ) (c := c1)
    (a := 1/(2*((k:ℝ)+1))) (b := 0) (k := 0) hz hc1 (by positivity) le_rfl le_rfl
  refine ⟨(2*(k:ℝ)+1)*C*D*E,c0,by positivity,hc0,?_⟩
  intro L i m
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
    have hh : m < (k+1) * (m/(k+1)+1) := by
      have hmod := Nat.mod_lt m (show 0 < k+1 by omega)
      have hdiv := Nat.mod_add_div m (k+1)
      nlinarith
    have hh' : (m:ℝ) ≤ ((k:ℝ)+1)*t := by
      dsimp [t]
      exact_mod_cast hh.le
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (k:ℝ)+1 by positivity) ht]
  have htail : PJTails.T ζ c1 t ≤ E * PJTails.T ζ c0 m := by
    have hh := he m (by positivity)
    simp only [Real.rpow_zero, one_mul, add_zero] at hh
    have hh' : PJTails.T ζ c1 ((m:ℝ)/(2*((k:ℝ)+1))) ≤ E * PJTails.T ζ c0 m := by
      simpa [div_eq_mul_inv, mul_comm] using hh
    exact (PJTails.T_anti (by linarith) hc1.le (by positivity) hrounded).trans hh'
  have hp := radius_priced P R Big k hC.le price readout L i m
  change law P {ω | m < R L i ω} ≤ _ at hp
  simp only [Set.compl_ofPred, not_le]
  change law P {ω | m < R L i ω} ≤ _
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (B * (1+t+j) * PJTails.T ζ c (t+j)) := hp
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
      nlinarith


/-- The paper's real-valued geometric constant may be rounded up once, uniformly
in volume, site, radius and sample. No measurability of the events is needed. -/
theorem probability_on (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ)
    (Big : ℕ → ℤ → ℕ → Set Disorder) {K C c ζ γ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hz : 1 < ζ)
    (price : ∀ L x n, law P (Big L x n) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.log (Real.exp 1 + n) ^ ζ)))
    (readout : ∀ L (i : Fin L) m ω, m < R L i ω →
      ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ (m:ℝ) < K*n ∧
        |((x - (i.val : ℤ) : ℤ) : ℝ)| ≤ K*n ∧ ω ∈ Big L x n) :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      AJTarget.ProbabilityOn (fun _ L i m => {ω | R L i ω ≤ m}) P γ ζ C₀ c₀ := by
  obtain ⟨k, hk⟩ := exists_nat_gt K
  apply probability_on_nat P R Big k hC hc hz price
  intro L i m ω h
  obtain ⟨n,x,hn,hm,hx,hbig⟩ := readout L i m ω h
  have hkn : K * n ≤ (k:ℝ) * n := mul_le_mul_of_nonneg_right hk.le (by positivity)
  refine ⟨n,x,hn,?_,?_,hbig⟩
  · exact_mod_cast hm.trans_le hkn
  · have hh : |((x - (i.val : ℤ) : ℤ) : ℝ)| ≤ (k:ℝ) * n := hx.trans hkn
    exact_mod_cast hh

end ImbrieModel.CD
