import imbrie.QAEncoderProtectedRate

/-! # A summable price for the whole retained roster -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected

namespace Prices

variable {L : ℕ} {C D r ε B : ℝ} {α : Type}

structure Decay (C D r ε : ℝ) : Prop where
  pref : 0 ≤ C
  base : 1 ≤ D
  unit : 0 ≤ r
  nonneg : 0 ≤ ε
  half : ε ≤ 1 / 2
  start : C * ε ≤ 1
  ratio : r * D ≤ ε ^ 4

/-- Start from the full roster for the free displacement. -/
def threshold (j : ℕ) := if j = 0 then 0 else QPConstEx.aT j

theorem threshold_le (j : ℕ) : threshold j ≤ QPConstEx.aT j := by
  unfold threshold
  split <;> omega

theorem Decay.term (h : Decay C D r ε) (j p : ℕ) :
    C * (r * D) ^ (13 + (threshold j + p)) ≤ rate ε j / 16 * (1/2) ^ p := by
  have he := h.nonneg
  have h1 := h.half
  have hd := mul_nonneg h.unit (zero_le_one.trans h.base)
  have hs : ε ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ he h1 4).trans (by norm_num)
  have hl : 1 + 4 + 2 * QPConstEx.aT j ≤ 4 * (13 + threshold j) := by
    by_cases hj : j = 0
    · subst j
      have h0 : QPConstEx.aT 0 = 22 := rfl
      omega
    · rw [threshold,ite_eq_right hj]
      omega
  have hm : C * (r * D) ^ (13 + threshold j) ≤ rate ε j / 16 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h.ratio _) h.pref)
    rw [← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he (by linarith) hl) h.pref)
    rw [pow_add,pow_add,pow_one]
    calc
      _ = (C * ε) * ε ^ 4 * rate ε j := by unfold rate; ring
      _ ≤ 1 * (1/16) * rate ε j := mul_le_mul_of_nonneg_right
        (mul_le_mul h.start hs (pow_nonneg he _) zero_le_one) (rate_nonneg he _)
      _ = _ := by ring
  rw [← Nat.add_assoc,pow_add,← mul_assoc]
  exact mul_le_mul hm (pow_le_pow_left₀ hd (h.ratio.trans (hs.trans (by norm_num))) _)
    (pow_nonneg hd _) (div_nonneg (rate_nonneg he _) (by norm_num))

theorem Decay.layer (h : Decay C D r ε) (j : ℕ) (s : Finset α) (g : α → ℕ) (w : α → ℝ)
    (hg : ∀ i ∈ s, threshold j ≤ g i)
    (hb : ∀ p (t : Finset α), t ⊆ s → (∀ i ∈ t, g i = p) → ∑ i ∈ t, |w i| ≤ C * D ^ p) :
    ∑ i ∈ s, r ^ (13 + g i) * |w i| ≤ rate ε j / 8 := by
  let d := fun i => g i - threshold j
  calc
    _ = ∑ p ∈ s.image d, ∑ i ∈ s with d i = p, r ^ (13 + g i) * |w i| :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem d hi) _).symm
    _ ≤ ∑ p ∈ s.image d, rate ε j / 16 * (1/2)^p := by
      refine Finset.sum_le_sum fun p _ => ?_
      let t := s.filter fun i => d i = p
      have he : ∀ i ∈ t, g i = threshold j + p := by
        intro i hi
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
        have := hg i hi
        unfold d at hd
        omega
      calc
        _ = r ^ (13 + (threshold j + p)) * ∑ i ∈ t, |w i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
        _ ≤ r ^ (13 + (threshold j + p)) * (C * D ^ (13 + (threshold j + p))) := mul_le_mul_of_nonneg_left
          ((hb _ t (Finset.filter_subset _ _) he).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h.base (by omega)) h.pref)) (pow_nonneg h.unit _)
        _ = C * (r * D) ^ (13 + (threshold j + p)) := by rw [mul_pow]; ring
        _ ≤ _ := h.term _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
      have h1 : (1 : ℝ)/2 < 1 := by norm_num
      have hb' := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (s.image d)
        (fun _ _ => pow_nonneg h0 _)
      rw [tsum_geometric_of_lt_one h0 h1] at hb'
      apply le_trans (mul_le_mul_of_nonneg_left hb' (div_nonneg (rate_nonneg h.nonneg _) (by norm_num)))
      exact le_of_eq (by ring)

structure Profile (x : Fin L → ℝ) (B : ℝ) : Prop where
  nn : ∀ z, 0 ≤ x z
  total : ∑ z, x z ≤ B

variable {x : Fin L → ℝ} {j : ℕ}
theorem Profile.nonneg (h : Profile x B) : 0 ≤ B :=
  (Finset.sum_nonneg fun z _ => h.nn z).trans h.total

def fee (r : ℝ) (x : Fin L → ℝ) (g : ℕ) (z : Fin L) (w : ℝ) :=
  x z * (r ^ (13 + g) * |w|)

theorem Decay.amount (h : Decay C D r ε) (hp : Profile x B)
    (s : Finset α) (g : α → ℕ) (a : α → Fin L) (w : α → ℝ)
    (hg : ∀ i ∈ s, threshold j ≤ g i)
    (hb : ∀ z p (t : Finset α), t ⊆ s → (∀ i ∈ t, a i = z ∧ g i = p) →
      ∑ i ∈ t, |w i| ≤ C * D ^ p) :
    ∑ i ∈ s, fee r x (g i) (a i) (w i) ≤ rate ε j / 8 * B := by
  calc
    _ = ∑ z : Fin L, ∑ i ∈ s with a i = z, fee r x (g i) (a i) (w i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (a i)) _).symm
    _ ≤ ∑ z, x z * (rate ε j / 8) := by
      refine Finset.sum_le_sum fun z _ => ?_
      let t := s.filter fun i => a i = z
      calc
        _ = x z * ∑ i ∈ t, r ^ (13 + g i) * |w i| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [fee,(Finset.mem_filter.mp hi).2]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left
            (h.layer j t g w (fun i hi => hg i (Finset.mem_filter.mp hi).1) ?_) (hp.nn z)
          intro p u hu he
          exact hb z p u (hu.trans (Finset.filter_subset _ _))
            fun i hi => ⟨(Finset.mem_filter.mp (hu hi)).2,he i hi⟩
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hp.total (div_nonneg (rate_nonneg h.nonneg _) (by norm_num))

end Prices
end QAProtected
