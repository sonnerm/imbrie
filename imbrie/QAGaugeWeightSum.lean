import imbrie.QAGaugeCarrySmall
import imbrie.QPConstExCI
import imbrie.QPConstExRule

/-! # Absolute weights summed by site and grade

A positive power of ε is included before summing. This gives a
linear bound in the number of available sites with no dependence
on the largest grade or the number of names.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPConstEx QPConstExCI

namespace QAGauge.Budget

variable {L : ℕ} {V : Finset (Fin L)} {C D d ε : ℝ}

theorem half_sum (m : ℕ) : ∑ k ∈ Finset.range m, (1/2:ℝ)^k ≤ 2 := by
  have h := geom_sum_mul (1/2:ℝ) m
  linarith only [h,show 0 ≤ (1/2:ℝ)^m by positivity]

theorem by_site {ι : Type*} (s : Finset ι) (x : ι → Fin L) (g : ι → ℕ) (w : ι → ℝ)
    (h : ∀ i ∈ s, x i ∈ V ∧ 1 ≤ g i)
    (hc : 0 ≤ C) (hb : 0 ≤ D) (hd : 0 ≤ d) (hu : D*d ≤ 1/2)
    (hm : ∀ z p, ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, x i = z ∧ g i = p) →
      ∑ i ∈ t, w i ≤ C * D ^ p) :
    ∑ i ∈ s, w i * d ^ g i ≤ V.card * (2 * (C * D * d)) := by
  let f (i : ι) := (x i,g i-1)
  let T := V ×ˢ Finset.range (s.sup g)
  have hf : ∀ i ∈ s, f i ∈ T := by
    intro i hi
    refine Finset.mem_product.2 ⟨(h i hi).1,Finset.mem_range.2 ?_⟩
    have hg : g i ≤ s.sup g := Finset.le_sup hi
    have hg' := (h i hi).2
    change g i - 1 < s.sup g
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun i => w i * d ^ g i)]
  refine le_trans (b := ∑ z ∈ T, C * D * d * (1/2:ℝ)^z.2) ?_ ?_
  · refine Finset.sum_le_sum ?_
    rintro ⟨y,p⟩ _
    let u := s.filter fun i => f i = (y,p)
    have hs : ∀ i ∈ u, x i = y ∧ g i = p+1 := by
      intro i hi
      obtain ⟨hi,hf⟩ := Finset.mem_filter.1 hi
      obtain ⟨hx,hp⟩ : x i = y ∧ g i - 1 = p := Prod.mk.inj hf
      have h1 := (h i hi).2
      exact ⟨hx,by omega⟩
    have hw := hm y _ u (Finset.filter_subset _ _) hs
    refine le_trans (b := (∑ i ∈ u, w i) * d ^ (p+1)) ?_ ?_
    · rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [(hs i hi).2])
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    have hpow := pow_le_pow_left₀ (mul_nonneg hb hd) hu p
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * D * d))
    rw [mul_pow,pow_succ,pow_succ]
    exact le_of_eq (by ring)
  unfold T
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (half_sum _) (by positivity)

theorem weighted_pending (hε : 0 < ε) (hs : ε ≤ δT) :
    32*DsT*ε ≤ 1/2 ∧ 2 * (CresT * (32*DsT) * ε) ≤ 1 := by
  have h := Track.Dcost_le hs
  have hd := one_le_DsT
  have h1 := mul_le_mul_of_nonneg_right CresT_ge_two (show 0 ≤ 32 * DsT * ε by positivity)
  unfold Track.Dcost at h
  constructor <;> linarith only [h,h1]

theorem weighted_positive (hε : 0 < ε) (hs : ε ≤ δT)
    (hsm : 8 * (32*DsT)^2 * ε ≤ 1) :
    DsT * (16 * ε) ≤ 1/2 ∧ 2 * (1 * DsT * (16 * ε)) ≤ 1/5000 := by
  have h := hs.trans (δT_le_θT.trans θT_le_small)
  have hk := mul_le_mul_of_nonneg_right hsm hε.le
  have hu : 2 * (1 * DsT * (16 * ε)) ≤ 1/5000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [h,hk]
  exact ⟨by linarith,hu⟩

end QAGauge.Budget
