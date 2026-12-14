import imbrie.QAGaugeWeightSum
import imbrie.QAPairGeoFee

/-! # Summable coordinate prices -/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.Budget

variable {Q : Finset ℤ} {L : ℕ} {V : Finset (Fin L)} {ε C : ℝ} {dv : QPT2Cat.crd Q → ℝ}

def ringIndex (s : Fin L) (c : QPT2Cat.crd Q) : ℕ :=
  ((s.val : ℤ) - c.1.1).natAbs / 100000000

theorem ring_card (s : Fin L) (m : ℕ) (S : Finset (QPT2Cat.crd Q)) :
    (S.filter fun c => ringIndex s c = m).card ≤ 600000000 := by
  let U := Finset.Ico (m * 100000000) ((m+1) * 100000000)
  let F : (ℕ × Bool × Fin 3) → ℤ × Fin 3 := fun ⟨k,b,i⟩ =>
    (if b then (s.val : ℤ) + k else (s.val : ℤ) - k,i)
  let T := S.filter fun c => ringIndex s c = m
  have h : T.image Subtype.val ⊆ (U ×ˢ (Finset.univ ×ˢ Finset.univ)).image F := by
    intro ⟨k,i⟩ hi
    obtain ⟨⟨⟨z,b⟩,h⟩,he,heq⟩ := Finset.mem_image.1 hi
    obtain ⟨rfl,rfl⟩ : z = k ∧ b = i := Prod.mk.inj heq
    have hr : ((s.val : ℤ) - z).natAbs / 100000000 = m := (Finset.mem_filter.1 he).2
    have hu : ((s.val : ℤ) - z).natAbs ∈ U := Finset.mem_Ico.2 (by omega)
    by_cases hsz : z ≤ s.val
    · refine Finset.mem_image.2 ⟨(_,false,b),Finset.mem_product.2 ⟨hu,by simp⟩,?_⟩
      change ((s.val:ℤ) - ((s.val:ℤ) - z).natAbs,b) = (z,b)
      exact Prod.ext (by dsimp only; omega) rfl
    · refine Finset.mem_image.2 ⟨(_,true,b),Finset.mem_product.2 ⟨hu,by simp⟩,?_⟩
      change ((s.val:ℤ) + ((s.val:ℤ) - z).natAbs,b) = (z,b)
      exact Prod.ext (by dsimp only; omega) rfl
  have hc := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  refine hc.trans ?_
  simp only [U,Finset.card_product,Nat.card_Ico,Finset.card_univ,Fintype.card_bool,Fintype.card_fin]
  omega

theorem ring_le (hC : 0 < C) (hc : C ≤ 100000) (s : Fin L) (c : QPT2Cat.crd Q) :
    (ringIndex s c : ℝ) ≤ QAPair.dist C c s / 1000 := by
  have h : (ringIndex s c : ℝ) * 100000000 ≤ (((s.val : ℤ)-c.1.1).natAbs : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ 100000000
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  change _ ≤ |(((s.val:ℤ)-c.1.1:ℤ):ℝ)| / C / 1000
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000),le_div_iff₀ hC]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (by linarith only [h])


def Spatial {κ : Type} (ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ s, ∑ c ∈ S, ε ^ (φ c s / 1000) * dv c ≤ 2400000000

theorem spatial_dist (hε : 0 < ε) (hu : ε ≤ 1/2) (hC : 0 < C) (hc : C ≤ 100000)
    (hd : ∀ c, dv c ≤ 2) (S : Finset (QPT2Cat.crd Q)) :
    Spatial (L := L) ε S (QAPair.dist C) dv := by
  intro s
  let f := ringIndex s (Q := Q)
  have hm : ∀ c ∈ S, f c ∈ Finset.range (S.sup f + 1) :=
    fun c hc => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hc))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ m ∈ Finset.range (S.sup f + 1), 600000000 * (2*(1/2:ℝ)^m)) ?_ ?_
  · refine Finset.sum_le_sum fun m _ => ?_
    let T := S.filter fun c => f c = m
    refine le_trans (b := ∑ _ ∈ T, 2 * (1/2:ℝ)^m) (Finset.sum_le_sum fun c hc' => ?_) ?_
    · have h := (ring_le hC hc s c)
      rw [show ringIndex s c = m from (Finset.mem_filter.1 hc').2] at h
      have hr := Real.rpow_le_rpow_of_exponent_ge hε (hu.trans (by norm_num)) h
      rw [Real.rpow_natCast] at hr
      rw [mul_comm]
      exact mul_le_mul (hd c) (hr.trans (pow_le_pow_left₀ hε.le hu _)) (by positivity) (by norm_num)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ring_card s m S) (by positivity)
  rw [← Finset.mul_sum,← Finset.mul_sum]
  linarith only [half_sum (S.sup f + 1)]

end QAGauge.Budget
