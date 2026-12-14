import imbrie.QAEncoderProtectedWeight
import imbrie.QFEgCnt

/-! # A volume-independent radial profile for termwise variation -/

set_option autoImplicit false
noncomputable section

namespace QAProtected
namespace Prices

variable {L : ℕ} {ε : ℝ}
variable {κ : Type} {u W : ℝ} {S : Finset κ} {site : κ → ℤ} {dv : κ → ℝ}

def lengthAt (s : ℤ) (z : Fin L) := |(((z.val : ℤ) - s : ℤ) : ℝ)| / 1000000

def charge (ε : ℝ) (S : Finset κ) (site : κ → ℤ) (dv : κ → ℝ) (z : Fin L) : ℝ :=
  ∑ c ∈ S, ε ^ lengthAt (site c) z / 2^22 * dv c

theorem kernel (hε : 0 < ε) (h1 : ε ≤ 1/2) (s : ℤ) :
    ∑ z : Fin L, ε ^ lengthAt s z ≤ 2 ^ 22 := by
  let d : Fin L → ℝ := fun z => |(((z.val : ℤ) - s : ℤ) : ℝ)|
  have he (z : Fin L) : lengthAt s z = (1 / 1000000) * d z := by
    unfold lengthAt d
    ring
  simp_rw [he]
  have hlt : ε < 1 := by linarith
  have hd : 0 < (1 : ℝ) / 1000000 := by norm_num
  refine (QFEgCnt.sum_rpow_le Finset.univ (fun z : Fin L => {(z.val : ℤ)}) ?_
    s d ?_ hε hlt hd).trans ?_
  · intro z _ w _ hne
    simp only [Finset.disjoint_singleton]
    exact fun h => hne (Fin.ext (by exact_mod_cast h))
  · intro z _
    refine ⟨_,Finset.mem_singleton_self _,?_⟩
    unfold d
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  · let q := ε ^ ((1 : ℝ)/1000000)
    have hq : 0 < q := Real.rpow_pos_of_pos hε _
    have hq' : q < 1 := Real.rpow_lt_one hε.le hlt hd
    have hm : q ^ (1000000:ℕ) = ε := by
      unfold q
      rw [← Real.rpow_mul_natCast hε.le,show ((1:ℝ)/1000000) * ↑(1000000:ℕ) = 1 by norm_num,
        Real.rpow_one]
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ q-1 by linarith) 1000000
    rw [show 1 + (q-1) = q by ring,hm] at hb
    change (1 + q) / (1 - q) ≤ _
    rw [div_le_iff₀ (by linarith)]
    norm_num at hb ⊢
    linarith

theorem profile (hε : 0 < ε) (h1 : ε ≤ 1/2) (hd : ∀ c, 0 ≤ dv c) :
    Profile (L := L) (charge ε S site dv) (∑ c ∈ S, dv c) := by
  constructor
  · intro z
    exact Finset.sum_nonneg fun c _ => mul_nonneg
      (div_nonneg (Real.rpow_nonneg hε.le _) (by positivity)) (hd c)
  · unfold charge
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← Finset.sum_mul,← Finset.sum_div]
    exact mul_le_of_le_one_left (hd c) ((div_le_one (by positivity)).mpr (kernel hε h1 _))

theorem term_charge (hε : 0 < ε) (h1 : ε ≤ 1/2) (hu : 93 ≤ u)
    (hW : W ≤ ε ^ (93-u)) (w : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {a d : ℝ} (ha : a ≤ d) :
    QPS2.env W ε u w m 0 d ≤ ε ^ a / 2^22 * ((ε ^ 5) ^ (13+m) * |w|) := by
  let t := max (max (m:ℝ) ((0:ℕ):ℝ)) d
  have ht : (m:ℝ) ≤ t := (le_max_left ..).trans (le_max_left ..)
  have ht' : a ≤ t := ha.trans (le_max_right ..)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : ε ≤ 1 := by linarith
  have hs : 22 + a + 5 * ((13+m : ℕ) : ℝ) ≤ (93 - u) + u * t := by
    push_cast
    have hmul : 0 ≤ (u - 93) * (t - 1) :=
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hm'.trans ht))
    linarith [show (u - 93) * (t - 1) = u * t - u - 93 * t + 93 by ring]
  have hc : ε ^ (22:ℝ) ≤ 1 / 2^22 := by
    norm_cast
    exact (pow_le_pow_left₀ hε.le h1 22).trans_eq (by ring)
  unfold QPS2.env
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW (abs_nonneg w)) (Real.rpow_nonneg hε.le _)).trans ?_
  change ε ^ (93-u) * |w| * ε ^ (u*t) ≤ _
  rw [mul_right_comm,← Real.rpow_add hε]
  apply le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hε he hs) (abs_nonneg w))
  rw [Real.rpow_add hε,Real.rpow_add hε,Real.rpow_mul_natCast hε.le,
    show ε ^ (5:ℝ) = ε ^ (5:ℕ) by norm_cast]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hε.le _))
      (pow_nonneg (pow_nonneg hε.le _) _)) (abs_nonneg _)).trans_eq (by ring)

theorem envelope (hε : 0 < ε) (h1 : ε ≤ 1/2) (hu : 93 ≤ u) (hW : W ≤ ε ^ (93-u))
    (hd : ∀ c, 0 ≤ dv c) {ψ : κ → Fin L → ℝ} (hψ : ∀ c z, lengthAt (site c) z ≤ ψ c z)
    (w : ℝ) {m : ℕ} (hm : 1 ≤ m) (z : Fin L) :
    (∑ c ∈ S, QPS2.env W ε u w m 0 (ψ c z) * dv c) ≤
      fee (ε ^ 5) (charge ε S site dv) m z w := by
  unfold fee charge
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_right_comm _ (dv c)]
  exact mul_le_mul_of_nonneg_right (term_charge hε h1 hu hW w hm (hψ c z)) (hd c)

end Prices
end QAProtected
