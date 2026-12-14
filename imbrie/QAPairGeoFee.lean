import imbrie.QFEtStart

/-! # The bare sector at the unshifted distance profile -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAPair
variable {L : ℕ} {e : CD.Key} {W ε us C : ℝ}

def dist {Q : Finset ℤ} (C : ℝ) : QPT2Cat.crd Q → Fin L → ℝ :=
  QFEgNeed.phiDist (fun j => j.1.1) C

theorem dist_le {Q : Finset ℤ} (hC : 1 ≤ C) (k : QPT2Cat.crd Q) (i : Fin L) :
    dist C k i ≤ |(((i.val : ℤ) - k.1.1 : ℤ) : ℝ)| :=
  div_le_self (abs_nonneg _) hC

theorem bare_floor (hC : 0 < C) (k : QPT1Price.coords e) (b : Fin L ⊕ Fin (L+1)) (hb : k.1 = QFEtStart.bareC b)
    (A : Finset (Fin L)) (hA : bareSites b ⊆ A) :
    QRS4C.sFloor (dist C k) A ≤ 1 / C := by
  by_cases hL : 0 < L
  · suffices ∃ i ∈ bareSites b, |(((i.val : ℤ) - k.1.1 : ℤ) : ℝ)| ≤ 1 by
      obtain ⟨i,hi,h⟩ := this
      exact (QFEcFrz.sFloor_le _ (hA hi)).trans (div_le_div_of_nonneg_right h hC.le)
    cases b with
    | inl i => exact ⟨i, by simp [bareSites], by simp [hb, QFEtStart.bareC]⟩
    | inr j =>
      by_cases hj : j.val = 0
      · exact ⟨⟨0,hL⟩, by simp [bareSites, hj], by simp [hb, QFEtStart.bareC, hj]⟩
      let i : Fin L := ⟨j.val - 1, by omega⟩
      have he : (i.val : ℤ) = (j.val : ℤ) - 1 := by dsimp [i]; omega
      have ha : i.val + 1 = j.val := by omega
      exact ⟨i, by simp [bareSites, ha], by simp [hb, QFEtStart.bareC, he]⟩
  · have he : ¬ A.Nonempty := by rintro ⟨i,_⟩; exact hL (Nat.zero_lt_of_lt i.isLt)
    rw [QRS4C.sFloor, dite_eq_right he]
    positivity

theorem bare_env (hW : 0 ≤ W) (hε : 0 < ε) (h1 : ε ≤ 1) (hu : 0 ≤ us) (hC : 0 < C)
    (hfee : 1 ≤ W * ε ^ (us / C))
    (k : QPT1Price.coords e) (b : Fin L ⊕ Fin (L+1))
    (A : Finset (Fin L)) (hA : bareSites b ⊆ A) :
    (if k.1 = QFEtStart.bareC b then (1 : ℝ) else 0) ≤ QPS2.env W ε us 1 0 0 (QRS4C.sFloor (dist C k) A) := by
  split
  next hb =>
    simp only [QPS2.env, abs_one, mul_one, Nat.cast_zero, max_self]
    refine hfee.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε h1 ?_) hW)
    rw [div_eq_mul_one_div us C]
    exact mul_le_mul_of_nonneg_left (max_le (by positivity) (bare_floor hC k b hb A hA)) hu
  next => exact QPS2.env_nonneg hW hε.le _ _ _ _

end QAPair
