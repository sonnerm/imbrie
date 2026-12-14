import imbrie.QAGaugeGateRegion
import imbrie.QAGaugeGateStock
import imbrie.QAPairGeoFee

/-! # A common stock estimate for the gates of a shell

The distance is measured from the principal anchor. A change of the
birth radius can only occur near that anchor. Elsewhere the full
distance is retained up to the displacement of the writing guard.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.Triangle

variable {L n : ℕ} {U : Finset (Fin L)} {s : Fin L}
    {κ : Type} {Wc ε u Cφ : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

def offset (d : ℝ) (n : ℕ) : ℝ :=
  if d ≤ 11/25 * (n:ℝ) then 0 else d - 1/50 * (n:ℝ)

def stockAt (Wc ε u : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (n : ℕ) (s : Fin L) : ℝ :=
  ∑ c ∈ S, QPS2.env Wc ε u (stockBound ε n) 0 0 (offset (φ c s) n) * dv c

theorem stockAt_nonneg (hW : 0 ≤ Wc) (hε : 0 < ε) (hd : ∀ c, 0 ≤ dv c) :
    0 ≤ stockAt Wc ε u S φ dv n s :=
  Finset.sum_nonneg fun c _ => mul_nonneg (QPS2.env_nonneg hW hε.le _ _ _ _) (hd c)

def Slow (φ : κ → Fin L → ℝ) : Prop :=
  ∀ c, ∀ s z : Fin L, ∀ n : ℕ, within s z (1016*n) → φ c s ≤ φ c z + 1/50 * (n:ℝ)

theorem flat_at (hε : 0 < ε) (hu : ε ≤ 1) (hW : 0 ≤ Wc) (hr : 0 ≤ u)
    (hd : ∀ c, 0 ≤ dv c) (hs : Slow φ)
    (hne : U.Nonempty) (hh : ∀ z ∈ U, within s z (1016*n)) :
    flat Wc ε u S φ dv n U ≤ stockAt Wc ε u S φ dv n s := by
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hd c)
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_inf' hne (φ c)
  unfold QPS2.env
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW (abs_nonneg _))
  apply Real.rpow_le_rpow_of_exponent_ge hε hu
  apply mul_le_mul_of_nonneg_left _ hr
  rw [QRS4C.sFloor,dite_eq_left hne,he,Nat.cast_zero,max_self]
  apply max_le (le_max_left ..)
  unfold offset
  split
  · exact le_max_left ..
  exact (sub_le_iff_le_add.2 (hs c s z n (hh z hz))).trans (le_max_right ..)

variable {Q : Finset ℤ}

theorem dist_slow (hc : 100000 ≤ Cφ) : Slow (QAPair.dist (L := L) (Q := Q) Cφ) := by
  intro c s z n h
  have hc' : 0 < Cφ := by linarith
  have ha := h.abs
  have hb : |(((s.val : ℤ) - (z.val : ℤ) : ℤ) : ℝ)| / Cφ ≤ 1/50 * (n:ℝ) := by
    apply (div_le_iff₀ hc').2
    push_cast at ha ⊢
    linarith only [ha,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n : (0:ℝ) ≤ n), Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (add_le_add le_rfl hb)
  unfold QAPair.dist QFEgNeed.phiDist
  rw [add_comm,← add_div]
  apply div_le_div_of_nonneg_right _ hc'.le
  push_cast
  exact abs_sub_le _ _ _

end QAGauge.Triangle
