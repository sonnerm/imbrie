import imbrie.QAEncoderAnchorCost
import imbrie.QAEncoderAnchorRate

/-! Pay for the greedy movement in both directions. The term in the
ambient diameter is inherited by the seed. The other terms are paid
from the word mass and the colleague charges. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace QAEncoder.Anchors
variable {m : ℕ}

theorem sweep_real (k : ℕ) (sd : ℕ → Bool) (r : Fin (m+1) → Finset ℤ)
    (a : Fin (m+1) → ℤ) {W H : Finset ℤ} (ha : ∀ i, a i ∈ H) {c : ℤ} (hc : c ∈ H)
    (hi : ∀ i : Fin m, a i.succ ∈ W) (hr : ∀ i : Fin m, a i.succ ∈ r i.succ)
    {n : ℕ} (hw : 0 < m → QPBXFlow.hullLen W ≤ 219 * n) :
    (2 : ℝ) * QREBAnc.spineDisp a (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c ≤
      6 * Digits.size H + (1314 / unit k) * n +
      ∑ i : Fin m, (4 * ((k:ℝ)+6) + 8 * QPBXFlow.hullLen (r i.succ) / unit k) := by
  by_cases hm : m = 0
  · subst m
    have hh := small_walk a ha (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c hc
    rw [(QPBXEncFOps.topoF_perm _ _).length_eq,List.length_finRange] at hh
    have h : (QREBAnc.spineDisp a (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c : ℝ) ≤ Digits.size H := by
      exact_mod_cast (by simpa only [Nat.zero_add, Nat.one_mul] using hh :
        QREBAnc.spineDisp a (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c ≤ Digits.size H)
    have hn : (0:ℝ) ≤ (1314 / unit k) * n := by positivity
    rw [Fintype.sum_empty]
    linarith [Nat.cast_nonneg (α := ℝ) (Digits.size H)]
  have hu := unit_pos k
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have h₀ := sweep (s := unit k) (by exact_mod_cast hu) sd r a ha hc
    ⟨_,hi ⟨0,hm'⟩⟩ hi hr
  have h₁ : (m+1) * (unit k * QPT2Cat.nbits (unit k)) ≤ (2*m) * (unit k * (k+6)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (unit_bits k))
  have h₂ : unit k * QREBAnc.spineDisp a (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c ≤
      (2*m) * (unit k * (k+6)) + 3*(219*n) + 3*(unit k * Digits.size H) +
        4 * ∑ i : Fin m, QPBXFlow.hullLen (r i.succ) := by
    have := hw hm'
    omega
  have h₃ := (Nat.cast_le (α := ℝ)).mpr h₂
  push_cast at h₃
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,← mul_sum]
  field_simp
  linarith only [h₃]

end QAEncoder.Anchors
