import imbrie.QAEncoderDigitLayout
import imbrie.QREBAnc

/-! The greedy spine travels right except across a contact. Charge
backward steps to both contact intervals. A seed, which can have an
outside cursor, can interrupt the sweep only once. -/

set_option autoImplicit false
open Finset

namespace QAEncoder.Anchors
open Digits (size)
variable {m : ℕ} {s : ℕ} {W H : Finset ℤ}

theorem scaled_bits (d : ℕ) (hs : 1 ≤ s) :
    s * QPT2Cat.nbits d ≤ s * QPT2Cat.nbits s + d := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have hh := QPBX.nbits_le_add_div d s hs
  have ht := (le_div_iff₀ hp).mp (sub_le_iff_le_add'.mpr hh)
  have : (s : ℝ) * QPT2Cat.nbits d ≤ s * QPT2Cat.nbits s + d := by linarith
  exact_mod_cast this

theorem gap {x y : ℤ} (hx : x ∈ H) (hy : y ∈ H) : QPT2Cat.nbits (x-y).natAbs ≤ size H :=
  QPBX.nbits_mono (QPBXEncFBits.hull_gap hx hy)

theorem contact {x y : ℤ} {A B : Finset ℤ}
    (hx : x ∈ A) (hy : y ∈ B) (hc : (A ∩ B).Nonempty) :
    (x-y).natAbs ≤ QPBXFlow.hullLen A + QPBXFlow.hullLen B := by
  obtain ⟨z,hz⟩ := hc
  have h₁ := QPBXEncFBits.hull_gap hx (mem_inter.mp hz).1
  have h₂ := QPBXEncFBits.hull_gap hy (mem_inter.mp hz).2
  omega

private theorem travel {a : Fin m → ℤ} {R : Fin m → Fin m → Prop} {Q P : Fin m → ℕ}
    {D : ℕ} (hp : ∀ i, P i ≤ D)
    (h : ∀ i j, R i j → s * QPT2Cat.nbits (a j - a i).natAbs + P i ≤
      s * QPT2Cat.nbits s + P j + Q i + Q j) :
    ∀ (xs : List (Fin m)) (i : Fin m), List.IsChain R (i :: xs) →
      s * QREBAnc.spineDisp a xs (a i) + P i ≤
        xs.length * (s * QPT2Cat.nbits s) + D + Q i + 2 * (xs.map Q).sum
  | [], i, _ => by simpa [QREBAnc.spineDisp] using (hp i).trans (Nat.le_add_right D (Q i))
  | j :: xs, i, hc => by
    obtain ⟨hij,ht⟩ := List.isChain_cons_cons.mp hc
    have hh := h i j hij
    have ih := travel hp h xs j ht
    rw [QREBAnc.spineDisp,Nat.mul_add,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

private theorem first {a : Fin m → ℤ} {R : Fin m → Fin m → Prop} {Q P : Fin m → ℕ}
    {D : ℕ} (hp : ∀ i, P i ≤ D)
    (h : ∀ i j, R i j → s * QPT2Cat.nbits (a j - a i).natAbs + P i ≤
      s * QPT2Cat.nbits s + P j + Q i + Q j)
    (ha : ∀ i, a i ∈ H) {c : ℤ} (hc : c ∈ H) :
    ∀ xs : List (Fin m), List.IsChain R xs → s * QREBAnc.spineDisp a xs c ≤
       xs.length * (s * QPT2Cat.nbits s) + D + s * size H + 2 * (xs.map Q).sum
  | [], _ => by simp [QREBAnc.spineDisp]
  | i :: xs, hx => by
    have hit := Nat.mul_le_mul_left s (gap (ha i) hc)
    have ih := travel hp h xs i hx
    rw [QREBAnc.spineDisp,Nat.mul_add,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem sweep (hs : 1 ≤ s) (sd : ℕ → Bool) (r : Fin (m+1) → Finset ℤ)
    (a : Fin (m+1) → ℤ) (ha : ∀ i, a i ∈ H) {c : ℤ} (hc : c ∈ H)
    (hw : W.Nonempty) (hi : ∀ i : Fin m, a i.succ ∈ W)
    (hr : ∀ i : Fin m, a i.succ ∈ r i.succ) :
    s * QREBAnc.spineDisp a (QPBXEncF.topoF (QPBXEncFInj.edgeW sd r) a) c ≤
      (m+1) * (s * QPT2Cat.nbits s) + 3 * QPBXFlow.hullLen W + 3 * (s * size H) +
      4 * ∑ i : Fin m, QPBXFlow.hullLen (r i.succ) := by
  let P : Fin (m+1) → ℕ := Fin.cases 0 (fun i : Fin m => (a i.succ - W.min' hw).natAbs)
  let Q : Fin (m+1) → ℕ := Fin.cases (s * size H + QPBXFlow.hullLen W)
    (fun i : Fin m => 2 * QPBXFlow.hullLen (r i.succ))
  have hp (i) : P i ≤ QPBXFlow.hullLen W := by
    cases i using Fin.cases with
    | zero => exact Nat.zero_le _
    | succ j => exact QPBXEncFBits.hull_gap (hi j) (min'_mem _ hw)
  let R := fun i j => a i ≤ a j ∨ QPBXEncFInj.edgeW sd r i j = true
  have h (i j) (he : R i j) : s * QPT2Cat.nbits (a j - a i).natAbs + P i ≤
      s * QPT2Cat.nbits s + P j + Q i + Q j := by
    have hi' := hp i
    have hg := Nat.mul_le_mul_left s (gap (ha j) (ha i))
    cases i using Fin.cases with
    | zero =>
      have hq : Q 0 = s * size H + QPBXFlow.hullLen W := rfl
      omega
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hq : Q 0 = s * size H + QPBXFlow.hullLen W := rfl
        omega
      | succ j =>
        have h₁ := min'_le W _ (hi i)
        have h₂ := min'_le W _ (hi j)
        have hh := scaled_bits (a j.succ - a i.succ).natAbs hs
        simp only [P,Q,Fin.cases_succ]
        rcases he with hm | he
        · omega
        · simp only [QPBXEncFInj.edgeW,Bool.and_eq_true,decide_eq_true_eq] at he
          have := contact (hr i) (hr j) he.1.2
          omega
  obtain ⟨rk,he⟩ := QREB.edgeW_rank sd r
  have ht := first hp h ha hc _ (QREB.topoAdj _ _ a rk he)
  have hperm := QPBXEncFOps.topoF_perm (QPBXEncFInj.edgeW sd r) a
  rw [hperm.length_eq,List.length_finRange,(hperm.map Q).sum_eq,← Fin.sum_univ_def,
    Fin.sum_univ_succ] at ht
  simp only [Q, Fin.cases_zero, Fin.cases_succ, ← mul_sum] at ht
  omega

end QAEncoder.Anchors
