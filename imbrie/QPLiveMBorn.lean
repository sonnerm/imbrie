import imbrie.QPLiveMBornGeom
import imbrie.QPLiveMRed
import imbrie.QPLiveMBornSum
import imbrie.QPLiveMPack
import imbrie.I1Reach
import imbrie.QPRun
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix

/-! Arithmetic for the birth packing estimate. -/

noncomputable section
open Finset

namespace QPLiveMBorn

/-- The total size of one guard per earlier clock under the F3 growth ratio. -/
theorem sum_guard_bound {a : ℕ → ℝ} (hs : I1Reach.Sched a (17 / 10)) (j : ℕ) :
    ∑ s ∈ range j, 216 * a (s + 1) ≤ (3672 / 7 : ℝ) * a j := by
  cases j with
  | zero => simp only [Finset.sum_range_zero]; nlinarith [hs.pos 0]
  | succ j =>
    have h := I1Reach.sum_le hs (j + 1)
    have hshift : (∑ s ∈ range (j + 1), a (s + 1)) ≤
        ∑ s ∈ range (j + 1 + 1), a s := by
      have he : (∑ s ∈ range (j + 1 + 1), a s) =
          a 0 + ∑ s ∈ range (j + 1), a (s + 1) := by
        simpa [add_comm] using Finset.sum_range_succ' a (j + 1)
      linarith [hs.pos 0]
    calc
      ∑ s ∈ range (j + 1), 216 * a (s + 1) =
          216 * ∑ s ∈ range (j + 1), a (s + 1) := by rw [Finset.mul_sum]
      _ ≤ 216 * ∑ s ∈ range (j + 1 + 1), a s :=
        mul_le_mul_of_nonneg_left hshift (by norm_num)
      _ ≤ 216 * (a (j + 1) * (17 / 10) / ((17 / 10) - 1)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (3672 / 7 : ℝ) * a (j + 1) := by ring

/-- The same bound for the actual F3 register schedule. -/
theorem sum_guard_bound_F3 {P : ImbrieModel.DisorderLaw} {q : QXFinal3.Par} (j : ℕ) :
    ∑ s ∈ range j, 216 * (((QXFinal3.F3 P q).par.a (s + 1) : ℕ) : ℝ) ≤
      (3672 / 7 : ℝ) * ((QXFinal3.F3 P q).par.a j : ℝ) := by
  apply sum_guard_bound (a := fun k => ((QXFinal3.F3 P q).par.a k : ℝ))
  refine ⟨?_, by norm_num, ?_⟩
  · intro k
    exact_mod_cast (QXFinal3.F3 P q).par.a_pos k
  · intro k
    have h := (QXFinal3.F3 P q).par.lo_ratio k
    have he : (QXFinal3.F3 P q).par.qm = 17 / 10 := QPConstEx.parT_qm
    rw [he] at h
    exact h

end QPLiveMBorn

open scoped Classical BigOperators
open MBL ImbrieModel PX PX.RS PX.RP QPRun QPBXEncF QPBXEncFChk

namespace QPLiveM

/-- The run birth-mass bound at F3. -/
theorem bornRunR_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) :
    BornRunR (QXFinal3.F3 P q) γ 525 (1 / 10 ^ 12) := by
  intro L ω hω _ j U
  let b : ℕ → ℝ := fun s => ((QPConstEx.parT.a (s+1) : ℕ) : ℝ)
  let u : ℝ := (QPBXT.ivOf U).len
  have hb : ∀ s, 1 ≤ b s := by
    intro s
    dsimp [b]
    exact_mod_cast (show 1 ≤ QPConstEx.parT.a (s+1) from QPConstEx.parT.a_pos (s+1))
  have hterm : ∀ s, ((runsMeet (newCells (QXFinal3.F3 P q) γ ω L s) U).card : ℝ) ≤
      216*b s + (216/10^16 : ℝ) * (b s)^(-(3:ℝ)/10) * u +
        (2*216^2/10^16 : ℝ) * (b s)^((7:ℝ)/10) := by
    intro s
    obtain ⟨S, hN, hs, hsep⟩ := QPLiveMBornGeom.birth_family_F3 hγ hω L s
    have hpow : b s ≤ (b s)^(13/10:ℝ) := by
      calc b s = (b s)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (b s)^(13/10:ℝ) := Real.rpow_le_rpow_of_exponent_le (hb s) (by norm_num)
    have hbpos : 0 < b s := lt_of_lt_of_le (by norm_num) (hb s)
    have hg : 0 < (10^16:ℝ) * (b s)^(13/10:ℝ) := by positivity
    have hw : 0 ≤ 216 * b s := by positivity
    have hgw : 2 * (216 * b s) ≤ (10^16:ℝ) * (b s)^(13/10:ℝ) := by nlinarith
    change ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ 216 * b s at hs
    change ∀ p ∈ S, ∀ q' ∈ S, p ≠ q' → (10^16:ℝ) * (b s)^(13/10:ℝ) < (p.iv.gap q'.iv : ℝ) at hsep
    have hs' : ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ 216 * b s := by
      simpa [b] using hs
    have hsep' : ∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        (10^16:ℝ) * (b s)^(13/10:ℝ) < (p.iv.gap q'.iv : ℝ) := by
      simpa [b] using hsep
    have hh := runsMeet_pack (U := U) hw hg hgw hN hs' hsep'
    have hn : 0 < b s := lt_of_lt_of_le (by norm_num) (hb s)
    have he1 : b s / (b s)^(13/10:ℝ) = (b s)^(-(3:ℝ)/10) := by
      rw [show (-(3:ℝ)/10) = 1 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_one]
    have he2 : (b s)^2 / (b s)^(13/10:ℝ) = (b s)^((7:ℝ)/10) := by
      rw [show ((7:ℝ)/10) = 2 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_two]
    have he : 216 * b s / (10^16 * (b s)^(13/10:ℝ)) * (u + 2*(216*b s)) =
        (216/10^16 : ℝ) * (b s)^(-(3:ℝ)/10) * u +
        (2*216^2/10^16 : ℝ) * (b s)^((7:ℝ)/10) := by
      rw [← he1, ← he2]
      ring
    change _ ≤ 216*b s + 216*b s / (10^16*(b s)^(13/10:ℝ)) * (u+2*(216*b s)) at hh
    rw [he] at hh
    linarith
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hg := QPLiveMBorn.sum_guard_bound_F3 (P := P) (q := q) j
  change (∑ s ∈ Finset.range j, 216 * b s) ≤ (3672 / 7 : ℝ) * (QPConstEx.parT.a j : ℝ) at hg
  have hn := QPLiveMBornSum.sum_negative j
  have hp := QPLiveMBornSum.sum_positive j
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.range j) => hterm s)
  push_cast
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  change (∑ s ∈ Finset.range j, 216 * b s) ≤ _ at hg
  change (∑ s ∈ Finset.range j, (216/10^16:ℝ) * (b s)^(-(3:ℝ)/10)) ≤ _ at hn
  change (∑ s ∈ Finset.range j, (2*216^2/10^16:ℝ) * (b s)^((7:ℝ)/10)) ≤ _ at hp
  have hm := mul_le_mul_of_nonneg_right hn hu
  change _ ≤ 525 * (QPConstEx.parT.a j : ℝ) + (1/10^12:ℝ) * u
  linarith

end QPLiveM

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPLiveMBorn
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem sum_guard_bound_F3g {P : ImbrieModel.DisorderLaw} {q : QXFinal3.Par} (j : ℕ) :
    ∑ s ∈ range j, 216 * (((QXFinal3.F3g Crec P q).par.a (s + 1) : ℕ) : ℝ) ≤
      (3672 / 7 : ℝ) * ((QXFinal3.F3g Crec P q).par.a j : ℝ) := by
  apply sum_guard_bound (a := fun k => ((QXFinal3.F3g Crec P q).par.a k : ℝ))
  refine ⟨?_, by norm_num, ?_⟩
  · intro k
    exact_mod_cast (QXFinal3.F3g Crec P q).par.a_pos k
  · intro k
    have h := (QXFinal3.F3g Crec P q).par.lo_ratio k
    have he : (QXFinal3.F3g Crec P q).par.qm = 17 / 10 := QPConstEx.parT_qm
    rw [he] at h
    exact h

end QPLiveMBorn
namespace QPLiveM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem bornRunR_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    BornRunR (QXFinal3.F3g Crec P q) γ 525 (1 / 10 ^ 12) := by
  intro L ω hω _ j U
  let b : ℕ → ℝ := fun s => ((QPConstEx.parT.a (s+1) : ℕ) : ℝ)
  let u : ℝ := (QPBXT.ivOf U).len
  have hb : ∀ s, 1 ≤ b s := by
    intro s
    dsimp [b]
    exact_mod_cast (show 1 ≤ QPConstEx.parT.a (s+1) from QPConstEx.parT.a_pos (s+1))
  have hterm : ∀ s, ((runsMeet (newCells (QXFinal3.F3g Crec P q) γ ω L s) U).card : ℝ) ≤
      216*b s + (216/10^16 : ℝ) * (b s)^(-(3:ℝ)/10) * u +
        (2*216^2/10^16 : ℝ) * (b s)^((7:ℝ)/10) := by
    intro s
    obtain ⟨S, hN, hs, hsep⟩ := QPLiveMBornGeom.birth_family_F3g hγ hω L s
    have hpow : b s ≤ (b s)^(13/10:ℝ) := by
      calc b s = (b s)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (b s)^(13/10:ℝ) := Real.rpow_le_rpow_of_exponent_le (hb s) (by norm_num)
    have hbpos : 0 < b s := lt_of_lt_of_le (by norm_num) (hb s)
    have hg : 0 < (10^16:ℝ) * (b s)^(13/10:ℝ) := by positivity
    have hw : 0 ≤ 216 * b s := by positivity
    have hgw : 2 * (216 * b s) ≤ (10^16:ℝ) * (b s)^(13/10:ℝ) := by nlinarith
    change ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ 216 * b s at hs
    change ∀ p ∈ S, ∀ q' ∈ S, p ≠ q' → (10^16:ℝ) * (b s)^(13/10:ℝ) < (p.iv.gap q'.iv : ℝ) at hsep
    have hs' : ∀ p ∈ S, p.iv.Sub p.guard ∧ (p.guard.len : ℝ) ≤ 216 * b s := by
      simpa [b] using hs
    have hsep' : ∀ p ∈ S, ∀ q' ∈ S, p ≠ q' →
        (10^16:ℝ) * (b s)^(13/10:ℝ) < (p.iv.gap q'.iv : ℝ) := by
      simpa [b] using hsep
    have hh := runsMeet_pack (U := U) hw hg hgw hN hs' hsep'
    have hn : 0 < b s := lt_of_lt_of_le (by norm_num) (hb s)
    have he1 : b s / (b s)^(13/10:ℝ) = (b s)^(-(3:ℝ)/10) := by
      rw [show (-(3:ℝ)/10) = 1 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_one]
    have he2 : (b s)^2 / (b s)^(13/10:ℝ) = (b s)^((7:ℝ)/10) := by
      rw [show ((7:ℝ)/10) = 2 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_two]
    have he : 216 * b s / (10^16 * (b s)^(13/10:ℝ)) * (u + 2*(216*b s)) =
        (216/10^16 : ℝ) * (b s)^(-(3:ℝ)/10) * u +
        (2*216^2/10^16 : ℝ) * (b s)^((7:ℝ)/10) := by
      rw [← he1, ← he2]
      ring
    change _ ≤ 216*b s + 216*b s / (10^16*(b s)^(13/10:ℝ)) * (u+2*(216*b s)) at hh
    rw [he] at hh
    linarith
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hg := QPLiveMBorn.sum_guard_bound_F3g (Crec := Crec) (P := P) (q := q) j
  change (∑ s ∈ Finset.range j, 216 * b s) ≤ (3672 / 7 : ℝ) * (QPConstEx.parT.a j : ℝ) at hg
  have hn := QPLiveMBornSum.sum_negative j
  have hp := QPLiveMBornSum.sum_positive j
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.range j) => hterm s)
  push_cast
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  change (∑ s ∈ Finset.range j, 216 * b s) ≤ _ at hg
  change (∑ s ∈ Finset.range j, (216/10^16:ℝ) * (b s)^(-(3:ℝ)/10)) ≤ _ at hn
  change (∑ s ∈ Finset.range j, (2*216^2/10^16:ℝ) * (b s)^((7:ℝ)/10)) ≤ _ at hp
  have hm := mul_le_mul_of_nonneg_right hn hu
  change _ ≤ 525 * (QPConstEx.parT.a j : ℝ) + (1/10^12:ℝ) * u
  linarith

end QPLiveM
