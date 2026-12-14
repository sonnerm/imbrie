import imbrie.QPLiveMBornGeom
import imbrie.QPLiveMBornSum
import imbrie.QPLiveMChron
import imbrie.QPLiveMPack
import imbrie.QPConstExGeom
import imbrie.QPT2Cover
import imbrie.QPBXTermsCRun
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix
import imbrie.QPLiveMRed
import imbrie.QXFinal3

/-!
# The total birth mass at the actual capped-shell scale

The clock sequence is fixed. The floor in its recurrence costs at most four
units after multiplication by five. Summing this error over clocks is cheap
relative to the first scale and the last scale. This lets the packing argument
of `QPLiveMBorn` use 271 per grade without changing the schedule or the guards.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPT2Cover QPBXTC QPBXEncF QPBXEncFChk QPLiveM QXFinal3

namespace QAEncoder

open QPConstEx in
private theorem clock_floor (j : ℕ) : 3 * (j : ℝ)^2 + 40 ≤ (aT (j+1) : ℝ) := by
  induction j with
  | zero => norm_num [aT_one]
  | succ j ih =>
    push_cast
    nlinarith [(aT_ratio (j+1)).1, sq_nonneg ((j : ℝ) - 3 / 2)]

open QPConstEx in
private theorem guard_telescope (j : ℕ) :
    (∑ s ∈ range j, 216 * (aT (s+1) : ℝ)) + 10800 ≤
      270 * (aT (j+1) : ℝ) + 216 * j := by
  induction j with
  | zero => norm_num [aT_one]
  | succ j ih =>
    have h : 9 * aT (j+1) ≤ 5 * aT (j+2) + 4 := by
      rw [aT_succ_succ]
      omega
    have hr : (9 : ℝ) * aT (j+1) ≤ 5 * aT (j+2) + 4 := by exact_mod_cast h
    rw [sum_range_succ]
    push_cast
    linarith

/-- The leading term of the guard packing, measured against the next scale. -/
theorem guard_sum (j : ℕ) :
    (∑ s ∈ range j, 216 * (QPConstEx.parT.a (s+1) : ℝ)) ≤
      (541/2 : ℝ) * QPConstEx.parT.a (j+1) := by
  simp only [QPConstEx.parT_a]
  nlinarith [guard_telescope j, clock_floor j, sq_nonneg ((j : ℝ) - 72)]

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ}
local notation "F" => (F3g Crec) P q

/-- Run packing at the next scale, valid for every window in a unit-box sample. -/
theorem birth_run (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) (U : Finset (Fin L)) :
    ((∑ s ∈ range j, (runsMeet (newCells F γ ω L s) U).card : ℕ) : ℝ) ≤
      (3793/14 : ℝ) * QPConstEx.parT.a (j+1) + (1/10^12:ℝ) * (QPBXT.ivOf U).len := by
  let b (s : ℕ) : ℝ := QPConstEx.parT.a (s+1)
  let u : ℝ := (QPBXT.ivOf U).len
  have pointwise (s : ℕ) : ((runsMeet (newCells F γ ω L s) U).card : ℝ) ≤
      216 * b s + (216/10^16 : ℝ) * (b s)^(-(3:ℝ)/10) * u +
        (2*216^2/10^16 : ℝ) * (b s)^((7:ℝ)/10) := by
    obtain ⟨S, hN, hs, hsep⟩ := QPLiveMBornGeom.birth_family_F3g hγ hω L s
    have hb : 1 ≤ b s := by
      dsimp only [b]
      exact_mod_cast (show 1 ≤ QPConstEx.parT.a (s+1) from QPConstEx.parT.a_pos _)
    have hn : 0 < b s := by linarith
    have hpow : b s ≤ (b s)^(13/10:ℝ) := by
      calc b s = (b s)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (b s)^(13/10:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    have hw : 0 ≤ 216 * b s := by positivity
    have hg : 0 < (10^16:ℝ) * (b s)^(13/10:ℝ) := by positivity
    have hgw : 2 * (216 * b s) ≤ (10^16:ℝ) * (b s)^(13/10:ℝ) := by linarith
    have hh := runsMeet_pack (U := U) hw hg hgw hN hs hsep
    have he1 : b s / (b s)^(13/10:ℝ) = (b s)^(-(3:ℝ)/10) := by
      rw [show (-(3:ℝ)/10) = 1 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_one]
    have he2 : (b s)^2 / (b s)^(13/10:ℝ) = (b s)^((7:ℝ)/10) := by
      rw [show ((7:ℝ)/10) = 2 - 13/10 by norm_num, Real.rpow_sub hn, Real.rpow_two]
    apply hh.trans_eq
    rw [← he1, ← he2]
    dsimp only [u]
    ring
  have ht := sum_le_sum (fun s (_ : s ∈ range j) => pointwise s)
  simp only [sum_add_distrib, ← Finset.sum_mul] at ht
  have hn := mul_le_mul_of_nonneg_right (QPLiveMBornSum.sum_negative j)
    (show 0 ≤ u from Nat.cast_nonneg _)
  have hp := QPLiveMBornSum.sum_positive j
  have hm : (QPConstEx.parT.a j : ℝ) ≤ QPConstEx.parT.a (j+1) := by
    exact_mod_cast (QPConstEx.aT_lt_succ j).le
  rw [Nat.cast_sum]
  apply ht.trans
  dsimp only [b, u] at *
  linarith only [guard_sum j, hn, hp, hm]

/-- The whole-run mass of a physical capped shell, including runs extending
past the tracked root window. -/
theorem tracked_birth_mass (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder}
    (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) :
    ∑ s ∈ range j, (runsMeet (newCells F γ ω L s)
      (rootS (texShellAtC F γ ω L j i t))).card ≤ 271 * grade F γ ω L j i := by
  have hb := birth_run hγ hf.1 j (rootS (texShellAtC F γ ω L j i t))
  have hw := rootWinR_F3_549g hγ L ω j i t hf
  have h := QXFinal.legal_X P.densityBound hγ
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key F γ ω L j i) = ((F).P γ).a (j + 1) := rfl
  rw [he, h.sched.a] at hgr
  have hs : (QPConstEx.parT.a (j+1) : ℝ) ≤ grade F γ ω L j i := by
    exact_mod_cast hgr
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hb, hw, hs, hn]

end QAEncoder

end
