import imbrie.PPA3

/-!
# PPA7: Lemma N for bookings (`rule_spec.md` 3(b))

In a register with `WFReg par k` (before `Strong_k`): `≤ s n` consecutive cells with `n ≥ a_k` have
physical length `≤ C_ph n`; `≤ s p` cells with `p ≥ β′ a_k` have length `≤ C_ph p`; `≤ 10 s n` cells
with `n ≥ a_k` have length `≤ (C_org/q_+) n`.  `β′` is the (real) constant of 1.1 step 2 with
`0 < β′ ≤ 1` (the proof uses only these two inequalities; `β′ > 5/6` is not needed here).
-/

namespace PP

/-- **A7** (3(b), Lemma N and 3.b.3; the three bounds follow from (U) of A3).
`C_ph ≥ (4/3)(s + G/(q_- β′))`; the third bound is `|I| ≤ (C_org/q_+) n` with
`C_org = (4/3)(10 s + G/q_-) q_+`. -/
theorem A7_lemmaN (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (β' Cph : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((sCells : ℝ) + par.G / (par.qm * β')) ≤ Cph)
    (I : Iv) (hI : UnionOfCells R.cells I) :
    (∀ n : ℕ, par.a (k + 1) ≤ n → qcount R.cells I ≤ sCells * n → (I.len : ℝ) ≤ Cph * n) ∧
    (∀ m : ℕ, β' * par.a (k + 1) ≤ (m : ℝ) → qcount R.cells I ≤ sCells * m →
        (I.len : ℝ) ≤ Cph * m) ∧
    (∀ n : ℕ, par.a (k + 1) ≤ n → qcount R.cells I ≤ 10 * sCells * n →
        (I.len : ℝ) ≤ par.Corg / par.qp * n) := by
  have hU := A3_U par k R hWF I hI
  have hG := PP.A5Constants.G_pos par
  have hqm := PP.A5Constants.qm_pos par
  have hqp := PP.A5Constants.qp_pos par
  have hGq : 0 < par.G / par.qm := div_pos hG hqm
  have hGqb : par.G / par.qm ≤ par.G / (par.qm * β') :=
    div_le_div_of_nonneg_left hG.le (mul_pos hqm hβ0) (mul_le_of_le_one_right hqm.le hβ1)
  have hGe : par.G * par.a (k + 1) / par.qm = par.G / par.qm * par.a (k + 1) := by ring
  rw [hGe] at hU
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hd
    have hn' : (par.a (k + 1) : ℝ) ≤ n := by exact_mod_cast hn
    have hd' : (qcount R.cells I : ℝ) ≤ sCells * n := by exact_mod_cast hd
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : par.G / par.qm * par.a (k + 1) ≤ par.G / par.qm * n :=
      mul_le_mul_of_nonneg_left hn' hGq.le
    have h2 : (sCells + par.G / par.qm) * (n : ℝ) ≤ (sCells + par.G / (par.qm * β')) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    have h3 : 4 / 3 * ((sCells + par.G / (par.qm * β')) * (n : ℝ)) ≤ Cph * n := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCph hn0
    linarith
  · intro m hm hd
    have hd' : (qcount R.cells I : ℝ) ≤ sCells * m := by exact_mod_cast hd
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : par.a (k + 1) ≤ (m : ℝ) / β' := by
      rw [le_div_iff₀ hβ0]; linarith
    have h2 : par.G / par.qm * par.a (k + 1) ≤ par.G / (par.qm * β') * m := by
      calc par.G / par.qm * par.a (k + 1) ≤ par.G / par.qm * ((m : ℝ) / β') :=
            mul_le_mul_of_nonneg_left h1 hGq.le
        _ = par.G / (par.qm * β') * m := by field_simp
    have h3 : 4 / 3 * ((sCells + par.G / (par.qm * β')) * (m : ℝ)) ≤ Cph * m := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCph hm0
    linarith
  · intro n hn hd
    have hn' : (par.a (k + 1) : ℝ) ≤ n := by exact_mod_cast hn
    have hd' : (qcount R.cells I : ℝ) ≤ 10 * sCells * n := by exact_mod_cast hd
    have h1 : par.G / par.qm * par.a (k + 1) ≤ par.G / par.qm * n :=
      mul_le_mul_of_nonneg_left hn' hGq.le
    have e : par.Corg / par.qp = 4 / 3 * (10 * sCells + par.G / par.qm) := by
      unfold RegParams.Corg
      field_simp
    rw [e]
    linarith

end PP
