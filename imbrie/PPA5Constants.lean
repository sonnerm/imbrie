import imbrie.PPDefs

namespace PP.A5Constants

theorem p_pos (par : RegParams) : 0 < par.p := by linarith [par.p_gt]

theorem qm_pos (par : RegParams) : 0 < par.qm := by linarith [par.qm_gt]

theorem qm_le_qp (par : RegParams) : par.qm ≤ par.qp := by
  have h0 := par.lo_ratio 0
  have h1 := par.hi_ratio 0
  have hp : (0 : ℝ) < par.a 0 := by exact_mod_cast par.a_pos 0
  have : par.qm * (par.a 0 : ℝ) ≤ par.qp * par.a 0 := h0.trans h1
  exact le_of_mul_le_mul_right this hp

theorem one_lt_qp (par : RegParams) : 1 < par.qp :=
  lt_of_lt_of_le par.qm_gt (qm_le_qp par)

theorem qp_pos (par : RegParams) : 0 < par.qp := by linarith [one_lt_qp par]

theorem K0_pos (par : RegParams) : 0 < par.K0 := by
  have := par.K0_ge
  have h := one_lt_qp par
  unfold sCells at this
  push_cast at this
  linarith

theorem D0_pos (par : RegParams) : 0 < par.D0 := by
  have := par.D0_gt
  have := K0_pos par
  have := qp_pos par
  linarith

theorem C0_pos (par : RegParams) : 0 < par.C0 := by
  have := par.C0_eq
  have := D0_pos par
  have := qp_pos par
  unfold sCells at *
  push_cast at *
  linarith

theorem one_sub_inv_qm_pos (par : RegParams) : 0 < 1 - 1 / par.qm := by
  have h := par.qm_gt
  have : 1 / par.qm < 1 := by
    rw [div_lt_one (qm_pos par)]; exact h
  linarith

theorem G_pos (par : RegParams) : 0 < par.G := by
  have h := par.G_ge
  have : 0 < 2 * par.C0 / (1 - 1 / par.qm) :=
    div_pos (by linarith [C0_pos par]) (one_sub_inv_qm_pos par)
  linarith

theorem A_pos (par : RegParams) : 0 < par.A := by
  have := par.A_gt
  have := G_pos par
  linarith

theorem deltaCut_gt (par : RegParams) : par.qp + 1 < par.deltaCut := by
  have := par.D0_gt
  unfold RegParams.deltaCut
  linarith

theorem deltaCut_pos (par : RegParams) : 0 < par.deltaCut := by
  have := deltaCut_gt par
  have := qp_pos par
  linarith

theorem qm_rpow_neg_lt_one (par : RegParams) : par.qm ^ (-par.p) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg par.qm_gt (by linarith [p_pos par])

theorem one_sub_qm_rpow_pos (par : RegParams) : 0 < 1 - par.qm ^ (-par.p) := by
  linarith [qm_rpow_neg_lt_one par]

theorem Hexc_pos (par : RegParams) : 0 < par.Hexc := by
  unfold RegParams.Hexc
  exact div_pos (by linarith [A_pos par, G_pos par]) (one_sub_qm_rpow_pos par)

theorem A_le_Ageom (par : RegParams) : par.A ≤ par.Ageom := by
  unfold RegParams.Ageom
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem constants (par : RegParams) :
    par.qp + 1 < par.deltaCut ∧ 0 < par.Hexc ∧ par.A ≤ par.Ageom ∧
    ∀ (a m m' : ℝ), 0 < a → a / par.qp < m → a / par.qp < m' →
      (par.A + 2 * par.G + par.Hexc + 10) * a ^ par.p ≤ par.Ageom * (min m m') ^ par.p := by
  refine ⟨deltaCut_gt par, Hexc_pos par, A_le_Ageom par, ?_⟩
  intro a m m' ha hm hm'
  have hqp := qp_pos par
  have hp := p_pos par
  have hmin : a / par.qp < min m m' := lt_min hm hm'
  have hapos : 0 < a / par.qp := div_pos ha hqp
  have h1 : (a / par.qp) ^ par.p ≤ (min m m') ^ par.p :=
    Real.rpow_le_rpow hapos.le hmin.le hp.le
  rw [Real.div_rpow ha.le hqp.le] at h1
  have hqpp : 0 < par.qp ^ par.p := Real.rpow_pos_of_pos hqp _
  have hX : par.qp ^ par.p * (par.A + 2 * par.G + par.Hexc + 10) ≤ par.Ageom :=
    le_max_right _ _
  have hap : 0 < a ^ par.p := Real.rpow_pos_of_pos ha _
  have h2 : a ^ par.p ≤ par.qp ^ par.p * (min m m') ^ par.p := by
    rw [div_le_iff₀ hqpp] at h1
    linarith
  have hXpos : 0 < par.A + 2 * par.G + par.Hexc + 10 := by
    linarith [A_pos par, G_pos par, Hexc_pos par]
  calc (par.A + 2 * par.G + par.Hexc + 10) * a ^ par.p
      ≤ (par.A + 2 * par.G + par.Hexc + 10) * (par.qp ^ par.p * (min m m') ^ par.p) :=
        mul_le_mul_of_nonneg_left h2 hXpos.le
    _ = (par.qp ^ par.p * (par.A + 2 * par.G + par.Hexc + 10)) * (min m m') ^ par.p := by ring
    _ ≤ par.Ageom * (min m m') ^ par.p :=
        mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg (by
          exact (lt_min (by linarith : (0:ℝ) < m) (by linarith : (0:ℝ) < m')).le) _)

end PP.A5Constants
