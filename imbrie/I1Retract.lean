import Mathlib.Analysis.Normed.Module.Basic

/-!
# I1Retract: the cap is a 2-Lipschitz retraction

Source: `imbrie/formal_run.md` §4 row 14 and `i1_bounds.md` 5.3: the cap `c_t = min(1, M_t/‖A_t‖)`,
`c_t = 1` at `A_t = 0`, and `A ↦ c(A) A` is the radial retraction onto the closed ball of radius
`M_t`, Lipschitz with constant `2` in any norm, across `‖A‖ = M_t` and at `0`
(`envelope_delta_audit.md` row 2 and §6: "the 2-Lipschitz retraction", a small Lean candidate).
-/

namespace I1Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cap: `1` on the ball of radius `M`, `M/‖A‖` outside. -/
noncomputable def cap (M : ℝ) (A : E) : ℝ := if ‖A‖ ≤ M then 1 else M / ‖A‖

/-- The radial retraction `A ↦ c(A) A`. -/
noncomputable def retr (M : ℝ) (A : E) : E := cap M A • A

omit [NormedSpace ℝ E] in
theorem cap_of_le {M : ℝ} {A : E} (h : ‖A‖ ≤ M) : cap M A = 1 := by
  simp only [cap, h, ↓reduceIte]

omit [NormedSpace ℝ E] in
theorem cap_of_lt {M : ℝ} {A : E} (h : M < ‖A‖) : cap M A = M / ‖A‖ := by
  simp only [cap, not_le.mpr h, ↓reduceIte]

omit [NormedSpace ℝ E] in
/-- `cap_eq_min` without the hypothesis `0 ≤ M`, which is not used. -/
theorem cap_eq_min_any (M : ℝ) {A : E} (hA : A ≠ 0) : cap M A = min 1 (M / ‖A‖) := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  by_cases h : ‖A‖ ≤ M
  · rw [cap_of_le h, min_eq_left ((one_le_div hpos).mpr h)]
  · rw [cap_of_lt (not_le.mp h), min_eq_right ((div_le_one hpos).mpr (not_le.mp h).le)]

-- The frozen hypothesis `hM` is not needed (`cap_eq_min_any`). Hence the linter option.
set_option linter.unusedVariables false in
omit [NormedSpace ℝ E] in
theorem cap_eq_min {M : ℝ} (hM : 0 ≤ M) {A : E} (hA : A ≠ 0) : cap M A = min 1 (M / ‖A‖) := by
  exact cap_eq_min_any M hA

omit [NormedSpace ℝ E] in
theorem cap_zero {M : ℝ} (hM : 0 ≤ M) : cap M (0 : E) = 1 := by
  exact cap_of_le (by rw [norm_zero]; exact hM)

omit [NormedSpace ℝ E] in
theorem cap_mem_Icc {M : ℝ} (hM : 0 ≤ M) (A : E) : cap M A ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ‖A‖ ≤ M
  · rw [cap_of_le h]
    exact ⟨zero_le_one, le_refl _⟩
  · have h' : M < ‖A‖ := not_le.mp h
    have hA : 0 < ‖A‖ := lt_of_le_of_lt hM h'
    rw [cap_of_lt h']
    exact ⟨div_nonneg hM hA.le, (div_le_one hA).mpr h'.le⟩

theorem retr_of_norm_le {M : ℝ} {A : E} (h : ‖A‖ ≤ M) : retr M A = A := by
  rw [retr, cap_of_le h, one_smul]

theorem norm_retr_le {M : ℝ} (hM : 0 ≤ M) (A : E) : ‖retr M A‖ ≤ M := by
  by_cases h : ‖A‖ ≤ M
  · rw [retr_of_norm_le h]
    exact h
  · have h' : M < ‖A‖ := not_le.mp h
    have hA : 0 < ‖A‖ := lt_of_le_of_lt hM h'
    have e : ‖retr M A‖ = M := by
      rw [retr, cap_of_lt h', norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM hA.le),
        div_mul_cancel₀ _ hA.ne']
    exact e.le

omit [NormedSpace ℝ E] in
/-- The variation of the cap, weighted by the norm of the second point, is at most the distance:
the estimate behind the constant `2`. -/
theorem abs_cap_sub_mul_le {M : ℝ} (hM : 0 ≤ M) (A B : E) :
    |cap M A - cap M B| * ‖B‖ ≤ ‖A - B‖ := by
  have hAB : |‖A‖ - ‖B‖| ≤ ‖A - B‖ := abs_norm_sub_norm_le A B
  have h1 : -‖A - B‖ ≤ ‖A‖ - ‖B‖ := (abs_le.mp hAB).1
  have h2 : ‖A‖ - ‖B‖ ≤ ‖A - B‖ := (abs_le.mp hAB).2
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  by_cases hA : ‖A‖ ≤ M
  · by_cases hB : ‖B‖ ≤ M
    · rw [cap_of_le hA, cap_of_le hB, sub_self, abs_zero, zero_mul]
      exact norm_nonneg _
    · have hB' : M < ‖B‖ := not_le.mp hB
      have hBpos : 0 < ‖B‖ := lt_of_le_of_lt hM hB'
      have hc : M / ‖B‖ ≤ 1 := (div_le_one hBpos).mpr hB'.le
      have e : (1 - M / ‖B‖) * ‖B‖ = ‖B‖ - M := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hBpos.ne']
      rw [cap_of_le hA, cap_of_lt hB', abs_of_nonneg (sub_nonneg.mpr hc), e]
      linarith
  · have hA' : M < ‖A‖ := not_le.mp hA
    have hApos : 0 < ‖A‖ := lt_of_le_of_lt hM hA'
    have hc : M / ‖A‖ ≤ 1 := (div_le_one hApos).mpr hA'.le
    have hc0 : 0 ≤ M / ‖A‖ := div_nonneg hM hApos.le
    by_cases hB : ‖B‖ ≤ M
    · have h3 : (1 - M / ‖A‖) * ‖B‖ ≤ (1 - M / ‖A‖) * ‖A‖ :=
        mul_le_mul_of_nonneg_left (hB.trans hA'.le) (sub_nonneg.mpr hc)
      have e : (1 - M / ‖A‖) * ‖A‖ = ‖A‖ - M := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hApos.ne']
      rw [cap_of_lt hA', cap_of_le hB, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc)]
      linarith
    · have hB' : M < ‖B‖ := not_le.mp hB
      have hBpos : 0 < ‖B‖ := lt_of_le_of_lt hM hB'
      have e : (M / ‖A‖ - M / ‖B‖) * ‖B‖ = M / ‖A‖ * (‖B‖ - ‖A‖) := by
        rw [sub_mul, div_mul_cancel₀ _ hBpos.ne', mul_sub, div_mul_cancel₀ _ hApos.ne']
      rw [cap_of_lt hA', cap_of_lt hB']
      calc |M / ‖A‖ - M / ‖B‖| * ‖B‖ = |(M / ‖A‖ - M / ‖B‖) * ‖B‖| := by
            rw [abs_mul, abs_of_nonneg hB0]
        _ = M / ‖A‖ * |‖B‖ - ‖A‖| := by rw [e, abs_mul, abs_of_nonneg hc0]
        _ ≤ 1 * |‖B‖ - ‖A‖| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |‖A‖ - ‖B‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖A - B‖ := hAB

/-- The retraction is `2`-Lipschitz in every normed space. -/
theorem norm_retr_sub_le {M : ℝ} (hM : 0 ≤ M) (A B : E) :
    ‖retr M A - retr M B‖ ≤ 2 * ‖A - B‖ := by
  have hc := cap_mem_Icc hM A
  have key := abs_cap_sub_mul_le hM A B
  have e : retr M A - retr M B = cap M A • (A - B) + (cap M A - cap M B) • B := by
    simp only [retr, smul_sub, sub_smul]
    abel
  calc ‖retr M A - retr M B‖ = ‖cap M A • (A - B) + (cap M A - cap M B) • B‖ := by rw [e]
    _ ≤ ‖cap M A • (A - B)‖ + ‖(cap M A - cap M B) • B‖ := norm_add_le _ _
    _ = cap M A * ‖A - B‖ + |cap M A - cap M B| * ‖B‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc.1]
    _ ≤ 1 * ‖A - B‖ + ‖A - B‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)) key
    _ = 2 * ‖A - B‖ := by ring

theorem lipschitzWith_retr {M : ℝ} (hM : 0 ≤ M) : LipschitzWith 2 (retr M : E → E) := by
  refine lipschitzWith_iff_norm_sub_le.2 fun A B => ?_
  have h := norm_retr_sub_le hM A B
  exact_mod_cast h

end I1Retract
