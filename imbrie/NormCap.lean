import Mathlib

/-!
# A 2-Lipschitz norm cap

On a real normed space, `cap M A = c (‖A‖ / M) • A` with the piecewise-linear profile
`c t = 1` (`t ≤ 1`), `2 - t` (`1 ≤ t ≤ 2`), `0` (`t ≥ 2`).  It is `2`-Lipschitz for every `M > 0`,
and `2` cannot be replaced by `1` (witness in `ℝ`).
-/

namespace ImbrieModel.NormCap

/-- The cap profile. -/
noncomputable def c (t : ℝ) : ℝ := max 0 (min 1 (2 - t))

lemma c_of_le_one {t : ℝ} (h : t ≤ 1) : c t = 1 := by
  unfold c
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma c_of_two_le {t : ℝ} (h : 2 ≤ t) : c t = 0 := by
  unfold c
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma c_mid {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : c t = 2 - t := by
  unfold c
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma c_nonneg (t : ℝ) : 0 ≤ c t := le_max_left _ _

lemma c_le_one (t : ℝ) : c t ≤ 1 := by
  unfold c
  exact max_le (by norm_num) (min_le_left _ _)

/-- `t * c t ≤ 1` for `t ≥ 0`. -/
lemma mul_c_le_one (t : ℝ) : t * c t ≤ 1 := by
  rcases le_or_gt t 1 with h1 | h1
  · rw [c_of_le_one h1]; linarith
  rcases le_or_gt t 2 with h2 | h2
  · rw [c_mid h1.le h2]; nlinarith [sq_nonneg (t - 1)]
  · rw [c_of_two_le h2.le]; norm_num

/-- The key real inequality, for `0 ≤ b ≤ a` and `a - b ≤ d`. -/
lemma key {a b d : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hd : a - b ≤ d) :
    c a * d + b * (c b - c a) ≤ 2 * d := by
  have hd0 : 0 ≤ d := by linarith
  rcases le_or_gt b 1 with hb1 | hb1
  · rw [c_of_le_one hb1]
    rcases le_or_gt a 1 with ha1 | ha1
    · rw [c_of_le_one ha1]; linarith
    rcases le_or_gt a 2 with ha2 | ha2
    · rw [c_mid ha1.le ha2]
      nlinarith [mul_nonneg hb (sub_nonneg.2 ha1.le), mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 ha1.le),
        mul_nonneg (sub_nonneg.2 ha1.le) hd0]
    · rw [c_of_two_le ha2.le]; linarith
  rcases le_or_gt b 2 with hb2 | hb2
  · rw [c_mid hb1.le hb2]
    rcases le_or_gt a 2 with ha2 | ha2
    · rw [c_mid (by linarith) ha2]
      nlinarith [mul_nonneg hb (sub_nonneg.2 hd), mul_nonneg (sub_nonneg.2 hba) hd0,
        mul_nonneg (sub_nonneg.2 hb2) hd0, mul_nonneg hb hd0]
    · rw [c_of_two_le ha2.le]
      nlinarith [mul_nonneg hb (sub_nonneg.2 hb2), mul_nonneg (sub_nonneg.2 hb2) (sub_nonneg.2 hd)]
  · rw [c_of_two_le hb2.le, c_of_two_le (by linarith)]; linarith

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norm cap at level `M`. -/
noncomputable def cap (M : ℝ) (A : V) : V := c (‖A‖ / M) • A

theorem norm_cap_le {M : ℝ} (hM : 0 < M) (A : V) : ‖cap M A‖ ≤ M := by
  unfold cap
  rw [norm_smul, Real.norm_of_nonneg (c_nonneg _)]
  have h := mul_c_le_one (‖A‖ / M)
  have e : c (‖A‖ / M) * ‖A‖ = (‖A‖ / M * c (‖A‖ / M)) * M := by field_simp
  rw [e]
  nlinarith

theorem cap_eq_self {M : ℝ} (hM : 0 < M) {A : V} (hA : ‖A‖ ≤ M) : cap M A = A := by
  unfold cap
  rw [c_of_le_one ((div_le_one hM).2 hA), one_smul]

theorem cap_eq_zero {M : ℝ} (hM : 0 < M) {A : V} (hA : 2 * M ≤ ‖A‖) : cap M A = 0 := by
  unfold cap
  rw [c_of_two_le (by rw [le_div_iff₀ hM]; linarith), zero_smul]

lemma norm_cap_sub_le_aux {M : ℝ} (hM : 0 < M) {A B : V} (h : ‖B‖ ≤ ‖A‖) :
    ‖cap M A - cap M B‖ ≤ 2 * ‖A - B‖ := by
  set a := ‖A‖ / M with ha
  set b := ‖B‖ / M with hb
  have hb0 : 0 ≤ b := div_nonneg (norm_nonneg B) hM.le
  have hba : b ≤ a := by rw [ha, hb]; exact div_le_div_of_nonneg_right h hM.le
  have hdiff : a - b ≤ ‖A - B‖ / M := by
    rw [ha, hb, ← sub_div]
    gcongr
    exact norm_sub_norm_le A B
  have hk := key hb0 hba hdiff
  have hdec : cap M A - cap M B = c a • (A - B) + (c a - c b) • B := by
    unfold cap
    rw [smul_sub, sub_smul]
    abel
  have hBn : ‖B‖ = b * M := by rw [hb]; field_simp
  have hcab : c a ≤ c b := by
    rcases le_or_gt b 1 with hb1 | hb1
    · rw [c_of_le_one hb1]; exact c_le_one a
    rcases le_or_gt b 2 with hb2 | hb2
    · rw [c_mid hb1.le hb2]
      rcases le_or_gt a 2 with ha2 | ha2
      · rw [c_mid (by linarith) ha2]; linarith
      · rw [c_of_two_le ha2.le]; linarith
    · rw [c_of_two_le hb2.le, c_of_two_le (by linarith)]
  calc ‖cap M A - cap M B‖
      ≤ ‖c a • (A - B)‖ + ‖(c a - c b) • B‖ := by rw [hdec]; exact norm_add_le _ _
    _ = c a * ‖A - B‖ + (c b - c a) * (b * M) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (c_nonneg _), Real.norm_eq_abs,
          abs_of_nonpos (by linarith), hBn]
        ring
    _ = M * (c a * (‖A - B‖ / M) + b * (c b - c a)) := by field_simp
    _ ≤ M * (2 * (‖A - B‖ / M)) := by gcongr
    _ = 2 * ‖A - B‖ := by field_simp

theorem norm_cap_sub_le {M : ℝ} (hM : 0 < M) (A B : V) :
    ‖cap M A - cap M B‖ ≤ 2 * ‖A - B‖ := by
  rcases le_total ‖B‖ ‖A‖ with h | h
  · exact norm_cap_sub_le_aux hM h
  · rw [norm_sub_rev, norm_sub_rev A B]; exact norm_cap_sub_le_aux hM h

theorem lipschitzWith_cap {M : ℝ} (hM : 0 < M) : LipschitzWith 2 (cap (V := V) M) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  simpa [dist_eq_norm] using norm_cap_sub_le hM A B

/-- The constant `2` cannot be replaced by `1` (even in `ℝ`, with `M = 1`). -/
theorem not_one_lipschitz :
    ‖cap (1 : ℝ) (3 / 2 : ℝ) - cap (1 : ℝ) (2 : ℝ)‖ > ‖(3 / 2 : ℝ) - 2‖ := by
  have h1 : cap (1 : ℝ) (3 / 2 : ℝ) = 3 / 4 := by
    unfold cap
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num), div_one, c_mid (by norm_num) (by norm_num)]
    norm_num
  have h2 : cap (1 : ℝ) (2 : ℝ) = 0 := cap_eq_zero one_pos (by norm_num)
  rw [h1, h2]
  norm_num [Real.norm_eq_abs, abs_of_pos, abs_of_neg]

theorem not_lipschitzWith_one : ¬ LipschitzWith 1 (cap (V := ℝ) 1) := by
  intro h
  have := h.dist_le_mul (3 / 2 : ℝ) 2
  have h1 := not_one_lipschitz
  simp only [dist_eq_norm, NNReal.coe_one, one_mul] at this
  linarith

end ImbrieModel.NormCap
