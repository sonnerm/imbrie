import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # QFGeoExpMax · exponent bookkeeping of the sum form W7 with the exit leg in MAX form

QA workflow, geo, round 3, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r3F.md` part B §B6. New file; no
existing file edited. Pure real arithmetic (Mathlib only).

`QFGeoExp.up_exp` (worker) takes the exit-leg sensitivity in the additive form `J ≤ A₁ ε^{160 P + v e}`. The S2
engine's envelope is a MAX: `ε^{u·max(max(p, P_b), φ)}` (`QPS2.env`), so what the exit-leg readout
(`QFGeoExit.read_exit_of_itemInv`) can deliver is `J ≤ A₁ ε^{160·max(P, κ e)}` with `κ` the rate of the spatial
floor. This file redoes the `up` bookkeeping for any exponent `X` with `(160 − s) P + (r/2) e ≤ X` and shows the
max form is one (`s = r/(2κ)`): the tag keeps `160 − r/(2κ)` per unit instead of `160`.

* `up_exp_gen`: `r d/2 + η (P+1) + a ≤ X + w dq` from `(160 − s) P + (r/2) e ≤ X`, `d ≤ dq + j + e`,
  `j ≤ 216 P`, `P ≥ 40`, `w ≥ r/2`, `η + a ≤ (160 − s − 108 r − η)·40`.
* `exit_max`: `(160 − r/(2κ)) P + (r/2) e ≤ 160·max(P, κ e)` for `0 < κ`, `0 ≤ r ≤ 320 κ`.
* `up_exp_max`: the two together.
* `up_prod_max`: the product bound `J · M ≤ A ε^{r d/2} ε^{η (P+1)}` from `J ≤ A₁ ε^{160·max(P, κ e)}`,
  `M ≤ A₂ ε^{w dq}`.
-/

namespace QFGeoExpMax

/-- The `up` bookkeeping at any exit exponent `X ≥ (160 − s) P + (r/2) e`. -/
theorem up_exp_gen (P e dq j d r η a w s X : ℝ) (hP : 40 ≤ P) (hdq : 0 ≤ dq)
    (hj : j ≤ 216 * P) (hd : d ≤ dq + j + e) (hr : 0 ≤ r) (hw : r / 2 ≤ w)
    (hX : (160 - s) * P + r / 2 * e ≤ X)
    (hη : 0 ≤ 160 - s - 108 * r - η) (hnum : η + a ≤ (160 - s - 108 * r - η) * 40) :
    r * (d / 2) + η * (P + 1) + a ≤ X + w * dq := by
  have h1 : r * (d / 2) ≤ r * ((dq + j + e) / 2) := mul_le_mul_of_nonneg_left (by linarith) hr
  have h2 : r * j ≤ r * (216 * P) := mul_le_mul_of_nonneg_left hj hr
  have h3 : r / 2 * dq ≤ w * dq := mul_le_mul_of_nonneg_right hw hdq
  have h5 : (160 - s - 108 * r - η) * 40 ≤ (160 - s - 108 * r - η) * P :=
    mul_le_mul_of_nonneg_left hP hη
  linarith [h1, h2, h3, h5]

/-- The max form of the exit exponent dominates the additive form with the tag rate `160 − r/(2κ)`. -/
theorem exit_max (P e r κ : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (hrκ : r ≤ 320 * κ) :
    (160 - r / (2 * κ)) * P + r / 2 * e ≤ 160 * max P (κ * e) := by
  have h2κ : 0 < 2 * κ := by positivity
  have ht0 : 0 ≤ r / (2 * κ) := div_nonneg hr h2κ.le
  have ht1 : r / (2 * κ) ≤ 160 := by
    rw [div_le_iff₀ h2κ]
    linarith
  have h1 : (160 - r / (2 * κ)) * P ≤ (160 - r / (2 * κ)) * max P (κ * e) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h2 : r / (2 * κ) * (κ * e) ≤ r / (2 * κ) * max P (κ * e) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
  have e2 : r / (2 * κ) * (κ * e) = r / 2 * e := by
    field_simp
  linarith

/-- The `up` bookkeeping with the exit leg in max form at the floor rate `κ`. -/
theorem up_exp_max (P e dq j d r η a w κ : ℝ) (hP : 40 ≤ P) (hdq : 0 ≤ dq)
    (hj : j ≤ 216 * P) (hd : d ≤ dq + j + e) (hκ : 0 < κ) (hr : 0 ≤ r) (hrκ : r ≤ 320 * κ)
    (hw : r / 2 ≤ w)
    (hη : 0 ≤ 160 - r / (2 * κ) - 108 * r - η)
    (hnum : η + a ≤ (160 - r / (2 * κ) - 108 * r - η) * 40) :
    r * (d / 2) + η * (P + 1) + a ≤ 160 * max P (κ * e) + w * dq :=
  up_exp_gen P e dq j d r η a w (r / (2 * κ)) _ hP hdq hj hd hr hw (exit_max P e r κ hκ hr hrκ) hη hnum

/-- The product bound with the exit leg in max form. -/
theorem up_prod_max {ε A1 A2 A J M P e dq j d r η a w κ : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hM0 : 0 ≤ M) (hA1 : 0 ≤ A1) (hA0 : 0 ≤ A)
    (hJ : J ≤ A1 * ε ^ (160 * max P (κ * e))) (hM : M ≤ A2 * ε ^ (w * dq))
    (hA : A1 * A2 ≤ A * ε ^ (-a))
    (hP : 40 ≤ P) (hdq : 0 ≤ dq) (hj : j ≤ 216 * P) (hd : d ≤ dq + j + e) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hrκ : r ≤ 320 * κ) (hw : r / 2 ≤ w)
    (hη : 0 ≤ 160 - r / (2 * κ) - 108 * r - η)
    (hnum : η + a ≤ (160 - r / (2 * κ) - 108 * r - η) * 40) :
    J * M ≤ A * ε ^ (r * (d / 2)) * ε ^ (η * (P + 1)) := by
  have hE := up_exp_max P e dq j d r η a w κ hP hdq hj hd hκ hr hrκ hw hη hnum
  have hX : 0 ≤ ε ^ (160 * max P (κ * e)) := Real.rpow_nonneg h0.le _
  have step1 : J * M ≤ (A1 * ε ^ (160 * max P (κ * e))) * (A2 * ε ^ (w * dq)) :=
    mul_le_mul hJ hM hM0 (mul_nonneg hA1 hX)
  have step2 : (A1 * ε ^ (160 * max P (κ * e))) * (A2 * ε ^ (w * dq)) =
      (A1 * A2) * ε ^ (160 * max P (κ * e) + w * dq) := by
    rw [Real.rpow_add h0]; ring
  have step3 : (A1 * A2) * ε ^ (160 * max P (κ * e) + w * dq) ≤
      (A * ε ^ (-a)) * ε ^ (160 * max P (κ * e) + w * dq) :=
    mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg h0.le _)
  have step4 : (A * ε ^ (-a)) * ε ^ (160 * max P (κ * e) + w * dq) =
      A * ε ^ (-a + (160 * max P (κ * e) + w * dq)) := by
    rw [Real.rpow_add h0 (-a)]; ring
  have step5 : ε ^ (-a + (160 * max P (κ * e) + w * dq)) ≤ ε ^ (r * (d / 2) + η * (P + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have key : J * M ≤ A * ε ^ (r * (d / 2) + η * (P + 1)) := by
    calc J * M ≤ _ := step1
      _ = _ := step2
      _ ≤ _ := step3
      _ = _ := step4
      _ ≤ _ := mul_le_mul_of_nonneg_left step5 hA0
  rw [Real.rpow_add h0] at key
  rw [mul_assoc]; exact key

end QFGeoExpMax
