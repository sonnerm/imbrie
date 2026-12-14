import imbrie.QPT2Moment

/-! # QPT1PriceRow · the price of one Type I row from a transversality certificate (T1B, (c))

Round QA, wave 2, package T1B; log `QP_T1B_log.md`. Paper source: `CP2_Event_Prices.md` (CP2-P)
§4, (4.1)–(4.7).

A **transversality certificate** (`RowCert`) for an event `E` at window `t` and slope `s` is: a
nonempty block `S` of the coordinates `T` of the key box, a domain `D` and a scalar `F` on the
local input `x_T`, such that `E` lies in `{x_T ∈ D, |F x_T| ≤ t}` (CP2-P (2.3): the row is a
`T`-cylinder over a local scalar, **this is where Lemma RL's values are consumed**) and `F`
expands at rate `s` along the dilations of `S` on `D` (`SLRadial.Expands`; CP2-P (4.1) for a free
label with `S = {h_j}`, `s = 1`; (4.5) for a pure-core row with `S` the coordinates of `Q_B`,
`s = (1 − η₀) ε^{κ_B m}`; this is CP's derivative package DR (8.3), (4.4), in the difference form
that the radial argument consumes — `SLRadial.expands_of_split` derives it from DR's split
`F = Λ + G`).

`law_le_of_cert` is the probability half of (c), proved: the radial window bound
(`SLRadial.law_window_le`, cube-polar coordinates on the block) for the product law of the
coordinates (`QPT2Moment.law_sample`),

  `law E ≤ |T| (2ρ₀)^{|T|} · 2t/s`.

Both CP2-P cases (4.2) and (4.6) are instances (the free-label case with a weaker prefactor
`|T| (2ρ₀)^{|T|}` in place of `ρ₀`; this changes only `E_I`).
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QPT1PriceRow
open ImbrieModel

/-- **A transversality certificate** for `E` on the coordinates `T`, window `t`, slope `s`. -/
structure RowCert (T : Finset (ℤ × Fin 3)) (E : Set Disorder) (t s : ℝ) where
  /-- the dilated block (a free label's field coordinate, or the coordinates of `Q_B`) -/
  S : Finset T
  S_nonempty : S.Nonempty
  /-- the enlarged local domain (hard conditions, and the angular gap test for a core) -/
  D : Set (T → ℝ)
  /-- the local transition function `F_r` of the row (CP2-P (2.2)) -/
  F : (T → ℝ) → ℝ
  /-- DR in radial form: `F` expands at rate `s` along the dilations of `S` on `D` -/
  exp : SLRadial.Expands S D F s
  meas : MeasurableSet {x | x ∈ D ∧ |F x - 0| ≤ t}
  /-- the row lies in the local window (RL values + CP2-P (2.3)) -/
  sub : E ⊆ QPT2Moment.sample T ⁻¹' {x | x ∈ D ∧ |F x - 0| ≤ t}

/-- **The price of a certified row**: `law E ≤ |T| (2ρ₀)^{|T|} · 2t/s`. -/
theorem law_le_of_cert (P : DisorderLaw) {T : Finset (ℤ × Fin 3)} {E : Set Disorder} {t s : ℝ}
    (hs : 0 < s) (c : RowCert T E t s) :
    law P E ≤ ENNReal.ofReal (T.card * (2 * (P.densityBound : ℝ)) ^ T.card * (2 * t / s)) := by
  have hpre := (QPT2Moment.law_sample P T).measure_preimage c.meas.nullMeasurableSet
  have hw := SLRadial.law_window_le P (fun k : T => k.1) c.S c.S_nonempty c.D c.F 0 hs c.exp c.meas
  have hcard : (c.S.card : ℝ≥0∞) ≤ T.card := by
    have : c.S.card ≤ T.card := by
      calc c.S.card ≤ Fintype.card T := Finset.card_le_univ _
        _ = T.card := Fintype.card_coe T
    exact_mod_cast this
  calc law P E ≤ law P (QPT2Moment.sample T ⁻¹' {x | x ∈ c.D ∧ |c.F x - 0| ≤ t}) :=
        measure_mono c.sub
    _ = Measure.pi (fun k : T => P.marginal k.1) {x | x ∈ c.D ∧ |c.F x - 0| ≤ t} := hpre
    _ ≤ c.S.card * (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card T * ENNReal.ofReal (2 * t / s) := hw
    _ ≤ T.card * (2 * (P.densityBound : ℝ≥0∞)) ^ T.card * ENNReal.ofReal (2 * t / s) := by
        rw [Fintype.card_coe]; gcongr
    _ = ENNReal.ofReal (T.card * (2 * (P.densityBound : ℝ)) ^ T.card * (2 * t / s)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

end QPT1PriceRow
