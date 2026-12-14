import imbrie.QPConstExLegal

/-! # QPConstExCut · package CONST: the family with an extra basic cutoff

Round QA, package CONST, log `QP_CONST_log.md`. The basic range `γ_b = ε_b^{162}` of `FT ρ_0` is fixed
by the `ε`-rows of `LegalRunHyp` only. The `ν, C`-free rows that the price packages will need
(CP2 (7.2) = IZC row 10.26 for `pre_price`, CP2 (7.5) lines 1–2 for `band` through
`rpow_small`, CP2-I (27), (29) for CI-run) have no Lean statement yet. `FTc ρ_0 εx` is the same
family with the range cut further at `εx^{162}` (`εx > 0` any later threshold): `Consts` and
`LegalRunHyp` on the range hold for it as for `FT ρ_0` (`consts_c`, `legal_inRange_c`); nothing but
`γb` changes, so the run, the events and the deterministic half are those of `FT ρ_0`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QPConstEx

open ImbrieModel

/-- **The family with the extra cutoff `εx`**: `γ_b = min(ε_b, εx)^{162}`. -/
def FTc (ρ0 : ℝ≥0) (εx : ℝ) : QPRun.RuleFam := { FT ρ0 with γb := min (γbT ρ0) (εx ^ (162 : ℝ)) }

theorem FTc_γb_pos (ρ0 : ℝ≥0) {εx : ℝ} (hx : 0 < εx) : 0 < (FTc ρ0 εx).γb :=
  lt_min (γbT_pos ρ0) (Real.rpow_pos_of_pos hx _)

theorem inRange_of_c {ρ0 : ℝ≥0} {εx γ : ℝ} (h : (FTc ρ0 εx).InRange γ) : (FT ρ0).InRange γ :=
  ⟨h.1, lt_of_lt_of_le h.2 (min_le_left _ _)⟩

/-- In the cut range, `ε < εx` as well. -/
theorem eps_lt_x {ρ0 : ℝ≥0} {εx γ : ℝ} (hx : 0 < εx) (h : (FTc ρ0 εx).InRange γ) : epsOf γ < εx :=
  epsOf_lt hx (lt_of_lt_of_le h.2 (min_le_right _ _))

theorem consts_c (ρ0 : ℝ≥0) {εx : ℝ} (hx : 0 < εx) (P : DisorderLaw)
    (hρ : P.densityBound ≤ ρ0) : QPLadder.Consts MT (FTc ρ0 εx) P lamT := by
  have h := consts ρ0 P hρ
  exact
    { h with
      coupling := fun γ _ => PT_coupling γ
      eps_pos := fun γ hγ => epsOf_pos hγ.1
      gap_cutoff := by
        intro ν C hν hC
        obtain ⟨γ₀, h0, -, hg⟩ := h.gap_cutoff ν C hν hC
        exact ⟨min γ₀ (FTc ρ0 εx).γb, lt_min h0 (FTc_γb_pos ρ0 hx), min_le_right _ _,
          fun γ h1 h2 => hg γ h1 (lt_of_lt_of_le h2 (min_le_left _ _))⟩ }

theorem legal_inRange_c (ρ0 : ℝ≥0) {εx γ : ℝ} (hγ : (FTc ρ0 εx).InRange γ) :
    PX.FC.LegalRunHyp ((FTc ρ0 εx).P γ) (FTc ρ0 εx).par ((FTc ρ0 εx).n γ) 1 θT (19 / 20) KT :=
  legal_inRange ρ0 (inRange_of_c hγ)

end QPConstEx
