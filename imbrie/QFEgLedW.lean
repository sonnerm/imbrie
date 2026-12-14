import imbrie.QFEgR6

/-! # `QFEgLedW`: the ledger for W7 at the constants of record (task `eg6-ledw`)

Proves `QFEgR6.LedW7Stmt` verbatim. The ledger is `ε := rule's ε`, `us := 1 + κ + 10`, `lam := 0`,
`A := ε^(-5)`, `Dbar := (1 + ε^δ)/(1 - ε^δ)`, `r := 1 + κ` with `κ = 1/400000`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MBL ImbrieModel QXFinal3

namespace QFEgLedW

theorem ledW7 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] : QFEgR6.LedW7Stmt Crec := by
  intro P γ hγ δ hδ
  set ε := ((F3g Crec P QUConst.qStar).P γ).ε with hεdef
  have hε : 0 < ε := (QXFinal.eps_X hγ).1
  have hεb : ε ≤ QPConstEx.εb P.densityBound :=
    (QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le
  have hsmall : ε ≤ 1 / 10 ^ 12 :=
    hεb.trans ((QPConstEx.εb_le_δT _).trans
      (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small))
  have hε1 : ε ≤ 1 := hsmall.trans (by norm_num)
  have hκ := (QPGeoFz.κFz_valg (Crec := Crec)) P
  set κ := QPGeoFz.κFzg Crec P with hκdef
  -- ε^δ ≤ 1/2
  have hεδ : ε ^ δ ≤ 1 / 2 := by
    have h1 : ε ^ δ ≤ ε ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 hδ
    have h10 : (ε ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
    have hx : 0 ≤ ε ^ (1 / 10 : ℝ) := Real.rpow_nonneg hε.le _
    have h2 : ε ^ (1 / 10 : ℝ) ≤ 1 / 2 := by
      by_contra hcon
      replace hcon := not_le.mp hcon
      have := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
      rw [h10] at this
      norm_num at this hsmall
      linarith
    exact h1.trans h2
  have hεδ0 : 0 ≤ ε ^ δ := Real.rpow_nonneg hε.le _
  have hD3 : (1 + ε ^ δ) / (1 - ε ^ δ) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hDnn : 0 ≤ (1 + ε ^ δ) / (1 - ε ^ δ) := by
    apply div_nonneg <;> linarith
  have hus : (1 + κ + 10) - (1 + κ) = (10 : ℝ) := by ring
  have h10r : ε ^ (10 : ℝ) = ε ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have h5 : ε ^ (-(5 : ℝ)) * ε ^ (10 : ℝ) = ε ^ (5 : ℕ) := by
    rw [← Real.rpow_add hε, ← Real.rpow_natCast]; norm_num
  have hE5 : ε ^ (5 : ℕ) ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 5)
    simpa using this
  have hE10 : ε ^ (10 : ℕ) ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 10)
    simpa using this
  have hOK : QPGeoFz.LedgOK
      (⟨ε, 1 + κ + 10, 0, ε ^ (-(5 : ℝ)), (1 + ε ^ δ) / (1 - ε ^ δ), 1 + κ⟩ : QPGeoFz.Ledg)
      (QUFin.Csg Crec hγ) := by
    refine
      { eps_pos := hε
        eps_lt := by change ε < 1; linarith
        A_nonneg := by change 0 ≤ ε ^ (-(5 : ℝ)); exact Real.rpow_nonneg hε.le _
        D_nonneg := hDnn
        r_nonneg := by change 0 ≤ 1 + κ; rw [hκ]; norm_num
        r_le := by change 1 + κ ≤ 1 + κ + 10; linarith
        lam_lt := by change (0 : ℝ) < 1 + κ + 10 - (1 + κ); rw [hus]; norm_num
        const := ?_
        bt_eq := (QPGeoFz.bt_fzg (Crec := Crec)) P hγ
        small := ?_ }
    · change (1 + ε ^ δ) / (1 - ε ^ δ) * ε ^ (-(5 : ℝ)) * ε ^ (1 + κ + 10 - (1 + κ)) ≤
        1 - ε ^ (1 + κ + 10 - (1 + κ) - 0)
      rw [sub_zero, hus, mul_assoc, h5, h10r]
      have hpos : 0 ≤ ε ^ (5 : ℕ) := pow_nonneg hε.le _
      have := mul_le_mul_of_nonneg_right hD3 hpos
      have hεs : ε ≤ 1 / 10 ^ 12 := hsmall
      nlinarith
    · change ε ^ (1 + κ) ≤ 1 / 10
      have hr : 1 ≤ 1 + κ := by rw [hκ]; norm_num
      have he := Real.rpow_le_rpow_of_exponent_ge hε hε1 hr
      rw [Real.rpow_one] at he
      linarith
  refine ⟨_, QFGeoAuditR3Top.ledS_of_ok 2 hOK, rfl, le_refl _, ?_, ?_, ?_, le_refl _, le_refl _⟩
  · change 0 < 1 + κ; rw [hκ]; norm_num
  · change 1 + κ ≤ 1 + 1 / 400000; rw [hκ]
  · change 1 + κ + 10 - (1 + κ) ≤ 10; rw [hus]

end QFEgLedW
