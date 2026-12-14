import imbrie.ReserveFunction

/-! # Inverting the certificate reserve

Given an operational mass bound and a copy budget, this deterministic
estimate gives the minimum unique-event weight needed at a specified radius.
-/

namespace ImbrieModel.CertificateTail

open Real ReserveFunction

theorem weight_lower_bound {p A Cs B W N R : ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hCs : 0 ≤ Cs) (hB : 0 < B)
    (hW : 1 ≤ W) (hR : 1 ≤ R) (reserve : R ≤ F p A Cs W) (copies : W ≤ B * N) :
    (log (exp 1 + R) / (log (exp 1 + 1) + Cs)) ^ (alpha p)⁻¹ / B ≤ N := by
  have he := exp_pos (1 : ℝ)
  have hlog : 0 < log (exp 1 + 1) := log_pos (by linarith)
  have denom : 0 < log (exp 1 + 1) + Cs := by linarith
  have ha := alpha_pos hp
  have wp := one_le_rpow hW ha.le
  have lr : log R ≤ Cs * W ^ alpha p - cs A p := by
    simpa only [F, log_exp] using log_le_log (by linarith : 0 < R) reserve
  have step : log (exp 1 + R) ≤ log (exp 1 + 1) + log R := by
    rw [← log_mul (by linarith : exp 1 + 1 ≠ 0) (by linarith : R ≠ 0)]
    exact log_le_log (by linarith) (by linarith [mul_le_mul_of_nonneg_left hR he.le])
  have upper : log (exp 1 + R) / (log (exp 1 + 1) + Cs) ≤ W ^ alpha p := by
    apply (div_le_iff₀ denom).mpr
    linarith [cs_nonneg hA hp, mul_le_mul_of_nonneg_left wp hlog.le]
  apply (div_le_iff₀ hB).mpr
  calc
    _ ≤ W := (rpow_inv_le_iff_of_pos (div_nonneg (log_nonneg (by linarith)) denom.le)
      (by linarith) ha).mpr upper
    _ ≤ N * B := copies.trans_eq (mul_comm ..)

end ImbrieModel.CertificateTail
