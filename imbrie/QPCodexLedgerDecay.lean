import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The M13 ledger estimate at its actual power of ε

The ledger reads a power of ε larger than three. The two existing cutoffs can
pay for its inverse τ and residual-cost factors separately. -/

set_option autoImplicit false

namespace QPCodex

/-- The two smallness factors in the frozen ledger follow from the cutoffs
on ε and `(1 + C) * ε`. The exponent `s` is the actual exponent in the
ledger's coefficient bound, and `t` is the exponent in its geometric margin. -/
theorem ledger_decay {ε τ C s t : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hετ : ε ≤ τ) (hsmall : ε ≤ 1 / 10 ^ 12) (hC : 0 ≤ C)
    (hCε : (1 + C) * ε ≤ 1) (hs : 3 ≤ s) (ht : 1 ≤ t) :
    (3 / 2 : ℝ) * (96 * (1813 * (1 + C)) / τ) * ε ^ s ≤ 1 - ε ^ t := by
  have hε1 : ε ≤ 1 := hsmall.trans (by norm_num)
  have he3 : ε ^ s ≤ ε ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by exact_mod_cast hs)
  have he1 : ε ^ t ≤ ε := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1 ht
  have hdiv : ε / τ ≤ 1 := (div_le_one hτ).2 hετ
  have hprod : ((1 + C) * ε) * (ε / τ) ≤ 1 := by
    calc
      ((1 + C) * ε) * (ε / τ) ≤ 1 * 1 :=
        mul_le_mul hCε hdiv (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hcoeff : 0 ≤ (3 / 2 : ℝ) * (96 * (1813 * (1 + C)) / τ) := by positivity
  calc
    (3 / 2 : ℝ) * (96 * (1813 * (1 + C)) / τ) * ε ^ s
        ≤ (3 / 2 : ℝ) * (96 * (1813 * (1 + C)) / τ) * ε ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left he3 hcoeff
    _ = (144 * 1813) * (((1 + C) * ε) * (ε / τ)) * ε := by ring
    _ ≤ (144 * 1813) * 1 * ε := by gcongr
    _ ≤ 1 - ε ^ t := by linarith

/-- At F3, `M` is `MresT`, `K` is `KshS`, and `C` is `CresT`.
The crowding cutoff gives `ε ≤ τ²`. The residual cutoff gives
`ε ≤ 1 / (32 * K * M)`. These are enough for the ledger, with its
frozen constants and no upper bound on the magnitude of `M`. -/
theorem ledger_decay_of_cutoffs {ε τ C M K s t : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : 0 ≤ C)
    (hC_M : C ≤ M) (hM : 4 ≤ M) (hK : 4 ≤ K)
    (hCrowd : ε ≤ τ ^ 2) (hResidual : ε ≤ 1 / (32 * K * M))
    (hsmall : ε ≤ 1 / 10 ^ 12) (hs : 3 ≤ s) (ht : 1 ≤ t) :
    (3 / 2 : ℝ) * (96 * (1813 * (1 + C)) / τ) * ε ^ s ≤ 1 - ε ^ t := by
  have hετ : ε ≤ τ := hCrowd.trans (by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)])
  have hden : 0 < 32 * K * M := by positivity
  have hprod : ε * (32 * K * M) ≤ 1 := (le_div_iff₀ hden).1 hResidual
  have hcompare : 1 + C ≤ 32 * K * M := by
    have hKM : 4 * M ≤ K * M := mul_le_mul_of_nonneg_right hK (by linarith)
    linarith
  have hCε : (1 + C) * ε ≤ 1 := by
    calc
      (1 + C) * ε ≤ (32 * K * M) * ε := mul_le_mul_of_nonneg_right hcompare hε.le
      _ = ε * (32 * K * M) := mul_comm _ _
      _ ≤ 1 := hprod
  exact ledger_decay hε hτ hετ hsmall hC hCε hs ht

end QPCodex
