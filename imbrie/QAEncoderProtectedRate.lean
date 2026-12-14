import imbrie.QASelectedBox

/-! # Summing the two types of later charges on a protected row -/

set_option autoImplicit false
noncomputable section
open ImbrieModel

namespace QAProtected

section Scalar
variable {ε : ℝ}

def rate (ε : ℝ) (j : ℕ) := ε ^ (2 * QPConstEx.aT j)

theorem rate_nonneg (h : 0 ≤ ε) (j : ℕ) : 0 ≤ rate ε j := pow_nonneg h _

theorem rate_step (h : 0 ≤ ε) (h1 : ε ≤ 1/2) (j : ℕ) :
    2 * rate ε (j+1) ≤ rate ε j := by
  have hl : 2 * QPConstEx.aT j + 1 ≤ 2 * QPConstEx.aT (j+1) := by
    have := QPConstEx.aT_pos j
    have := (QPConstEx.aT_ratio_nat j).1
    omega
  have ha := pow_le_pow_of_le_one h (show ε ≤ 1 by linarith) hl
  rw [pow_succ] at ha
  unfold rate
  linarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg h (2 * QPConstEx.aT j))]

theorem rate_sum (h : 0 ≤ ε) (h1 : ε ≤ 1/2) {i N : ℕ} (hi : i ≤ N) :
    (∑ j ∈ Finset.Ico i N, rate ε j) ≤ 2 * rate ε i := by
  suffices (∑ j ∈ Finset.Ico i N, rate ε j) + 2 * rate ε N ≤ 2 * rate ε i by
    linarith [rate_nonneg h N]
  induction N, hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj]
    linarith [rate_step h h1 j]

theorem factor_small {m : ℕ} (hm : 40 ≤ m) :
    (12000000 : ℝ) * m * (1 / 2 : ℝ) ^ m ≤ 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hl : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [Nat.cast_succ, pow_succ]
    apply le_trans _ ih
    have hhalf : ((m : ℝ) + 1) * (1 / 2 : ℝ) ≤ m := by linarith
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    calc (12000000 : ℝ) * ((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ m * (1 / 2))
        = (12000000 : ℝ) * (((m : ℝ) + 1) * (1 / 2)) * (1 / 2 : ℝ) ^ m := by ring
      _ ≤ (12000000 : ℝ) * m * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (by norm_num)) hpow

theorem core_rate (h : 0 < ε) (h1 : ε ≤ 1/2) (k n : ℕ)
    (hc : n ≤ 300000 * QPConstEx.aT (k+1)) :
    (n : ℝ) * (8 * rate ε (k+1)) ≤ 1 / 5 * ε ^ (QPConstEx.κBT * (QPConstEx.aT (k+1) : ℝ)) := by
  let m := QPConstEx.aT (k+1)
  have hκ : QPConstEx.κBT * (m : ℝ) ≤ m := by
    apply mul_le_of_le_one_left (Nat.cast_nonneg m)
    norm_num [QPConstEx.κBT, QPConstEx.κT]
  have hr := Real.rpow_le_rpow_of_exponent_ge h (by linarith : ε ≤ 1) hκ
  rw [Real.rpow_natCast] at hr
  have hn : (n : ℝ) ≤ 300000 * m := by exact_mod_cast hc
  have hu : (n : ℝ) * 8 * ε ^ m ≤ 1 / 5 := by
    calc
      _ ≤ 300000 * m * 8 * (1 / 2 : ℝ) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hn (by norm_num))
          (pow_le_pow_left₀ h.le h1 m) (by positivity) (by positivity)
      _ ≤ 1 / 5 := by linarith [factor_small (QPConstEx.aT_ge k)]
  change (n : ℝ) * (8 * ε ^ (2 * m)) ≤ _
  rw [two_mul, pow_add]
  calc
    _ = n * 8 * ε ^ m * ε ^ m := by ring
    _ ≤ 1 / 5 * ε ^ m := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num)

end Scalar

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}

theorem core_columns_card (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty) :
    (QARadial.columns e (I1WRun.boxS (QPRun.RuleFam.bp (QXFinal3.F3g Crec P QUConst.qStar))
      (QPRun.RuleFam.P (QXFinal3.F3g Crec P QUConst.qStar) γ) 0 L (k+1) (I1VCompose.tS τ))).card ≤
      300000 * QPConstEx.aT (k+1) := by
  have hw := guard_width (register hγ hr) τ
  have hp := pad_bound (Crec := Crec) (P := P) (γ := γ) (k := k)
  have hl : (I1WRun.boxS (QPRun.RuleFam.bp (QXFinal3.F3g Crec P QUConst.qStar))
      (QPRun.RuleFam.P (QXFinal3.F3g Crec P QUConst.qStar) γ) 0 L (k+1) (I1VCompose.tS τ)).len ≤
      (I1VCompose.tS τ).len + 2 * QPGeoFz.padK (QXFinal3.F3g Crec P QUConst.qStar) γ k :=
    QPDRP9.len_boxOf_le 0 L _ _
  have := QPConstEx.aT_ge k
  apply (QARadial.columns_card e _).trans
  omega

theorem core_columns_bill (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty) :
    (∑ _c ∈ QARadial.columns e (I1WRun.boxS (QPRun.RuleFam.bp (QXFinal3.F3g Crec P QUConst.qStar))
      (QPRun.RuleFam.P (QXFinal3.F3g Crec P QUConst.qStar) γ) 0 L (k+1) (I1VCompose.tS τ)),
      8 * rate (QPConstEx.epsOf γ) (k+1)) ≤
      1 / 5 * (QPConstEx.epsOf γ) ^ (QPConstEx.κBT * (QPConstEx.aT (k+1) : ℝ)) := by
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange hFT
  rw [Finset.sum_const,nsmul_eq_mul]
  exact core_rate hε (he.le.trans (QPConstEx.εb_le_half _)) _ _
    (core_columns_card (τ := τ) hγ hr)

end QAProtected
