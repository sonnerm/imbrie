import imbrie.QUJetPref

/-! # QUJetF3 · `PrefDer` at every hard pivot of `F3`, and `dr` from the later clocks alone

Round QA (against upstream), goal 12 (`dr`), prefix `QUJet`. Log: `QU_JET_log.md`.

At `F3 P q` (the assembly's family): `P γ = PT ε`, `ε = |γ|^{1/162}`, the cutoff is `Cutoff.witness`
(`|χ| ≤ 1`, `|χ'| ≤ 24`, `QUJetCalc`), `κ_pre = 5·10⁻⁶`, `τ₀ = τT ρ₀`, `K = a₁ − 1 = 39` prefix stages,
and in the range `0 < ε < ε_b ≤ (τ₀/(8G^{40}))²`, `ε_b ≤ 1/2`, `G = growth 1 = 8e^{12}`.

* `arith`: the two numerical conditions of `QUJetPref.prefDer_hard` (with `C = 1`, `C₁ = 24`,
  `Pb = (144e^{24})^{39} ≤ G^{117}`) from `ε ≤ (τ₀/(8G^{40}))²`, `ε ≤ 1`, `ε ≤ ε^κ`, `τ₀ ≤ 1`, `G ≥ 1`;
* **`prefDer_F3`**: `QUPreAe.PrefDer (F3 P q) γ L e r d hd` at every hard pivot `d ∈ Q ∩ μ_Q`, every
  volume, row and `γ` in range;
* **`drT1HypAe_F3`**: `QPDRAe.DRT1HypAe (F3 P q) q.par1 γ` from the row data of the later clocks
  alone (`hlate`); **`dr_F3`**: the field `Remaining3.dr` at `γ` from the same; `dra_F3`: the
  field `dra` of upstream's `QPDRAe.Remaining3Ae` from `hlate` at every `γ` in range.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MeasureTheory Set MBL ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1

namespace QUJetF3
open QUT1Zero
open ImbrieModel.Prefix.Inventory (growth)

/-! ## 1. The arithmetic -/

/-- **The two numerical conditions at `F3`.** -/
theorem arith {ε τ e G Pb : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεe : ε ≤ e) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hG : 1 ≤ G) (hPb0 : 0 ≤ Pb) (hPb : Pb ≤ G ^ 160)
    (hpre : ε ≤ (τ / (8 * G ^ 40)) ^ 2) :
    ε ^ 162 * (3 * (1 + 24) / e) * Pb ≤ 1 ∧ ((39 : ℝ) + 1) * (ε ^ 162 * Pb) ≤ τ * e / 5 := by
  have he0 : 0 < e := hε0.trans_le hεe
  have hG40 : 1 ≤ G ^ 40 := one_le_pow₀ hG
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG
  have hx0 : 0 ≤ τ / (8 * G ^ 40) := by positivity
  have hx1 : τ / (8 * G ^ 40) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hD1 : ε ≤ τ / (8 * G ^ 40) := by
    calc ε ≤ (τ / (8 * G ^ 40)) ^ 2 := hpre
      _ = (τ / (8 * G ^ 40)) * (τ / (8 * G ^ 40)) := sq _
      _ ≤ 1 * (τ / (8 * G ^ 40)) := by gcongr
      _ = τ / (8 * G ^ 40) := one_mul _
  have hτε : 8 * G ^ 40 * ε ≤ τ := by
    rw [le_div_iff₀ (by positivity)] at hD1; linarith
  have hD2 : ε * G ^ 80 ≤ 1 / 64 := by
    have e1 : (τ / (8 * G ^ 40)) ^ 2 * G ^ 80 = τ ^ 2 / 64 := by
      field_simp
      ring
    have h1 : ε * G ^ 80 ≤ (τ / (8 * G ^ 40)) ^ 2 * G ^ 80 :=
      mul_le_mul_of_nonneg_right hpre (by positivity)
    have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
    rw [e1] at h1
    linarith
  have hD4 : ε ^ 2 * Pb ≤ 1 / 4096 := by
    have h1 : ε ^ 2 * Pb ≤ ε ^ 2 * G ^ 160 := mul_le_mul_of_nonneg_left hPb (by positivity)
    have h2 : ε ^ 2 * G ^ 160 = (ε * G ^ 80) ^ 2 := by ring
    have h3 : (ε * G ^ 80) ^ 2 ≤ (1 / 64) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hD2
    have h4 : ((1 : ℝ) / 64) ^ 2 = 1 / 4096 := by norm_num
    linarith
  have hD40 : 0 ≤ ε ^ 2 * Pb := by positivity
  constructor
  · -- `75 ε^{162} Pb ≤ ε ≤ e`
    have h159 : ε ^ 159 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h1 : 75 * ε ^ 162 * Pb = ε * (ε ^ 159 * (75 * (ε ^ 2 * Pb))) := by ring
    have h2 : ε ^ 159 * (75 * (ε ^ 2 * Pb)) ≤ 1 := by
      have : 75 * (ε ^ 2 * Pb) ≤ 1 := by linarith
      calc ε ^ 159 * (75 * (ε ^ 2 * Pb)) ≤ 1 * 1 := by
            apply mul_le_mul h159 this (by positivity) zero_le_one
        _ = 1 := one_mul _
    have h3 : 75 * ε ^ 162 * Pb ≤ e := by
      rw [h1]
      calc ε * (ε ^ 159 * (75 * (ε ^ 2 * Pb))) ≤ ε * 1 := by
            apply mul_le_mul_of_nonneg_left h2 hε0.le
        _ ≤ e := by linarith
    calc ε ^ 162 * (3 * (1 + 24) / e) * Pb = 75 * ε ^ 162 * Pb / e := by ring
      _ ≤ 1 := by rw [div_le_one he0]; exact h3
  · -- `200 ε^{162} Pb ≤ 8 G^{40} ε² ≤ τ ε ≤ τ e`
    have h158 : ε ^ 158 ≤ 1 := pow_le_one₀ hε0.le hε1
    have h1 : 200 * (ε ^ 162 * Pb) = ε ^ 2 * (ε ^ 158 * (200 * (ε ^ 2 * Pb))) := by ring
    have h2 : ε ^ 158 * (200 * (ε ^ 2 * Pb)) ≤ 8 * G ^ 40 := by
      have : 200 * (ε ^ 2 * Pb) ≤ 1 := by linarith
      calc ε ^ 158 * (200 * (ε ^ 2 * Pb)) ≤ 1 * 1 := by
            apply mul_le_mul h158 this (by positivity) zero_le_one
        _ ≤ 8 * G ^ 40 := by linarith
    have h3 : 200 * (ε ^ 162 * Pb) ≤ τ * e := by
      rw [h1]
      calc ε ^ 2 * (ε ^ 158 * (200 * (ε ^ 2 * Pb))) ≤ ε ^ 2 * (8 * G ^ 40) := by
            apply mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (8 * G ^ 40 * ε) * ε := by ring
        _ ≤ τ * ε := by gcongr
        _ ≤ τ * e := by gcongr
    linarith

/-- `144 e^{24} ≤ G³` for `G = growth 1 = 8 e^{12}`. -/
theorem base_le_growth : 144 * Real.exp 24 ≤ growth 1 ^ 3 := by
  unfold growth
  have h1 : (8 * Real.exp (12 * 1)) ^ 3 = 512 * Real.exp 36 := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : Real.exp 24 ≤ Real.exp 36 := Real.exp_le_exp.2 (by norm_num)
  have h3 : 0 ≤ Real.exp 24 := (Real.exp_pos _).le
  linarith

/-! ## 2. `PrefDer` at `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem K_F3 (γ : ℝ) : PX.SB.K ((QXFinal3.F3 P q).P γ) = 39 := rfl

/-- **`PrefDer` at every hard pivot of every first-clock row of `F3`** (every volume, row, `γ` in
range). -/
theorem prefDer_F3 (hγ : (QXFinal3.F3 P q).InRange γ) (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ resBox e)
    (hhard : ((d : ℕ) : ℤ) ∈ r.2.1) :
    QUPreAe.PrefDer (QXFinal3.F3 P q) γ L e r d hd := by
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε0, hεb⟩ := QPConstEx.eps_of_inRange hFT
  have hτ0 : 0 < QPConstEx.τT P.densityBound := QPConstEx.τT_pos _
  have hτ1 : QPConstEx.τT P.densityBound ≤ 1 := (QPConstEx.τT_le _).trans (by norm_num)
  have hε1 : QPConstEx.epsOf γ ≤ 1 :=
    (hεb.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  have hpre : QPConstEx.epsOf γ ≤ (QPConstEx.τT P.densityBound / (8 * growth 1 ^ 40)) ^ 2 :=
    hεb.le.trans (QPConstEx.εb_le_ePre _)
  have hκ0 : (0 : ℝ) ≤ QPConstEx.κT := QPConstEx.κT_pos.le
  have hκ1 : QPConstEx.κT ≤ 1 := by unfold QPConstEx.κT; norm_num
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hκ1
    rwa [Real.rpow_one] at this
  have he1 : QPConstEx.epsOf γ ^ QPConstEx.κT ≤ 1 := Real.rpow_le_one hε0.le hε1 hκ0
  have hγε : |((QXFinal3.F3 P q).P γ).γ| = QPConstEx.epsOf γ ^ (162 : ℕ) := by
    have h1 : ((QXFinal3.F3 P q).P γ).γ = |γ| := QPConstEx.PT_coupling γ
    rw [h1, abs_abs, ← QPConstEx.epsOf_pow γ, ← Real.rpow_natCast]
    norm_num
  have hG := PX.SB.growth_one_ge
  have hPb0 : (0 : ℝ) ≤ (144 * Real.exp 24) ^ 39 := by positivity
  have hPb : (144 * Real.exp 24) ^ 39 ≤ growth 1 ^ 160 := by
    calc (144 * Real.exp 24) ^ 39 ≤ (growth 1 ^ 3) ^ 39 :=
          pow_le_pow_left₀ (by positivity) base_le_growth 39
      _ = growth 1 ^ 117 := by rw [← pow_mul]
      _ ≤ growth 1 ^ 160 := pow_le_pow_right₀ hG (by norm_num)
  obtain ⟨ha, hb⟩ := arith hε0 hε1 hεe hτ0 hτ1 hG hPb0 hPb hpre
  refine QUJetPref.prefDer_hard (QXFinal3.F3 P q) γ L e r d hd hdQ hhard (C := 1) (C₁ := 24)
    QUJetCalc.witness_abs_le QUJetCalc.witness_abs_deriv_le hτ0 hε0 he1 ?_ ?_
  · rw [hγε, K_F3]
    exact ha
  · rw [hγε, K_F3]
    push_cast
    exact hb

/-! ## 3. `dr` at `F3` from the later clocks alone -/

/-- The first-clock rows all of whose differing sites are hard: `PrefDer` at a pivot, proved. -/
theorem hpre_F3 (hγ : (QXFinal3.F3 P q).InRange γ) :
    ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
          QUPreAe.PrefDer (QXFinal3.F3 P q) γ L e r.1 d hd := by
  intro L e n r hne _ hall
  obtain ⟨d, hd, hdiff⟩ := exists_pivot'' hne
  exact ⟨d, hd, hdiff,
    prefDer_F3 hγ L e r.1 d hd (QUPreAe.pivot_resBox hne hdiff) (hall d hdiff)⟩

/-- **`DRT1HypAe` at `F3` from the row data of the later clocks alone.** -/
theorem drT1HypAe_F3 (hγ : (QXFinal3.F3 P q).InRange γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPDRAe.DRT1HypAe (QXFinal3.F3 P q) q.par1 γ :=
  QUPreAe.drT1HypAe_of_clock0 (hpre_F3 hγ) hlate

/-- **The field `Remaining3.dr` at `γ` from the row data of the later clocks alone.** -/
theorem dr_F3 (hγ : (QXFinal3.F3 P q).InRange γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1 :=
  QUPreAe.dr_F3_of_clock0 hγ (hpre_F3 hγ) hlate

/-- **The field `dra` of upstream's `QPDRAe.Remaining3Ae`** from the row data of the later clocks
at every `γ` in range. -/
theorem dra_F3
    (hlate : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ → QPDRAe.DRT1HypAe (QXFinal3.F3 P q) q.par1 γ :=
  fun γ hγ => drT1HypAe_F3 hγ (hlate γ hγ)

end F3

end QUJetF3
