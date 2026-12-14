import imbrie.QPBXTCCertYH
import imbrie.QPFRowRate
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertY

/-! # QPNumChk · numeric side conditions at the F3 constants

Numeric side conditions at the actual F3 constants (`F3 P q`, `qStar` where a file fixes it).

| cond | verdict | numbers | theorem |
|---|---|---|---|
| C1 range of ε | exact interval; ε < exp(−6.4·10⁷); at qStar ε < 1/3823096 | `0 < ε < min (εb ρ₀) (min (e26 ρ₀) (εX3 P q))`, `e26 = y26^{200000}`, `y26 ≤ e^{−320}/44` | `C1_range`, `C1_eps_lt`, `C1_eps_lt_eDR` |
| C2 small_c0 at c₀ = 9/10 | holds on the WHOLE range, every δ' ≥ 1/40000, every law | `3·180745·ε^{δ'} ≤ 5.4·10⁵ e^{−1600}` ≪ 1/10 | `C2_small_c0` |
| C3 YThrF3 / YThrF3C | holds at `QUFin.Cs hγ` (bt = ε^{1+κ_B}, Cbox = 2, d* = 2, β_B = 2(1+κ_B), δ' = 1) with explicit u, v', K, δ0; `tag_one` proved (`aT_ge`); `cg_ge` only against the placeholder `G1` (cg = 1); at the actual geometry `cg` is not decided here (the gate gives 1/2, c₀ > 4/5 is forced) | | `C3_yThrF3` |
| C4a D̄·A·ε ≤ 1/4 | conditional: holds iff-enough `CresT ≤ exp(6·10⁷)`; UNDETERMINED: `C_res = CresT` (needs `K_sh` and `C_lo`; tree has only `2 ≤ CresT ≤ Mres`); `W₀ = 1813(1+C_res)`, `A = 96 W₀/τ₀`, `D̄ = 3/2` are from Dan's logs (`QU_PLAN_INV.md`), not Lean; `τ₀ = τT ρ₀` | needs `(1+C_res) ≲ e^{6.39·10⁷}` | `C4_DAe` |
| C4b ε² ≤ b̃ | holds on the whole range at b̃ = ε^{1+κ_B} | | `C4_eps_sq` |
| C5 b̃ ≤ 1/6, b̃^{δ0/Cbox} ≤ 1/144 | both hold; hence `PK.free ≤ 2/5` (`rate_free_le`) | | `C5_consistent`, `spacing_of_up_delta` |
-/

set_option autoImplicit false

noncomputable section
open scoped NNReal

namespace QPNumChk

open QXFinal3 QPT2Cat

/-! ## C1. The range of `ε` -/

theorem lt_pow_iff {γ e : ℝ} (h0 : 0 < |γ|) (he : 0 < e) :
    |γ| < e ^ (162 : ℝ) ↔ QPConstEx.epsOf γ < e := by
  constructor
  · exact QPConstEx.epsOf_lt he
  · intro h
    rw [← QPConstEx.epsOf_pow γ]
    exact Real.rpow_lt_rpow (QPConstEx.epsOf_pos h0).le h (by norm_num)

/-- **C1.** The exact range: `γ` is in range iff `γ ≠ 0` and
`ε = |γ|^{1/162} < min (ε_b ρ₀) (min (e26 ρ₀) (εX3 P q))`. -/
theorem C1_range (P : ImbrieModel.DisorderLaw) (q : Par) (hS : 0 < q.S) (γ : ℝ) :
    (F3 P q).InRange γ ↔ 0 < |γ| ∧ ((F3 P q).P γ).ε <
      min (QPConstEx.εb P.densityBound) (min (QPConstEx.e26 P.densityBound) (εX3 P q)) := by
  have hm : 0 < min (QPConstEx.e26 P.densityBound) (εX3 P q) :=
    QXFinal.FX_pos (εX3_pos P q hS)
  constructor
  · rintro ⟨h0, h1⟩
    have h1' : |γ| < min (QPConstEx.εb P.densityBound ^ (162 : ℝ))
        (min (QPConstEx.e26 P.densityBound) (εX3 P q) ^ (162 : ℝ)) := h1
    obtain ⟨ha, hb⟩ := lt_min_iff.1 h1'
    exact ⟨h0, lt_min ((lt_pow_iff h0 (QPConstEx.εb_pos _)).1 ha) ((lt_pow_iff h0 hm).1 hb)⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨ha, hb⟩ := lt_min_iff.1 h1
    refine ⟨h0, ?_⟩
    show |γ| < min (QPConstEx.εb P.densityBound ^ (162 : ℝ))
        (min (QPConstEx.e26 P.densityBound) (εX3 P q) ^ (162 : ℝ))
    exact lt_min ((lt_pow_iff h0 (QPConstEx.εb_pos _)).2 ha) ((lt_pow_iff h0 hm).2 hb)

theorem E26_le : QPConstEx.E26 ≤ Real.exp (-320) := by
  have hl : 5 ≤ QPConstEx.lamT := by
    unfold QPConstEx.lamT; linarith [QPConstEx.Ecount_nonneg]
  unfold QPConstEx.E26
  rw [QPConstEx.aT_one]
  apply Real.exp_le_exp.2
  push_cast
  nlinarith

theorem y26_le (ρ0 : ℝ≥0) : QPConstEx.y26 ρ0 ≤ Real.exp (-320) := by
  refine le_trans ?_ E26_le
  unfold QPConstEx.y26
  have hE : 0 < QPConstEx.E26 := Real.exp_pos _
  apply div_le_self hE.le
  have h1 : (0 : ℝ) ≤ (QPPre.Npre 40 : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (ρ0 : ℝ) := ρ0.2
  nlinarith [mul_nonneg h1 h2]

/-- `e26 ρ₀ ≤ exp(−64 000 000)` for every `ρ₀`. -/
theorem e26_le (ρ0 : ℝ≥0) : QPConstEx.e26 ρ0 ≤ Real.exp (-64000000) := by
  unfold QPConstEx.e26
  calc QPConstEx.y26 ρ0 ^ QPConstEx.κT⁻¹ ≤ Real.exp (-320) ^ QPConstEx.κT⁻¹ :=
        Real.rpow_le_rpow (QPConstEx.y26_pos ρ0).le (y26_le ρ0) (by unfold QPConstEx.κT; norm_num)
    _ = Real.exp (-320 * QPConstEx.κT⁻¹) := (Real.exp_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      unfold QPConstEx.κT; norm_num

/-- **C1, numbers.** On the range, `ε < exp(−6.4·10⁷)` (from `e26`, `κ_T = 5·10⁻⁶`, every law and `q`). -/
theorem C1_eps_lt (P : ImbrieModel.DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) : ((F3 P q).P γ).ε < Real.exp (-64000000) := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3 P q) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P q hS)) hγ
  exact lt_of_lt_of_le (h1.trans_le (min_le_left _ _)) (e26_le _)

/-- **C1, at `qStar`**: also `ε < 1/3823096` (the cut `eDR 1 254873`). -/
theorem C1_eps_lt_eDR (P : ImbrieModel.DisorderLaw) {γ : ℝ}
    (hγ : (F3 P QUConst.qStar).InRange γ) : ((F3 P QUConst.qStar).P γ).ε < 1 / 3823096 := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P QUConst.qStar (QUConst.condQ_qStar P).S_pos)) hγ
  have h2 := h1.trans_le ((min_le_right _ _).trans (εX3_le_DR P QUConst.qStar))
  have hc : ((254873 : ℝ≥0) : ℝ) = 254873 := by norm_num
  have h3 : QPDRA.eDR QUConst.qStar.δ (QUConst.qStar.CQ : ℝ) = 1 / 3823096 := by
    show QPDRA.eDR 1 ((254873 : ℝ≥0) : ℝ) = _
    rw [hc]; exact QCBudArith.eDR_one
  rw [h3] at h2
  exact h2

/-! ## C2. `small_c0` -/

theorem exp_neg1600_le : Real.exp (-1600) ≤ 1 / 201 ^ 8 := by
  have h1 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have h2 : Real.exp (1600) = Real.exp 200 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (201 : ℝ) ^ 8 ≤ Real.exp 1600 := by
    rw [h2]; exact pow_le_pow_left₀ (by norm_num) h1 8
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h3

/-- **C2.** `small_c0` of `YThrF3C` at `c₀ = 9/10`, verbatim, for every `C`, `d*`, `β_B` with the field
`delta` (`1/40000 ≤ δ'`), at every `γ` in the range of `F3 P qStar` and every law `P`. It holds on the
WHOLE range: `3 C_R ε^{δ'} ≤ 5.5·10⁵ e^{−1600}`. -/
theorem C2_small_c0 (P : ImbrieModel.DisorderLaw) {γ : ℝ}
    (hγ : (F3 P QUConst.qStar).InRange γ) {C : I1BRun.Consts} {dstar βB : ℝ}
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) :
    3 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR * 1 *
      ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) * 1) ≤
      (9 / 10 : ℝ) - 4 / 5 := by
  have hCR : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB := ⟨_, rfl⟩
  rw [← hd] at hδ ⊢
  rw [hCR, mul_one, mul_one]
  have hε := QXFinal.eps_X hγ
  have hlt := C1_eps_lt P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ
  have h1 : ((F3 P QUConst.qStar).P γ).ε ^ d ≤
      ((F3 P QUConst.qStar).P γ).ε ^ ((1 : ℝ) / 40000) :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hδ
  have h2 : ((F3 P QUConst.qStar).P γ).ε ^ ((1 : ℝ) / 40000) ≤
      Real.exp (-64000000) ^ ((1 : ℝ) / 40000) :=
    Real.rpow_le_rpow hε.1.le hlt.le (by norm_num)
  have h3 : Real.exp (-64000000) ^ ((1 : ℝ) / 40000) = Real.exp (-1600) := by
    rw [← Real.exp_mul]; norm_num
  have h4 := exp_neg1600_le
  have h5 : (3 * 180745 : ℝ) * ((F3 P QUConst.qStar).P γ).ε ^ d ≤ (3 * 180745) * (1 / 201 ^ 8) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h1.trans (h2.trans (h3.le.trans h4))
  refine h5.trans ?_
  norm_num

/-! ## C3. A concrete `I1BRun.Consts` for `YThrF3` / `YThrF3C` -/

open QPBXTCCertP QPBXTCCertY QPBXTCCertYH

/-- A placeholder geometry with `cg = 1` (the `cg` field is the only one read). -/
def G1 : DRGeoP := ⟨fun _ _ _ => 0, 1, fun _ _ _ => True, fun _ _ _ => True⟩

theorem ex_coef {β X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) : ∃ u : ℝ, 0 ≤ u ∧ X ≤ β * u :=
  ⟨X / β, div_nonneg hX hβ.le, by rw [mul_div_cancel₀ _ hβ.ne']⟩

/-- **C3.** At every `γ` in the range of `F3 P qStar` (every law `P`): `C = QUFin.Cs hγ` (QPDRP10's
two-site constants with `b̃ = ε^{1+κ_B}`, `C_♯ = 2`), `d* = 2`, `β_B = 2(1+κ_B)` and suitable `u, v', K, δ0`
satisfy every field of `YThrF3` (with `G1`, `cg = 1`, and `tag_one` proved from `aT_ge`; only the
statement that the ACTUAL geometry has `cg ≥ 1` is not touched here). -/
theorem C3_yThrF3 (P : ImbrieModel.DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ∃ (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ),
      C.Cbox = 2 ∧ dstar = 2 ∧
      C.bt = ((F3 P QUConst.qStar).P γ).ε ^ (1 + (F3 P QUConst.qStar).bp.κB) ∧
      YThrF3 P γ G1 C dstar βB u v' K δ0 ∧
      YThrF3C P γ G1 C dstar βB (9 / 10) u v' K δ0 := by
  have hR := QUFin.runConst_s hγ
  have hb0 : 0 < (QUFin.Cs hγ).bt := hR.1
  have hb6 : (QUFin.Cs hγ).bt ≤ 1 / 6 := hR.2.1
  have hε := QXFinal.eps_X hγ
  have hβ : 0 < Real.log (1 / (QUFin.Cs hγ).bt) / (QUFin.Cs hγ).Cbox :=
    div_pos (Real.log_pos (by rw [lt_div_iff₀ hb0]; linarith)) (QUFin.Cs hγ).hCbox
  have hℓ : 0 ≤ Real.log (1 / ((F3 P QUConst.qStar).P γ).ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε.1]; linarith [hε.2])
  have hκ : 0 ≤ (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB :=
    QPDRAe.κB_F3_nonneg P QUConst.qStar
  obtain ⟨u, hu0, hu⟩ := ex_coef hβ (X := 2 * (kOf (QXFinal3.T3 P QUConst.qStar)
    (QXFinal3.F3 P QUConst.qStar) γ).κB * Real.log (1 / ((F3 P QUConst.qStar).P γ).ε) + 14)
    (by positivity)
  obtain ⟨v', hv0, hv⟩ := ex_coef hβ (X := (kOf (QXFinal3.T3 P QUConst.qStar)
    (QXFinal3.F3 P QUConst.qStar) γ).κB * Real.log (1 / ((F3 P QUConst.qStar).P γ).ε) + 28)
    (by positivity)
  obtain ⟨K, hK0, hK⟩ := ex_coef hβ (X := (kOf (QXFinal3.T3 P QUConst.qStar)
    (QXFinal3.F3 P QUConst.qStar) γ).κB * Real.log (1 / ((F3 P QUConst.qStar).P γ).ε) + 14)
    (by positivity)
  obtain ⟨δ0, hδ0, hδ⟩ := ex_coef hβ (X := 2 * Real.log 12) (by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12); linarith)
  have hδ0' : 0 < δ0 := by
    rcases hδ0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at hδ
      have : 0 < Real.log 12 := Real.log_pos (by norm_num)
      linarith
  have hdel : (1 : ℝ) / 40000 ≤ QUFin.βBs P * min 1 (2 / (QUFin.Cs hγ).Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB := by
    have e : QUFin.βBs P * min 1 (2 / (QUFin.Cs hγ).Cbox) / 2 -
        (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB =
        QUConst.qStar.δ := hR.2.2.2.2.1
    rw [e]; show (1 : ℝ) / 40000 ≤ 1; norm_num
  have htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).a (k + 1) := fun k => by
    show 1 ≤ QPConstEx.aT (k + 1)
    have := QPConstEx.aT_ge k
    omega
  have hT : YThrF3 P γ G1 (QUFin.Cs hγ) 2 (QUFin.βBs P) u v' K δ0 :=
    { bt_pos := hb0, bt_six := hb6, bt_eps := hR.2.2.1, dstar_nonneg := hR.2.2.2.1
      delta := hdel, cg_ge := le_rfl, tag_one := htag
      u_nonneg := hu0, v_nonneg := hv0, K_nonneg := hK0, δ0_pos := hδ0'
      up_u := hu, up_v := hv, up_K := hK, up_δ := hδ }
  refine ⟨QUFin.Cs hγ, 2, QUFin.βBs P, u, v', K, δ0, rfl, rfl, QUFin.bs_eq hγ, hT, ?_⟩
  exact
    { bt_pos := hb0, bt_six := hb6, bt_eps := hR.2.2.1, dstar_nonneg := hR.2.2.2.1
      delta := hdel
      small_c0 := C2_small_c0 P hγ hdel
      cg_ge := by show (9 / 10 : ℝ) ≤ 1; norm_num
      tag_one := htag
      u_nonneg := hu0, v_nonneg := hv0, K_nonneg := hK0, δ0_pos := hδ0'
      up_u := hu, up_v := hv, up_K := hK, up_δ := hδ }

/-! ## C4. QPFRowRate's conditions -/

theorem tau_ge (ρ0 : ℝ≥0) : 11 * QPConstEx.y26 ρ0 ≤ QPConstEx.τT ρ0 := by
  have h1 : (0 : ℝ) ≤ (QPPre.Npre 40 : ℝ) := Nat.cast_nonneg _
  have hy := QPConstEx.y26_pos ρ0
  have e : QPConstEx.τT ρ0 = QPConstEx.y26 ρ0 * (11 * ((QPPre.Npre 40 : ℝ) + 1)) := by
    unfold QPConstEx.τT QPConstEx.y26 QPConstEx.E26
    have : (0 : ℝ) ≤ (ρ0 : ℝ) := ρ0.2
    field_simp
    ring
  rw [e]
  nlinarith

theorem eps_le_pow (P : ImbrieModel.DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ((F3 P QUConst.qStar).P γ).ε ≤ QPConstEx.y26 P.densityBound ^ (200000 : ℕ) := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P QUConst.qStar (QUConst.condQ_qStar P).S_pos)) hγ
  have h2 := (h1.trans_le (min_le_left _ _)).le
  have e : QPConstEx.κT⁻¹ = ((200000 : ℕ) : ℝ) := by unfold QPConstEx.κT; norm_num
  unfold QPConstEx.e26 at h2
  rw [e, Real.rpow_natCast] at h2
  exact h2

/-- **C4 (a), conditional.** With Dan's `D̄ = 3/2`, `A = 96 W₀/τ₀`, `W₀ = 1813 (1 + C_res)`
(`QU_PLAN_INV.md` §V3, §8: from Dan's logs, not in Lean), `τ₀ = τT ρ₀ = (F3).bp.τ0`, the condition
`D̄ A ε ≤ 1/4` holds on the whole range for every law, PROVIDED `C_res = CresT ≤ exp(6·10⁷)`. The
`ρ₀`-dependence cancels (`τ₀ ≥ 11 y26`). Without a bound on `CresT` (the tree only has `2 ≤ CresT ≤ Mres`,
`Mres` involving `K_sh` and `C_lo = ‖residualBump‖`-cost, both without numeric bounds; `CresBounds` is a
hypothesis in `QPBXTCFloorConst`) it is undetermined. -/
theorem C4_DAe (P : ImbrieModel.DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (hC : QPConstEx.CresT ≤ Real.exp 60000000) :
    (3 / 2 : ℝ) * (96 * (1813 * (1 + QPConstEx.CresT)) / QPConstEx.τT P.densityBound) *
      ((F3 P QUConst.qStar).P γ).ε ≤ 1 / 4 := by
  have hy := QPConstEx.y26_pos P.densityBound
  have hε := (QXFinal.eps_X hγ).1
  have hε2 := eps_le_pow P hγ
  have hτ := tau_ge P.densityBound
  have hCr : 0 ≤ QPConstEx.CresT := by linarith [QPConstEx.CresT_ge_two]
  set y := QPConstEx.y26 P.densityBound with hydef
  set ε := ((F3 P QUConst.qStar).P γ).ε with hεdef
  have hτ0 : 0 < QPConstEx.τT P.densityBound := QPConstEx.τT_pos _
  have hyp : y ^ (199999 : ℕ) ≤ Real.exp (-63999680) := by
    calc y ^ (199999 : ℕ) ≤ Real.exp (-320) ^ (199999 : ℕ) :=
          pow_le_pow_left₀ hy.le (y26_le _) _
      _ = Real.exp (-63999680) := by
          rw [← Real.exp_nat_mul]; norm_num
  have hdiv : ε / QPConstEx.τT P.densityBound ≤ y ^ (199999 : ℕ) / 11 := by
    calc ε / QPConstEx.τT P.densityBound ≤ y ^ (200000 : ℕ) / (11 * y) := by gcongr
      _ = y ^ (199999 : ℕ) / 11 := by
          rw [show (200000 : ℕ) = 199999 + 1 from rfl, pow_succ]; field_simp
  have h1C : 1 + QPConstEx.CresT ≤ 2 * Real.exp 60000000 := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 60000000); linarith
  have hexp : Real.exp 60000000 * Real.exp (-63999680) ≤ 1 / 201 ^ 8 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 (by norm_num : (60000000 : ℝ) + -63999680 ≤ -1600)) exp_neg1600_le
  calc (3 / 2 : ℝ) * (96 * (1813 * (1 + QPConstEx.CresT)) / QPConstEx.τT P.densityBound) * ε
      = 144 * (1813 * (1 + QPConstEx.CresT)) * (ε / QPConstEx.τT P.densityBound) := by ring
    _ ≤ 144 * (1813 * (2 * Real.exp 60000000)) * (y ^ (199999 : ℕ) / 11) := by
        gcongr
    _ ≤ 144 * (1813 * (2 * Real.exp 60000000)) * (Real.exp (-63999680) / 11) := by gcongr
    _ = (144 * 1813 * 2 / 11) * (Real.exp 60000000 * Real.exp (-63999680)) := by ring
    _ ≤ (144 * 1813 * 2 / 11) * (1 / 201 ^ 8) := by gcongr
    _ ≤ 1 / 4 := by norm_num

/-- **C4 (b).** `ε² ≤ b̃` at the chosen `b̃ = ε^{1+κ_B}` (the `bt` of `C3`): holds on the whole range. -/
theorem C4_eps_sq (P : ImbrieModel.DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ((F3 P QUConst.qStar).P γ).ε ^ 2 ≤ (QUFin.Cs hγ).bt := by
  have hε := QXFinal.eps_X hγ
  have hκ := QPDRAe.κB_F3_nonneg P QUConst.qStar
  have hκ1 : (F3 P QUConst.qStar).bp.κB ≤ 1 := by
    show QPConstEx.κBT ≤ 1
    unfold QPConstEx.κBT QPConstEx.κT; norm_num
  show _ ≤ QUFin.bs P γ
  rw [QUFin.bs_eq hγ]
  have := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith : 1 + (F3 P QUConst.qStar).bp.κB ≤ (2 : ℝ))
  rw [show ((F3 P QUConst.qStar).P γ).ε ^ 2 = ((F3 P QUConst.qStar).P γ).ε ^ (2 : ℝ) by
    rw [Real.rpow_two]]
  exact this

/-! ## C5. Consistency of the constants of C3 -/

theorem spacing_of_up_delta {bt Cbox δ0 : ℝ} (hb : 0 < bt) (hδ : 2 * Real.log 12 ≤
    Real.log (1 / bt) / Cbox * δ0) : bt ^ (δ0 / Cbox) ≤ 1 / 144 := by
  rw [Real.rpow_def_of_pos hb]
  have h1 : Real.log bt * (δ0 / Cbox) = -(Real.log (1 / bt) / Cbox * δ0) := by
    rw [one_div, Real.log_inv]; ring
  rw [h1]
  have h2 : Real.exp (2 * Real.log 12) = 144 := by
    have := Real.exp_nat_mul (Real.log 12) 2
    push_cast at this
    rw [this, Real.exp_log (by norm_num)]; norm_num
  calc Real.exp (-(Real.log (1 / bt) / Cbox * δ0)) ≤ Real.exp (-(2 * Real.log 12)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / 144 := by rw [Real.exp_neg, h2]; norm_num

/-- **C5.** At the constants of `C3` (`b̃ = ε^{1+κ_B}`, `C_♯ = 2`, `δ0` from `up_δ`): `b̃ ≤ 1/6`,
`b̃^{δ0/C_♯} ≤ 1/144`, and (C4b) `ε² ≤ b̃`; with `b̃ ≤ 1/6`, `QPFRowRate.rate_free_le` applies. -/
theorem C5_consistent (P : ImbrieModel.DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ∃ (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ),
      YThrF3 P γ G1 C dstar βB u v' K δ0 ∧ YThrF3C P γ G1 C dstar βB (9 / 10) u v' K δ0 ∧
      C.bt ≤ 1 / 6 ∧ C.bt ^ (δ0 / C.Cbox) ≤ 1 / 144 ∧
      ((F3 P QUConst.qStar).P γ).ε ^ 2 ≤ C.bt ∧
      ∀ a : ℝ, (QUBxRowsDR.PK.free a).rate C dstar ≤ 2 / 5 := by
  obtain ⟨C, dstar, βB, u, v', K, δ0, hC, hd, hbt, hT, hT'⟩ := C3_yThrF3 P hγ
  have hb6 : C.bt ≤ 1 / 6 := hT.bt_six
  refine ⟨C, dstar, βB, u, v', K, δ0, hT, hT', hb6, spacing_of_up_delta hT.bt_pos hT.up_δ, ?_,
    fun a => QPFRowRate.rate_free_le C dstar a hb6⟩
  rw [hbt]
  have hε := QXFinal.eps_X hγ
  have hκ := QPDRAe.κB_F3_nonneg P QUConst.qStar
  have hκ1 : (F3 P QUConst.qStar).bp.κB ≤ 1 := by
    show QPConstEx.κBT ≤ 1
    unfold QPConstEx.κBT QPConstEx.κT; norm_num
  have := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith : 1 + (F3 P QUConst.qStar).bp.κB ≤ (2 : ℝ))
  rw [show ((F3 P QUConst.qStar).P γ).ε ^ 2 = ((F3 P QUConst.qStar).P γ).ε ^ (2 : ℝ) by
    rw [Real.rpow_two]]
  exact this

end QPNumChk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPNumChk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3 QPT2Cat

theorem C1_eps_ltg (P : ImbrieModel.DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) : ((F3g Crec P q).P γ).ε < Real.exp (-64000000) := by
  have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (εX3g Crec P q) :=
    QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3g_pos (C := Crec) P q hS)) hγ
  exact lt_of_lt_of_le (h1.trans_le (min_le_left _ _)) (e26_le _)

theorem C2_small_c0g (P : ImbrieModel.DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) {C : I1BRun.Consts} {dstar βB : ℝ}
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) :
    3 * (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR * 1 *
      ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) * 1) ≤
      (9 / 10 : ℝ) - 4 / 5 := by
  have hCR : (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB := ⟨_, rfl⟩
  rw [← hd] at hδ ⊢
  rw [hCR, mul_one, mul_one]
  have hε := QXFinal.eps_X hγ
  have hlt := C1_eps_ltg P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ
  have h1 : ((F3g Crec P QUConst.qStar).P γ).ε ^ d ≤
      ((F3g Crec P QUConst.qStar).P γ).ε ^ ((1 : ℝ) / 40000) :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hδ
  have h2 : ((F3g Crec P QUConst.qStar).P γ).ε ^ ((1 : ℝ) / 40000) ≤
      Real.exp (-64000000) ^ ((1 : ℝ) / 40000) :=
    Real.rpow_le_rpow hε.1.le hlt.le (by norm_num)
  have h3 : Real.exp (-64000000) ^ ((1 : ℝ) / 40000) = Real.exp (-1600) := by
    rw [← Real.exp_mul]; norm_num
  have h4 := exp_neg1600_le
  have h5 : (3 * 180745 : ℝ) * ((F3g Crec P QUConst.qStar).P γ).ε ^ d ≤ (3 * 180745) * (1 / 201 ^ 8) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h1.trans (h2.trans (h3.le.trans h4))
  refine h5.trans ?_
  norm_num

end QPNumChk
