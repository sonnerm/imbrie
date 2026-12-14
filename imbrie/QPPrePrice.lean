import imbrie.QPPreDefs

/-! # QPPrePrice · the price of the prefix events (CP2 prices (7.2), widened)

Round QA (2026-12-07), package PRE of `QP_workorder.md`; log `QP_PRE_log.md`.

* One soft event: `P(|Γ_y| < τ_0) ≤ 2ρ_0τ_0` (`law_softEv_le`; the transverse marginal is dominated by
  `ρ_0 · Lebesgue`).
* One bare-energy event: `P(|F^0_{S,σ}| < t) ≤ ρ_0 t` (`law_gapEv_le`). For a flipped site `i`,
  `F^0` is affine in `h_i` with slope `sgn σ_i − sgn(σ + f)_i = ±2` (`gapF_update_sub`); with the other
  coordinates fixed the sublevel set is an interval of length `t`, and the fibre bound transfers to
  the law by `ImbrieModel.law_le_of_field_fibers` (Fubini over the field coordinate `i`).
* Counts: `≤ 2^{|I|}` flips, `≤ 2^{|I|+2}` contexts, `|I| + 2` intervals of length `|I|` at distance
  `≤ 1` from `x`, `≤ 3` soft sites, `≤ 2a_0 + 5` points with one key (`card_points_le`). So
  `P(pre L e) ≤ (2a_0+5)(3·2ρ_0τ_0 + N_pre ρ_0 t_pre)` with
  `N_pre = Σ_{ℓ=1}^{a_0−1} (ℓ+2)4^{ℓ+1}` (`Npre`; `law_pre_le`).
* `pre_price_of`: the field `SeedPrices.pre_price` under the explicit numeric condition
  `(2a_0+5)(6ρ_0τ_0 + N_pre ρ_0 t_pre) ≤ e^{−λa_pre}/3`.
* `pre_price`: the same from the workorder's two conditions `2ρ_0τ_0 ≤ ½e^{−(λ+3)a_0}` (with
  `τ_0 = (F.n γ).τ0`) and `N_pre ρ_0 t_pre ≤ ½e^{−(λ+3)a_0}` (CP2's choice of `ε` after (7.2)), with
  `0 ≤ λ`, `a_pre ≤ a_0`, `2 ≤ a_0`: then `(2a_0+5)·2e^{−(λ+3)a_0} ≤ e^{−λa_pre}/3` because
  `6(2a_0+5) ≤ e^{3a_0}` for `a_0 ≥ 2`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal
open MeasureTheory MBL ImbrieModel
open Birth.Geometry (Ival)

namespace QPPre

/-! ## One event -/

theorem law_softEv_le (P : DisorderLaw) (τ : ℝ) (y : ℤ) :
    law P (softEv τ y) ≤ ENNReal.ofReal (2 * (P.densityBound : ℝ) * τ) := by
  have h : MeasurePreserving (fun ω : Disorder => transverse ω y) (law P) (P.marginal (y, 1)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 1)) y).comp
      ((measurePreserving_fst (μ := streamLaw P 1) (ν := streamLaw P 2)).comp
        (measurePreserving_snd (μ := streamLaw P 0) (ν := (streamLaw P 1).prod (streamLaw P 2))))
  have hsub : softEv τ y ⊆ (fun ω => transverse ω y) ⁻¹' Set.Icc (-τ) τ := by
    intro ω hω
    have := abs_lt.mp (show |transverse ω y| < τ from hω)
    exact ⟨this.1.le, this.2.le⟩
  refine (measure_mono hsub).trans ?_
  rw [h.measure_preimage measurableSet_Icc.nullMeasurableSet]
  refine (P.dominated (y, 1) _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- `E_0` changes with the field at a site of `Λ` with slope `sgn s_i`. -/
theorem bareEnergy_update_sub {L : ℕ} (ω : Disorder) (s : Config L) (i : Fin L) (u v : ℝ) :
    bareEnergy (Function.update ω.1 (i.val : ℤ) u, ω.2) 0 s -
      bareEnergy (Function.update ω.1 (i.val : ℤ) v, ω.2) 0 s = (u - v) * spinSign (s i) := by
  simp only [bareEnergy, bond, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, field, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [sub_mul]
  · intro j _ h
    have ne : (j.val : ℤ) ≠ (i.val : ℤ) := by
      intro eq
      apply h
      exact Fin.ext (by exact_mod_cast eq)
    simp [Function.update_of_ne ne]
  · simp

theorem gapF_update_sub {L : ℕ} (ω : Disorder) (f s : Config L) (i : Fin L) (u v : ℝ) :
    gapF (Function.update ω.1 (i.val : ℤ) u, ω.2) f s -
      gapF (Function.update ω.1 (i.val : ℤ) v, ω.2) f s =
        (u - v) * (spinSign (s i) - spinSign ((s + f) i)) := by
  unfold gapF
  have h1 := bareEnergy_update_sub ω s i u v
  have h2 := bareEnergy_update_sub ω (s + f) i u v
  linear_combination h1 - h2

theorem abs_spinSign_sub_of_ne {a b : Fin 2} (h : a ≠ b) : |spinSign a - spinSign b| = 2 := by
  revert h
  fin_cases a <;> fin_cases b <;> norm_num [spinSign]

theorem measurableSet_gapEv {L : ℕ} (t : ℝ) (f s : Config L) : MeasurableSet (gapEv t f s) := by
  have me (v : Config L) : Measurable fun ω : Disorder => bareEnergy ω 0 v := by
    unfold bareEnergy field bond
    fun_prop
  exact measurableSet_lt ((me s).sub (me (s + f))).abs measurable_const

/-- **One bare-energy event**: `P(|F^0_{S,σ}| < t) ≤ ρ_0 t` for a nonzero flip (`∂_{h_i}F^0 = ±2`,
Fubini over `h_i`). -/
theorem law_gapEv_le (P : DisorderLaw) {L : ℕ} {f : Config L} (hf : f ≠ 0) (s : Config L)
    (t : ℝ) : law P (gapEv t f s) ≤ ENNReal.ofReal ((P.densityBound : ℝ) * t) := by
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push Not at h; exact hf (funext h)
  apply law_le_of_field_fibers P (i.val : ℤ) _ (measurableSet_gapEv t f s)
  intro ω
  set d := spinSign (s i) - spinSign ((s + f) i) with hd
  have hdabs : |d| = 2 := by
    apply abs_spinSign_sub_of_ne
    intro h
    apply hi
    have : s i + f i = s i := h.symm
    simpa using this
  have hd0 : d ≠ 0 := by intro h; rw [h] at hdabs; norm_num at hdabs
  set c := gapF (Function.update ω.1 (i.val : ℤ) 0, ω.2) f s
  have hsub : {x | (Function.update ω.1 (i.val : ℤ) x, ω.2) ∈ gapEv t f s} ⊆
      Set.Icc (-c / d - t / 2) (-c / d + t / 2) := by
    intro x hx
    have hx : |gapF (Function.update ω.1 (i.val : ℤ) x, ω.2) f s| < t := hx
    have e := gapF_update_sub ω f s i x 0
    rw [sub_zero] at e
    have hx' : |c + x * d| < t := by
      have : gapF (Function.update ω.1 (i.val : ℤ) x, ω.2) f s = c + x * d := by
        rw [← e]; ring
      rwa [this] at hx
    have key : |x - (-c / d)| < t / 2 := by
      have : x - (-c / d) = (c + x * d) / d := by field_simp; ring
      rw [this, abs_div, hdabs, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      exact hx'
    have := abs_lt.mp key
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ?_
  refine (P.dominated ((i.val : ℤ), 0) _).trans ?_
  rw [Measure.smul_apply, smul_eq_mul, Real.volume_Icc, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

/-! ## Counts -/

/-- Configurations vanishing off `{p}` number at most `2^{#p}`. -/
theorem card_supported_le {L : ℕ} (p : Fin L → Prop) :
    (Finset.univ.filter fun f : Config L => ∀ i, ¬ p i → f i = 0).card ≤
      2 ^ (Finset.univ.filter p).card := by
  classical
  have hinj : Set.InjOn (fun f : Config L => fun k : {i // p i} => f k.1)
      (Finset.univ.filter fun f : Config L => ∀ i, ¬ p i → f i = 0) := by
    intro f hf g hg h
    have hf := (Finset.mem_filter.mp hf).2
    have hg := (Finset.mem_filter.mp hg).2
    funext i
    by_cases hi : p i
    · exact congrFun h ⟨i, hi⟩
    · rw [hf i hi, hg i hi]
  have := Finset.card_le_card_of_injOn _ (fun f _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  refine this.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]

/-- Sites of `Λ` in an integer interval `[a, b]` number at most `#[a, b]`. -/
theorem card_sites_le {L : ℕ} (a b : ℤ) :
    (Finset.univ.filter fun i : Fin L => a ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ b).card ≤
      (Finset.Icc a b).card := by
  apply Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ))
  · intro i hi
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr this)
  · intro i _ j _ h
    have h' : (i.val : ℤ) = j.val := h
    exact Fin.ext (by exact_mod_cast h')

theorem card_flipsOn_le (L : ℕ) (lo : ℤ) (sp : ℕ) : (flipsOn L ⟨lo, sp⟩).card ≤ 2 ^ (sp + 1) := by
  have h1 : flipsOn L ⟨lo, sp⟩ ⊆
      Finset.univ.filter fun f : Config L => ∀ i, ¬ (Ival.Mem ⟨lo, sp⟩ i.val) → f i = 0 := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩
  refine (Finset.card_le_card h1).trans ((card_supported_le _).trans ?_)
  apply Nat.pow_le_pow_right (by norm_num)
  have hs : (Finset.univ.filter fun i : Fin L => Ival.Mem ⟨lo, sp⟩ i.val) ⊆
      (Finset.univ.filter fun i : Fin L => lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ lo + sp) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Ival.Mem, Ival.hi] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  refine (Finset.card_le_card hs).trans ((card_sites_le (L := L) _ _).trans ?_)
  simp only [Int.card_Icc]; omega

theorem card_ctxOn_le (L : ℕ) (lo : ℤ) (sp : ℕ) : (ctxOn L ⟨lo, sp⟩).card ≤ 2 ^ (sp + 3) := by
  refine (card_supported_le _).trans ?_
  apply Nat.pow_le_pow_right (by norm_num)
  have hs : (Finset.univ.filter fun i : Fin L => Prefix.InBuffer ⟨lo, sp⟩ i) ⊆
      (Finset.univ.filter fun i : Fin L => lo - 1 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ lo + sp + 1) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Prefix.InBuffer, Ival.hi] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  refine (Finset.card_le_card hs).trans ((card_sites_le (L := L) _ _).trans ?_)
  simp only [Int.card_Icc]; omega

theorem card_softSites_le (L : ℕ) (x : ℤ) : (softSites L x).card ≤ 3 := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [Int.card_Icc]; omega

variable (F : QPRun.RuleFam) (γ : ℝ)

theorem card_points_le (L : ℕ) (e : CD.Key) : (points F γ L e).card ≤ 2 * (F.P γ).a 1 + 5 := by
  have hsub : points F γ L e ⊆ Finset.Icc (CD.hi e - (F.P γ).a 1 - 2) (CD.lo e + (F.P γ).a 1 + 2) ∩
      Finset.Icc (CD.lo e) (CD.hi e) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx1 := Finset.mem_Icc.mp hx1
    rw [← hx2]
    simp only [Finset.mem_inter, Finset.mem_Icc, CD.lo, CD.hi, keyAt]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  by_cases h : CD.lo e ≤ CD.hi e
  · refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    simp only [Int.card_Icc]; omega
  · rw [Finset.Icc_eq_empty (a := CD.lo e) (b := CD.hi e) (by omega), Finset.inter_empty,
      Finset.card_empty]
    omega

/-- `N_pre = Σ_{ℓ=1}^{a_0−1} (ℓ+2)4^{ℓ+1}` (`ℓ = sp + 1`). -/
def Npre (a0 : ℕ) : ℕ := ∑ sp ∈ Finset.range (a0 - 1), (sp + 3) * 4 ^ (sp + 2)

/-! ## The price of `B′_x` and of `pre L e` -/

theorem law_softPart_le (P : DisorderLaw) (L : ℕ) (x : ℤ) :
    law P (softPart F γ L x) ≤ 3 * ENNReal.ofReal (2 * (P.densityBound : ℝ) * (F.n γ).τ0) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ => law_softEv_le P _ y).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast card_softSites_le L x

theorem law_gapPart_le (P : DisorderLaw) (L : ℕ) (x : ℤ) :
    law P (gapPart F γ L x) ≤
      (Npre ((F.P γ).a 1) : ℝ≥0∞) * ENNReal.ofReal ((P.densityBound : ℝ) * tpre F γ) := by
  set B := ENNReal.ofReal ((P.densityBound : ℝ) * tpre F γ)
  unfold gapPart Npre
  refine (measure_biUnion_finset_le _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun sp _ => ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hlo : (Finset.Icc (x - sp - 1) (x + 1)).card = sp + 3 := by
    simp only [Int.card_Icc]; omega
  have inner : ∀ lo ∈ Finset.Icc (x - sp - 1) (x + 1),
      law P (⋃ f ∈ flipsOn L ⟨lo, sp⟩, ⋃ s ∈ ctxOn L ⟨lo, sp⟩, gapEv (tpre F γ) f s) ≤
        ((4 : ℝ≥0∞) ^ (sp + 2)) * B := by
    intro lo _
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ f ∈ flipsOn L ⟨lo, sp⟩, law P (⋃ s ∈ ctxOn L ⟨lo, sp⟩, gapEv (tpre F γ) f s)
        ≤ ∑ _f ∈ flipsOn L ⟨lo, sp⟩, ((2 : ℝ≥0∞) ^ (sp + 3) * B) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hf0 := (Finset.mem_filter.mp hf).2.1
          refine (measure_biUnion_finset_le _ _).trans ?_
          refine (Finset.sum_le_sum fun s _ => law_gapEv_le P hf0 s _).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_ctxOn_le L lo sp
      _ ≤ (2 : ℝ≥0∞) ^ (sp + 1) * ((2 : ℝ≥0∞) ^ (sp + 3) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast card_flipsOn_le L lo sp
      _ = (4 : ℝ≥0∞) ^ (sp + 2) * B := by
          rw [← mul_assoc, ← pow_add, show sp + 1 + (sp + 3) = 2 * (sp + 2) by ring, pow_mul]
          norm_num
  refine (Finset.sum_le_sum inner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hlo]
  push_cast
  rw [mul_assoc]

theorem law_Bx_le (P : DisorderLaw) (L : ℕ) (x : ℤ) :
    law P (Bx F γ L x) ≤ 3 * ENNReal.ofReal (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
      (Npre ((F.P γ).a 1) : ℝ≥0∞) * ENNReal.ofReal ((P.densityBound : ℝ) * tpre F γ) :=
  (measure_union_le _ _).trans (add_le_add (law_softPart_le F γ P L x) (law_gapPart_le F γ P L x))

theorem tpre_nonneg (hε : 0 < (F.n γ).ε) : 0 ≤ tpre F γ := by
  unfold tpre
  have := Real.rpow_nonneg hε.le (F.n γ).κpre
  positivity

/-- **The price of `pre L e`** (CP2 prices (7.2) with the widened count). -/
theorem law_pre_le (P : DisorderLaw) (hτ : 0 ≤ (F.n γ).τ0) (hε : 0 < (F.n γ).ε) (L : ℕ)
    (e : CD.Key) :
    law P (pre F γ L e) ≤ ENNReal.ofReal ((2 * (F.P γ).a 1 + 5 : ℝ) *
      (3 * (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
        (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ))) := by
  have hρ : (0 : ℝ) ≤ P.densityBound := NNReal.zero_le_coe
  have ht := tpre_nonneg F γ hε
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => law_Bx_le F γ P L x).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hB : 3 * ENNReal.ofReal (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
      (Npre ((F.P γ).a 1) : ℝ≥0∞) * ENNReal.ofReal ((P.densityBound : ℝ) * tpre F γ) =
      ENNReal.ofReal (3 * (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
        (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 3) (by norm_num),
      ENNReal.ofReal_mul (p := (Npre ((F.P γ).a 1) : ℝ)) (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [hB, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [show ((2 * (F.P γ).a 1 + 5 : ℝ)) = (((2 * (F.P γ).a 1 + 5 : ℕ)) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast]
  exact_mod_cast card_points_le F γ L e

/-! ## The field `pre_price` -/

/-- **`SeedPrices.pre_price`** under the explicit numeric condition
`(2a_0+5)(3·2ρ_0τ_0 + N_pre ρ_0 t_pre) ≤ e^{−λa_pre}/3`. -/
theorem pre_price_of (P : DisorderLaw) (lam : ℝ) (hτ : 0 ≤ (F.n γ).τ0) (hε : 0 < (F.n γ).ε)
    (hnum : (2 * (F.P γ).a 1 + 5 : ℝ) *
      (3 * (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
        (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ)) ≤
      Real.exp (-lam * (F.P γ).a 0) / 3) :
    ∀ L e, law P (pre F γ L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3) := by
  intro L e
  by_cases hs : CD.scale e = (F.P γ).a 0
  · rw [hs]
    exact (law_pre_le F γ P hτ hε L e).trans (ENNReal.ofReal_le_ofReal hnum)
  · rw [pre_eq_empty_of_scale F γ hs, measure_empty]
    exact bot_le

/-- `6(2a + 5) ≤ e^{3a}` for `a ≥ 2`. -/
theorem six_mul_le_exp {a : ℝ} (ha : 2 ≤ a) : 6 * (2 * a + 5) ≤ Real.exp (3 * a) := by
  have hb : 2 ≤ 1 + a / 2 := by linarith
  have h1 : (1 + a / 2) ^ 6 ≤ Real.exp (3 * a) := by
    have := Real.add_one_le_exp (a / 2)
    calc (1 + a / 2) ^ 6 ≤ Real.exp (a / 2) ^ 6 := by
          apply pow_le_pow_left₀ (by linarith); linarith
      _ = Real.exp (3 * a) := by rw [← Real.exp_nat_mul]; ring_nf
  have h5 : (2 : ℝ) ^ 5 ≤ (1 + a / 2) ^ 5 := pow_le_pow_left₀ (by norm_num) hb 5
  have h6 : (1 + a / 2) ^ 6 = (1 + a / 2) ^ 5 * (1 + a / 2) := by ring
  have h7 : 32 * (1 + a / 2) ≤ (1 + a / 2) ^ 6 := by
    rw [h6]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- **`SeedPrices.pre_price`** from the workorder's conditions: the mask-level condition
`2ρ_0τ_0 ≤ ½e^{−(λ+3)a_0}` at the prefix's `τ_0 = (F.n γ).τ0`, CP2's choice of `ε` after (7.2)
`N_pre ρ_0 t_pre ≤ ½e^{−(λ+3)a_0}`, and `0 ≤ λ`, `a_pre ≤ a_0`, `2 ≤ a_0`. -/
theorem pre_price (P : DisorderLaw) (lam : ℝ) (hτ : 0 ≤ (F.n γ).τ0) (hε : 0 < (F.n γ).ε)
    (hlam : 0 ≤ lam) (hsched : (F.P γ).a 0 ≤ (F.P γ).a 1) (ha0 : 2 ≤ (F.P γ).a 1)
    (hsoft : 2 * (P.densityBound : ℝ) * (F.n γ).τ0 ≤
      Real.exp (-(lam + 3) * (F.P γ).a 1) / 2)
    (hgap : (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ) ≤
      Real.exp (-(lam + 3) * (F.P γ).a 1) / 2) :
    ∀ L e, law P (pre F γ L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3) := by
  apply pre_price_of F γ P lam hτ hε
  have ha : (2 : ℝ) ≤ ((F.P γ).a 1 : ℝ) := by exact_mod_cast ha0
  have hsch : ((F.P γ).a 0 : ℝ) ≤ ((F.P γ).a 1 : ℝ) := by exact_mod_cast hsched
  generalize ((F.P γ).a 1 : ℝ) = a at ha hsch hsoft hgap ⊢
  generalize hE : Real.exp (-(lam + 3) * a) = E at hsoft hgap
  have hsum : 3 * (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
      (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ) ≤ 2 * E := by linarith
  have hsplit : E = Real.exp (-lam * a) * Real.exp (-(3 * a)) := by
    rw [← hE, ← Real.exp_add]; ring_nf
  have hlam' : Real.exp (-lam * a) ≤ Real.exp (-lam * (F.P γ).a 0) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsch hlam
    linarith
  have h6 := six_mul_le_exp ha
  have hexp : Real.exp (-(3 * a)) * Real.exp (3 * a) = 1 := by
    rw [← Real.exp_add]; simp
  have hA : 0 ≤ (2 * a + 5 : ℝ) := by linarith
  calc (2 * a + 5) * (3 * (2 * (P.densityBound : ℝ) * (F.n γ).τ0) +
        (Npre ((F.P γ).a 1) : ℝ) * ((P.densityBound : ℝ) * tpre F γ))
      ≤ (2 * a + 5) * (2 * E) := mul_le_mul_of_nonneg_left hsum hA
    _ = Real.exp (-lam * a) * (6 * (2 * a + 5) * Real.exp (-(3 * a))) / 3 := by
        rw [hsplit]; ring
    _ ≤ Real.exp (-lam * a) * 1 / 3 := by
        gcongr
        calc 6 * (2 * a + 5) * Real.exp (-(3 * a))
            ≤ Real.exp (3 * a) * Real.exp (-(3 * a)) :=
              mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
          _ = 1 := by rw [mul_comm, hexp]
    _ ≤ Real.exp (-lam * (F.P γ).a 0) / 3 := by linarith

end QPPre
