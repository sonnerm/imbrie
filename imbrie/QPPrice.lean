import imbrie.QPLadder
import imbrie.QPCyl
import imbrie.QPMembers
import imbrie.QPRun
import imbrie.QPEvents
import imbrie.QPObs
import imbrie.QPSectors

/-! # QPPrice · the field `price` from the price ladder

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §4.

`price_Ev`: for every volume and key, `law P (Ev L e) ≤ e^{−λ·scale e}`, from

* `Elem` (null price `0`, the mask product bound, the sign of `γ`),
* `Consts` (mask smallness, coupling, schedule),
* `LLA P γ ν C` and the normalized gap inequality `GapIneq` (CP2 (7.3), (7.5)),
* `SeedPrices` and `Dichotomy` (the seed hull, through CP2's explicit events).

The union bound is CP2 prices (7.4) / CP2 assembly (3.3): null `0`, mask `≤ ½e^{−λa}` (from
`½e^{−(λ+3)a}`), gap `≤ ⅙e^{−λa}`, seed hull `≤ ⅓e^{−λa}` (Type I and Type II bands, or the
prefix). Proved here: every reduction, the geometric sum over the grades of a band, and the
count-times-member bound `law_finUnion_le` (the shape of CP2's Type I row count (3.4) × row price,
and of the Type II catalogue count (6.10) × class price (6.8)). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory ImbrieModel QPCyl QPMembers QPRun QPEvents QPObs QPLadder

namespace QPPrice

variable {P : DisorderLaw}

/-! ## The null member -/

theorem law_nullEv (hE : Elem P) (T : Finset ℤ) : law P (nullEv T) = 0 := by
  have h : nullEv T = ⋃ x ∈ T, {ω : Disorder | ¬ BlockUnit ω x} := by
    ext ω
    simp only [nullEv, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  refine le_antisymm ?_ zero_le
  refine (measure_biUnion_finset_le T _).trans ?_
  simp only [hE.null_block, Finset.sum_const_zero, le_rfl]

/-! ## The mask member -/

/-- The arithmetic of RS 3.c.1: `(2ρ_0τ_0)^c ≤ ½e^{−λa}` from `2ρ_0τ_0 ≤ ½e^{−(λ+3)a_0}`,
`c ≥ 1`, `a ≤ a_0 c`. -/
theorem mask_arith {x lam : ℝ} {a1 a c : ℕ} (hx0 : 0 ≤ x) (hlam : 0 ≤ lam)
    (hx : x ≤ Real.exp (-(lam + 3) * a1) / 2) (hc : 1 ≤ c) (ha : (a : ℝ) ≤ a1 * c) :
    x ^ c ≤ Real.exp (-lam * a) / 2 := by
  have h1 : x ^ c ≤ (Real.exp (-(lam + 3) * a1) / 2) ^ c := pow_le_pow_left₀ hx0 hx c
  have h2 : (Real.exp (-(lam + 3) * a1) / 2) ^ c = Real.exp (-(lam + 3) * a1 * c) / 2 ^ c := by
    rw [div_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h3 : (2 : ℝ) ≤ 2 ^ c := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have h6 : lam * a ≤ lam * (a1 * c) := mul_le_mul_of_nonneg_left ha hlam
  have h7 : (0 : ℝ) ≤ a1 * c := by positivity
  have h4 : Real.exp (-(lam + 3) * a1 * c) ≤ Real.exp (-lam * a) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h5 : 0 < Real.exp (-(lam + 3) * a1 * c) := Real.exp_pos _
  calc x ^ c ≤ (Real.exp (-(lam + 3) * a1) / 2) ^ c := h1
    _ = Real.exp (-(lam + 3) * a1 * c) / 2 ^ c := h2
    _ ≤ Real.exp (-(lam + 3) * a1 * c) / 2 := div_le_div_of_nonneg_left h5.le (by norm_num) h3
    _ ≤ Real.exp (-lam * a) / 2 := by linarith

theorem law_maskMem_le {M : CD.Params} {F : RuleFam} {lam : ℝ} (hC : Consts M F P lam)
    (hE : Elem P) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    law P (maskMem F γ L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 2) := by
  unfold maskMem
  split_ifs with hk
  · obtain ⟨-, -, -, hle, ha⟩ := hk
    refine (hE.mask_prod _ hC.tau_pos _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((CD.box e).card : ℤ) = CD.hi e - CD.lo e + 1 := by
      simp only [CD.box, Int.card_Icc]
      omega
    have hc1 : 1 ≤ (CD.box e).card := by omega
    rw [hC.sched_P γ 1, ← hcard] at ha
    have ha' : (CD.scale e : ℝ) ≤ F.par.a 1 * (CD.box e).card := by exact_mod_cast ha
    exact mask_arith (by have := hC.tau_pos; positivity) hC.lam_nonneg hC.mask_small hc1 ha'
  · simp only [measure_empty, zero_le]

/-! ## The gap member -/

theorem law_gapMem_le {M : CD.Params} {F : RuleFam} {lam : ℝ} (hC : Consts M F P lam)
    (hE : Elem P) {γ ν C : ℝ} (hγ : F.InRange γ) (hLLA : LLA P γ ν C)
    (hg : GapIneq F lam ν C γ) (L : ℕ) (e : CD.Key) :
    law P (gapMem F γ L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 6) := by
  unfold gapMem
  split_ifs with hk
  · obtain ⟨⟨k, hks⟩, -, hlt, -, hcmp⟩ := hk
    have hsc : CD.scale e = F.par.a (k + 1) := by rw [hks, hC.sched_P]
    rw [hC.coupling γ hγ]
    have hs : gapSet |γ| (gapThr F.Cdim (F.P γ).ε F.bp.κB (CD.scale e)) (CD.lo e) (CD.hi e) =
        gapSet γ (gapThr F.Cdim (F.P γ).ε F.bp.κB (CD.scale e)) (CD.lo e) (CD.hi e) := by
      rcases le_or_gt 0 γ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, ← hE.gap_sign]
    rw [hs]
    have hδ : 0 < gapThr F.Cdim (F.P γ).ε F.bp.κB (CD.scale e) := gapThr_pos (hC.eps_pos γ hγ) _
    refine (hLLA (CD.lo e + 1) (CD.hi e - CD.lo e).toNat _ hδ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hn : (CD.hi e - CD.lo e).toNat ≤ F.Ccmp * F.par.a (k + 1) := by
      rw [← hsc]
      have hN : ((F.Ccmp * CD.scale e : ℕ) : ℤ) = (F.Ccmp : ℤ) * (CD.scale e : ℤ) := by
        push_cast
        ring
      rw [← hN] at hcmp
      generalize F.Ccmp * CD.scale e = N at hcmp ⊢
      omega
    have h := hg k _ hn
    rw [hsc]
    exact h
  · simp only [measure_empty, zero_le]

/-! ## The seed hull -/

/-- The geometric sum over the grades `n ≥ a` of a band (CP2 prices (5.3), (6.12)). -/
theorem law_iUnion_geom_le {s : ℕ → Set Disorder} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (a : ℕ)
    (hs : ∀ n, law P (s (a + n)) ≤ ENNReal.ofReal (r ^ (a + n))) :
    law P (⋃ n, s (a + n)) ≤ ENNReal.ofReal (2 * r ^ a) := by
  have hr1 : r < 1 := by linarith
  have hsum : Summable (fun n : ℕ => r ^ (a + n)) := by
    have := (summable_geometric_of_lt_one h0 hr1).mul_left (r ^ a)
    simpa only [pow_add] using this
  have htsum : ∑' n : ℕ, r ^ (a + n) = r ^ a * (1 - r)⁻¹ := by
    simp_rw [pow_add]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 hr1]
  calc law P (⋃ n, s (a + n)) ≤ ∑' n, law P (s (a + n)) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (r ^ (a + n)) := ENNReal.tsum_le_tsum hs
    _ = ENNReal.ofReal (∑' n, r ^ (a + n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (2 * r ^ a) := by
        apply ENNReal.ofReal_le_ofReal
        rw [htsum]
        have hra : 0 ≤ r ^ a := pow_nonneg h0 a
        have hinv : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        calc r ^ a * (1 - r)⁻¹ ≤ r ^ a * 2 := mul_le_mul_of_nonneg_left hinv hra
          _ = 2 * r ^ a := mul_comm _ _

/-- **Count times member price** (CP2 prices (3.4) × (4.2)/(4.7) for Type I rows; (6.10) × (6.8)
for Type II classes): a union over a finite catalogue. -/
theorem law_finUnion_le {ι : Type*} (S : Finset ι) (E : ι → Set Disorder) {q : ℝ}
    (h : ∀ i ∈ S, law P (E i) ≤ ENNReal.ofReal q) :
    law P (⋃ i ∈ S, E i) ≤ ENNReal.ofReal (S.card * q) := by
  refine (measure_biUnion_finset_le S E).trans ?_
  calc ∑ i ∈ S, law P (E i) ≤ ∑ i ∈ S, ENNReal.ofReal q := Finset.sum_le_sum h
    _ = ENNReal.ofReal (S.card * q) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

theorem cylHull_empty (T : Finset ℤ) : cylHull T (∅ : Set Disorder) = ∅ := by
  ext ω
  simp only [cylHull, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, exists_false]

/-- **The price of the seed hull** from the explicit events and the dichotomy. -/
theorem law_seedHull_le {F : RuleFam} {γ lam : ℝ} (hS : SeedPrices P F γ lam)
    (hD : Dichotomy F γ) (hmono : StrictMono (F.P γ).a) (L : ℕ) (e : CD.Key) :
    law P (cylHull (CD.box e) (seedObs F γ L e)) ≤
      ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3) := by
  by_cases hne : (seedObs F γ L e).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, cylHull_empty]
    simp only [measure_empty, zero_le]
  obtain ⟨ω₀, -, -, j, hj⟩ := hne
  rcases scale_of_seedKey F hj with ⟨-, hsc⟩ | ⟨j', -, hsc⟩
  · -- the prefix scale: no low-frequency and no cap seeds have this key
    have hsub : seedObs F γ L e ⊆ hS.pre L e := by
      intro ω h
      rcases hD.split L e h with (h1 | h1) | h1
      · exact hS.pre_cover L e h1
      · obtain ⟨k, hk⟩ := scale_of_lowObs F h1
        rw [hsc] at hk
        exact absurd hk (hmono (Nat.succ_pos k)).ne
      · obtain ⟨k, hk⟩ := scale_of_capObs F h1
        rw [hsc] at hk
        exact absurd hk (hmono (Nat.succ_pos k)).ne
    exact (law_cylHull_le P (hS.pre_local L e) hsub).trans (hS.pre_price L e)
  · -- a regular scale: no prefix seed has this key
    have ha1 : 1 ≤ CD.scale e := by
      rw [hsc]
      exact (Nat.succ_le_succ (Nat.zero_le j')).trans (hmono.id_le (j' + 1))
    set a := CD.scale e with ha
    have hloc : DepOn ((⋃ n, hS.typeI L e (a + n)) ∪ (⋃ n, hS.typeII L e (a + n))) (CD.box e) :=
      (DepOn.iUnion fun _ => hS.typeI_local L e _).union
        (DepOn.iUnion fun _ => hS.typeII_local L e _)
    have hsub : seedObs F γ L e ⊆ (⋃ n, hS.typeI L e (a + n)) ∪ (⋃ n, hS.typeII L e (a + n)) := by
      intro ω h
      rcases hD.split L e h with (h1 | h1) | h1
      · have := scale_of_preObs F h1
        rw [← ha, hsc] at this
        exact absurd this (hmono (Nat.succ_pos j')).ne'
      · exact Or.inl (hS.typeI_cover L e h1)
      · exact Or.inr (hS.typeII_cover L e h1)
    refine (law_cylHull_le P hloc hsub).trans ((measure_union_le _ _).trans ?_)
    have h1 := law_iUnion_geom_le (P := P) hS.rI_nonneg hS.rI_le a
      (fun n => hS.typeI_price L e (a + n))
    have h2 := law_iUnion_geom_le (P := P) hS.rII_nonneg hS.rII_le a
      (fun n => hS.typeII_price L e (a + n))
    refine (add_le_add h1 h2).trans ?_
    have hrI := pow_nonneg hS.rI_nonneg a
    have hrII := pow_nonneg hS.rII_nonneg a
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := hS.band a ha1
    linarith

/-! ## The field `price` -/

/-- **The field `price` of `MachineReadout` for the run's events** (CP2 assembly §3, (3.3)–(3.4)). -/
theorem price_Ev {M : CD.Params} {F : RuleFam} {lam γ ν C : ℝ} (hC : Consts M F P lam)
    (hE : Elem P) (hγ : F.InRange γ) (hLLA : LLA P γ ν C) (hg : GapIneq F lam ν C γ)
    (hS : SeedPrices P F γ lam) (hD : Dichotomy F γ) (L : ℕ) (e : CD.Key) :
    law P (Ev F γ L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e)) := by
  have hmono : StrictMono (F.P γ).a := by
    have : (F.P γ).a = F.par.a := funext (hC.sched_P γ)
    rw [this]
    exact QPSectors.par_strictMono F.par
  have hx : 0 < Real.exp (-lam * CD.scale e) := Real.exp_pos _
  unfold Ev
  calc law P (nullEv (CD.box e) ∪ maskMem F γ L e ∪ gapMem F γ L e ∪
        cylHull (CD.box e) (seedObs F γ L e))
      ≤ law P (nullEv (CD.box e)) + law P (maskMem F γ L e) + law P (gapMem F γ L e) +
          law P (cylHull (CD.box e) (seedObs F γ L e)) := by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal 0 + ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 2) +
          ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 6) +
          ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3) := by
        gcongr
        · rw [law_nullEv hE]
          simp only [ENNReal.ofReal_zero, le_rfl]
        · exact law_maskMem_le hC hE γ L e
        · exact law_gapMem_le hC hE hγ hLLA hg L e
        · exact law_seedHull_le hS hD hmono L e
    _ = ENNReal.ofReal (Real.exp (-lam * CD.scale e)) := by
        rw [← ENNReal.ofReal_add le_rfl (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end QPPrice
