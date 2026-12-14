import imbrie.MasterStatement
import imbrie.QuasiEndgame
import imbrie.Weak
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From the master frame hypothesis to the targets

`quasi_tail_law` is Proposition 2.1 (with `α = 1`, rate `μ_w = 1`); then
`stretchedStatement_of_masterFrame`, `qaStatement_of_masterFrame`,
`waStatement_of_masterFrame`.
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Master

/-- The constant in the uniform bound `(r+1) w(r) e^{-r/2} ≤ e^b`. -/
def supB (κ : ℝ) : ℝ := κ * (12 * (κ + 1)) ^ 2 + 12 * (κ + 1) + 1 / 2

theorem exponent_bound {κ : ℝ} (hκ : 0 < κ) {u : ℝ} (hu : 0 ≤ u) :
    κ * u ^ 2 + u - u ^ 3 / 12 ≤ κ * (12 * (κ + 1)) ^ 2 + 12 * (κ + 1) := by
  set u0 := 12 * (κ + 1) with hu0
  have h0 : 12 ≤ u0 := by rw [hu0]; linarith
  by_cases h : u0 ≤ u
  · have h1 : u ≤ u ^ 2 := by nlinarith
    have h2 : (κ + 1) * u ^ 2 ≤ u ^ 3 / 12 := by nlinarith [sq_nonneg u]
    have : 0 ≤ κ * u0 ^ 2 + u0 := by positivity
    nlinarith
  · rw [not_le] at h
    have h1 : κ * u ^ 2 ≤ κ * u0 ^ 2 := by gcongr
    have h3 : 0 ≤ u ^ 3 / 12 := by positivity
    linarith

theorem sup_bound {κ : ℝ} (hκ : 0 < κ) (r : ℕ) :
    Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2) * ((r : ℝ) + 1) * Real.exp (-((r : ℝ) / 2)) ≤
      Real.exp (supB κ) := by
  have hr : (0 : ℝ) < 1 + (r : ℝ) := by positivity
  set u := Real.log (1 + (r : ℝ)) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hexp : Real.exp u = 1 + (r : ℝ) := Real.exp_log hr
  have h4 := Real.sum_le_exp_of_nonneg hu0 4
  have h3 : u ^ 3 / 6 ≤ 1 + (r : ℝ) := by
    rw [← hexp]
    have : u ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      positivity
    exact this.trans h4
  have hb := exponent_bound hκ hu0
  have : (r : ℝ) + 1 = Real.exp u := by rw [hexp]; ring
  rw [this, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  unfold supB
  have : (r : ℝ) / 2 ≥ u ^ 3 / 12 - 1 / 2 := by linarith
  linarith

/-- Deterministic step: radius at most `m` and the two size conditions on `M` make the weighted
tail at most `M` for every `r`. -/
theorem weighted_tail_le {κ Kw M tl : ℝ} {R m r : ℕ} (hκ : 0 < κ) (hKw : 0 < Kw)
    (hRm : R ≤ m) (hM1 : 2 * Real.exp (κ * Real.log (1 + 2 * (m : ℝ)) ^ 2) ≤ M)
    (hM2 : 2 * Kw * Real.exp (supB κ) ≤ M) (htl0 : 0 ≤ tl) (htl2 : tl ≤ 2)
    (htl : R ≤ r → tl ≤ 2 * Kw * (2 * (R : ℝ) + 1) * Real.exp (-((r : ℝ) - R))) :
    Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2) * tl ≤ M := by
  by_cases hr : r ≤ 2 * m
  · have hr' : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr
    have hl0 : 0 ≤ Real.log (1 + (r : ℝ)) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have hl : Real.log (1 + (r : ℝ)) ≤ Real.log (1 + 2 * (m : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsq : Real.log (1 + (r : ℝ)) ^ 2 ≤ Real.log (1 + 2 * (m : ℝ)) ^ 2 := by gcongr
    have : Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2) ≤
        Real.exp (κ * Real.log (1 + 2 * (m : ℝ)) ^ 2) :=
      Real.exp_le_exp.2 (by gcongr)
    calc _ ≤ Real.exp (κ * Real.log (1 + 2 * (m : ℝ)) ^ 2) * 2 :=
          mul_le_mul this htl2 htl0 (Real.exp_pos _).le
      _ ≤ M := by linarith
  · rw [not_le] at hr
    have hRr : R ≤ r := by omega
    have h2R : (2 * (R : ℝ) + 1) ≤ (r : ℝ) + 1 := by
      have : 2 * R ≤ r := by omega
      have : (2 * R : ℝ) ≤ r := by exact_mod_cast this
      linarith
    have hhalf : -((r : ℝ) - R) ≤ -((r : ℝ) / 2) := by
      have : 2 * R ≤ r := by omega
      have : (2 * R : ℝ) ≤ r := by exact_mod_cast this
      linarith
    have h1 := htl hRr
    have h3 : tl ≤ 2 * Kw * ((r : ℝ) + 1) * Real.exp (-((r : ℝ) / 2)) := by
      refine h1.trans ?_
      have := Real.exp_le_exp.2 hhalf
      have hp : 0 ≤ 2 * Kw := by positivity
      gcongr
    have hs := sup_bound hκ r
    calc _ ≤ Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2) *
          (2 * Kw * ((r : ℝ) + 1) * Real.exp (-((r : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 2 * Kw * (Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2) * ((r : ℝ) + 1) *
            Real.exp (-((r : ℝ) / 2))) := by ring
      _ ≤ 2 * Kw * Real.exp (supB κ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ M := hM2

/-- The scale `q₁` beyond which `c q^ζ ≥ 8κ q²`. -/
def qOne (κ c ζ : ℝ) : ℝ := (8 * κ / c) ^ (1 / (ζ - 2))

theorem stretched_bound {κ c ζ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hζ : 2 < ζ) {q : ℝ}
    (hq : 0 ≤ q) : 4 * κ * q ^ 2 - c * q ^ ζ ≤ 4 * κ * qOne κ c ζ ^ 2 := by
  have hq1 : 0 < qOne κ c ζ := Real.rpow_pos_of_pos (by positivity) _
  have hζ2 : 0 < ζ - 2 := by linarith
  by_cases h : qOne κ c ζ ≤ q
  · have hpow : 8 * κ / c ≤ q ^ (ζ - 2) := by
      have := Real.rpow_le_rpow hq1.le h hζ2.le
      rwa [qOne, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hζ2.ne',
        Real.rpow_one] at this
    have hqpos : 0 < q := hq1.trans_le h
    have : q ^ ζ = q ^ 2 * q ^ (ζ - 2) := by
      rw [show (q ^ 2 : ℝ) = q ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hqpos]
      congr 1; ring
    have h8 : 8 * κ ≤ c * q ^ (ζ - 2) := by
      have := (div_le_iff₀ hc).1 hpow
      linarith
    have : c * q ^ ζ ≥ 8 * κ * q ^ 2 := by
      rw [‹q ^ ζ = _›]
      nlinarith [sq_nonneg q]
    have : 0 ≤ 4 * κ * qOne κ c ζ ^ 2 := by positivity
    nlinarith [sq_nonneg q]
  · rw [not_le] at h
    have h1 : q ^ 2 ≤ qOne κ c ζ ^ 2 := by gcongr
    have h2 : 0 ≤ c * q ^ ζ := by positivity
    nlinarith

/-- Proposition 2.1 of the reduction document with `α = 1` and `μ_w = 1`: the two clauses of the
master frame give the `K/M` law for the quasi-polynomially weighted tails. `K` depends only on
`κ, ζ, C₀, c₀, K_w`. -/
theorem quasi_tail_law {ζ C₀ c₀ Kw κ : ℝ} (hζ : 2 < ζ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hKw : 0 < Kw) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : DisorderLaw) (L : ℕ) (V : Disorder → unitaryGroup (Config L) ℂ)
      (R : Disorder → Fin L → ℕ),
      (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
        tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))) →
      (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
        ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ))) →
      ∀ (i : Fin L) (M : ℝ), 0 < M →
        law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω) i a r} ≤ ENNReal.ofReal (K / M) := by
  set M0 : ℝ := max (2 * Real.exp (4 * κ)) (2 * Kw * Real.exp (supB κ)) with hM0
  have hM0pos : 0 < M0 := lt_max_of_lt_left (by positivity)
  set G : ℝ := Real.exp (4 * κ * qOne κ c₀ ζ ^ 2) with hG
  set K : ℝ := max M0 (2 * C₀ * G) with hK
  refine ⟨K, lt_max_of_lt_left hM0pos, ?_⟩
  intro P L V R hae hlaw i M hM
  by_cases hMM : M ≤ M0
  · calc law P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (K / M) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ hM]
        linarith [le_max_left M0 (2 * C₀ * G)]
  · rw [not_le] at hMM
    have hM2 : 2 * Kw * Real.exp (supB κ) ≤ M :=
      (le_max_right _ _).trans hMM.le
    have hM3 : 2 * Real.exp (4 * κ) < M := lt_of_le_of_lt (le_max_left _ _) hMM
    set t : ℝ := Real.log (M / 2) with ht
    have hMhalf : 0 < M / 2 := by positivity
    have hexpt : Real.exp t = M / 2 := Real.exp_log hMhalf
    have ht4 : 4 * κ ≤ t := by
      rw [ht, Real.le_log_iff_exp_le hMhalf]
      linarith
    set s : ℝ := Real.sqrt (t / κ) with hs
    have hs2 : 2 ≤ s := by
      rw [hs]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hκ]
      linarith
    have hs_sq : s ^ 2 = t / κ := Real.sq_sqrt (by have : 0 < t := by linarith
                                                   positivity)
    have hκs : κ * s ^ 2 = t := by rw [hs_sq]; field_simp
    have hes : 1 ≤ Real.exp s := Real.one_le_exp (by linarith)
    set m : ℕ := ⌊(Real.exp s - 1) / 2⌋₊ with hm
    have hm1 : (m : ℝ) ≤ (Real.exp s - 1) / 2 := Nat.floor_le (by linarith)
    have hm2 : (Real.exp s - 1) / 2 < m + 1 := Nat.lt_floor_add_one _
    -- first size condition
    have hM1 : 2 * Real.exp (κ * Real.log (1 + 2 * (m : ℝ)) ^ 2) ≤ M := by
      have hpos : (0 : ℝ) < 1 + 2 * (m : ℝ) := by positivity
      have hl : Real.log (1 + 2 * (m : ℝ)) ≤ s :=
        (Real.log_le_iff_le_exp hpos).2 (by linarith)
      have hl0 : 0 ≤ Real.log (1 + 2 * (m : ℝ)) :=
        Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hsq : Real.log (1 + 2 * (m : ℝ)) ^ 2 ≤ s ^ 2 := by gcongr
      have : Real.exp (κ * Real.log (1 + 2 * (m : ℝ)) ^ 2) ≤ Real.exp t :=
        Real.exp_le_exp.2 (by rw [← hκs]; gcongr)
      rw [hexpt] at this
      linarith
    -- the event is contained in a null set plus `{m < R}`
    have hsub : {ω | ∃ a r, M < quasiWeight κ r * tail (V ω) i a r} ⊆
        {ω | ¬ ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))} ∪
        {ω | m < R ω i} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
      obtain ⟨hprop, hRm⟩ := hn
      obtain ⟨a, r, hlt⟩ := hω
      have := weighted_tail_le hκ hKw hRm hM1 hM2 (tail_nonneg (V ω) i a r)
        (WeakLink.tail_le_two (V ω) i a r) (hprop i a r)
      exact absurd hlt (not_lt.2 this)
    have hnull : law P {ω | ¬ ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))}
        = 0 := ae_iff.mp hae
    -- the real bound
    have hq : s / 2 ≤ Real.log (Real.exp 1 + m) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have h1 : Real.exp 1 ≤ Real.exp (s / 2) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hreal : C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ) ≤ K / M := by
      have hq0 : 0 ≤ s / 2 := by linarith
      have h1 : (s / 2) ^ ζ ≤ Real.log (Real.exp 1 + m) ^ ζ :=
        Real.rpow_le_rpow hq0 hq (by linarith)
      have h2 : Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ) ≤ Real.exp (-c₀ * (s / 2) ^ ζ) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h3 := stretched_bound hκ hc₀ hζ hq0
      have ht' : 4 * κ * (s / 2) ^ 2 = t := by rw [← hκs]; ring
      rw [ht'] at h3
      have h4 : Real.exp (-c₀ * (s / 2) ^ ζ) ≤ G * Real.exp (-t) := by
        rw [hG, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h5 : Real.exp (-t) = 2 / M := by
        rw [Real.exp_neg, hexpt]; field_simp
      rw [h5] at h4
      have h6 : C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ) ≤ C₀ * (G * (2 / M)) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) hC₀.le
      refine h6.trans ?_
      have : C₀ * (G * (2 / M)) = 2 * C₀ * G / M := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hM.le
    calc law P _ ≤ law P ({ω | ¬ ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
          tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-((r : ℝ) - R ω i))} ∪
        {ω | m < R ω i}) := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (K / M) := by
        rw [hnull]
        exact add_le_add le_rfl ((hlaw i m).trans (ENNReal.ofReal_le_ofReal hreal))
      _ = _ := zero_add _

theorem stretchedStatement_of_masterFrame {P : DisorderLaw} (h : MasterFrame P) :
    StretchedStatement P := by
  intro ν C hν
  by_cases hC : C ≤ 0
  · refine ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, ?_⟩
    intro γ t _ _ lla
    exact (LLAVacuous.not_LLA_of_nonpos hC lla).elim
  · rw [not_le] at hC
    obtain ⟨γ₀, ζ, C₀, c₀, Kw, hγ₀, hζ, hC₀, hc₀, hKw, run⟩ := h ν (max C 1) hν (le_max_right _ _)
    obtain ⟨K, hK, tails⟩ := quasi_tail_law (κ := 1) hζ hC₀ hc₀ (by linarith) one_pos
    refine ⟨1, 1, K, max 1 (-Real.log (γ₀ / 2)), one_pos, one_pos, hK,
      lt_max_of_lt_left one_pos, ?_⟩
    intro γ t hT hγ lla o L
    have hγpos : 0 < |γ| := by rw [hγ]; exact Real.exp_pos _
    have hγlt : |γ| < γ₀ := by
      have h1 : -t ≤ Real.log (γ₀ / 2) := by
        have := (le_max_right 1 (-Real.log (γ₀ / 2))).trans hT
        linarith
      have h2 : Real.exp (-t) ≤ γ₀ / 2 := by
        calc Real.exp (-t) ≤ Real.exp (Real.log (γ₀ / 2)) := Real.exp_le_exp.2 h1
          _ = γ₀ / 2 := Real.exp_log (by positivity)
      rw [hγ]; linarith
    have lla' : LLA P γ ν (max C 1) := LLA.mono_C hC (le_max_left _ _) lla
    obtain ⟨V, R, diag, hae, hlaw⟩ := run γ hγpos hγlt lla' o L
    exact (show ExactLocalFrameAt P 1 K γ o L from
      ⟨V, diag, fun i M hM => tails P L V R hae hlaw i M hM⟩).localFrameAt (Real.exp_nonneg _)

theorem qaStatement_of_masterFrame {P : DisorderLaw} (h : MasterFrame P) : QAStatement P := by
  intro ν C hν
  by_cases hC : C ≤ 0
  · exact ⟨1, one_pos, fun γ _ lla => (LLAVacuous.not_LLA_of_nonpos hC lla).elim⟩
  · rw [not_le] at hC
    obtain ⟨γ₀, ζ, C₀, c₀, Kw, hγ₀, hζ, hC₀, hc₀, hKw, run⟩ := h ν (max C 1) hν (le_max_right _ _)
    obtain ⟨K, hK, tails⟩ := quasi_tail_law (κ := 1) hζ hC₀ hc₀ (by linarith) one_pos
    refine ⟨γ₀ / 2, by positivity, ?_⟩
    intro γ hγ lla
    by_cases hz : γ = 0
    · subst hz
      exact isQLAIOMLocalized_zero P
    · have hγpos : 0 < |γ| := abs_pos.2 hz
      have hγlt : |γ| < γ₀ := by linarith
      have lla' : LLA P γ ν (max C 1) := LLA.mono_C hC (le_max_left _ _) lla
      have step := fun L => run γ hγpos hγlt lla' 0 L
      choose V R diag hae hlaw using step
      refine ⟨{ κ := 1, K := K, α := 1, κ_pos := one_pos, α_pos := one_pos,
                U := fun L => V L,
                D := fun L ω => Imbrie.inEigenbasis (V L ω) (hamiltonian γ L ω),
                diagonal := fun L ω => diag L ω,
                ε := fun _ => 0, ε_tendsto := tendsto_const_nhds,
                approx := ?_, tail_bound := ?_ }⟩
      · intro L
        exact Filter.Eventually.of_forall fun ω => by simp [opNorm]
      · intro L i M hM
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact tails P L (V L) (R L) (hae L) (hlaw L) i M hM

theorem waStatement_of_masterFrame {P : DisorderLaw} (h : MasterFrame P) : WAStatement P :=
  waStatement_of_qaStatement (qaStatement_of_masterFrame h)

end ImbrieModel.Master
