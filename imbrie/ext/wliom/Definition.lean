/-
Weak localization by integrals of motion (WLIOM): the tails of the dressed operators decay
faster than every power of the distance, and nothing more is asked.

* `MBL.WLIOMWitness`, `MBL.IsWLIOMLocalized`: the definition.
* `MBL.IsPLIOMLocalized.wliom`: every PLIOM-localized ensemble is WLIOM localized, with the same
  dressing and the same probability exponent. Hence also `MBL.IsALIOMLocalized.wliom` and
  `MBL.IsLIOMLocalized.wliom`.

Informal statement. There are unitaries `U_L(ω)` and one exponent `α > 0` such that, with
`τ^a_i = U† σ^a_i U`:

* conservation:  `[H_L, τ^z_i] = 0` for all sites `i` (a.s.);
* tails:         for every power `k` there is `K_k` with
                 `sup_L sup_i P(C^k_i > M) ≤ K_k * M^(-α)`, where
                 `C^k_i = max_a sup_r (r + 1)^k ‖τ^a_i - Π_{i,r} τ^a_i‖`.

The probability exponent `α` is the same for every power. If it were allowed to depend on
`k`, the class would not ask for more than a polynomial decay: a bound `K M^{-α}` at the
weight `(r + 1)^k` only sees the product `k α`.
-/
import imbrie.ext.relations.LIOMToPLIOM

open MeasureTheory Matrix

noncomputable section

namespace MBL

/-- Data witnessing weak localization by integrals of motion (WLIOM) of the ensemble `H`: as
`PLIOMWitness`, with the polynomial weights `(r + 1)^k` for every `k` in place of
`e^{(r/ξ)^β}`. One dressing and one probability exponent serve every power; only the
prefactor depends on `k`. -/
structure WLIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  /-- tail exponent, the same for every power: `P(C^k_i > M) ≤ K_k * M^(-α)` -/
  α : ℝ
  α_pos : 0 < α
  /-- the dressing unitaries -/
  U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ
  /-- the l-bits `τ^z_i` commute with the Hamiltonian -/
  conserved : ∀ L, ∀ᵐ ω ∂μ, ∀ i : Fin L, Commute (H L ω) (lbit (U L ω) i 2)
  /-- power-law tail of the localization constant at every polynomial weight, uniform in `L`
  and `i` -/
  tail_bound : ∀ k : ℕ, ∃ K : ℝ, ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < ((r : ℝ) + 1) ^ k * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weak (superpolynomial) localization of an ensemble. -/
def IsWLIOMLocalized (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (WLIOMWitness μ H)

/-! ### PLIOM implies WLIOM -/

/-- A stretched exponential dominates every power: `(r + 1)^k ≤ C e^{(r/ξ)^β}`. -/
theorem exists_pow_le_stretched {ξ β : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ((r : ℝ) + 1) ^ k ≤ C * Real.exp (((r : ℝ) / ξ) ^ β) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((k : ℝ) / β)
  have hkm : (k : ℝ) ≤ β * m := by
    rw [div_le_iff₀ hβ] at hm
    linarith
  refine ⟨(ξ + 1) ^ k + (2 * ξ) ^ k * (m.factorial : ℝ), by positivity, fun r => ?_⟩
  have he1 : 1 ≤ Real.exp (((r : ℝ) / ξ) ^ β) :=
    Real.one_le_exp (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg r) hξ.le) β)
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rcases le_or_gt (r : ℝ) ξ with hr | hr
  · calc ((r : ℝ) + 1) ^ k ≤ (ξ + 1) ^ k := by gcongr
      _ ≤ (ξ + 1) ^ k * Real.exp (((r : ℝ) / ξ) ^ β) :=
          le_mul_of_one_le_right (by positivity) he1
      _ ≤ _ := by
          have : 0 ≤ (2 * ξ) ^ k * (m.factorial : ℝ) * Real.exp (((r : ℝ) / ξ) ^ β) := by
            positivity
          nlinarith
  · have hr1 : (1 : ℝ) ≤ r := by
      have : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [h0] at hr
          simp only [Nat.cast_zero] at hr
          linarith
        · exact h0
      exact_mod_cast this
    set t : ℝ := (r : ℝ) / ξ with ht
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hξ]
      linarith
    have ht0 : 0 ≤ t := by linarith
    have hrt : (r : ℝ) = ξ * t := by
      rw [ht]
      field_simp
    -- `t^k ≤ (t^β)^m ≤ m! e^{t^β}`
    have hpow : t ^ k ≤ (t ^ β) ^ m := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_natCast (t ^ β) m, ← Real.rpow_mul ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht1 hkm
    have hexp : (t ^ β) ^ m ≤ (m.factorial : ℝ) * Real.exp (t ^ β) := by
      have h := Real.pow_div_factorial_le_exp (t ^ β) (Real.rpow_nonneg ht0 β) m
      rw [div_le_iff₀ hfac] at h
      linarith
    calc ((r : ℝ) + 1) ^ k ≤ (2 * (r : ℝ)) ^ k := by gcongr; linarith
      _ = (2 * ξ) ^ k * t ^ k := by rw [hrt, ← mul_pow]; ring
      _ ≤ (2 * ξ) ^ k * ((m.factorial : ℝ) * Real.exp (t ^ β)) := by
          gcongr
          exact hpow.trans hexp
      _ ≤ _ := by
          have : 0 ≤ (ξ + 1) ^ k * Real.exp (t ^ β) := by positivity
          nlinarith

/-- A PLIOM witness is a WLIOM witness with the same dressing and probability exponent. -/
def PLIOMWitness.toWLIOM {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}
    (w : PLIOMWitness μ H) : WLIOMWitness μ H where
  α := w.α
  α_pos := w.α_pos
  U := w.U
  conserved := w.conserved
  tail_bound := by
    intro k
    obtain ⟨C, hC, hle⟩ := exists_pow_le_stretched w.ξ_pos w.β_pos k
    refine ⟨C ^ w.α * w.K, fun L i M hM => ?_⟩
    have hsub : {ω | ∃ (a : Fin 3) (r : ℕ), M < ((r : ℝ) + 1) ^ k * tail (w.U L ω) i a r} ⊆
        {ω | ∃ (a : Fin 3) (r : ℕ),
          M / C < Real.exp (((r : ℝ) / w.ξ) ^ w.β) * tail (w.U L ω) i a r} := by
      rintro ω ⟨a, r, h⟩
      refine ⟨a, r, ?_⟩
      have ht : 0 ≤ tail (w.U L ω) i a r := by
        unfold tail opNorm
        exact norm_nonneg _
      have := mul_le_mul_of_nonneg_right (hle r) ht
      change M / C < Real.exp (((r : ℝ) / w.ξ) ^ w.β) * tail (w.U L ω) i a r
      rw [div_lt_iff₀ hC]
      nlinarith
    refine (measure_mono hsub).trans ((w.tail_bound L i (M / C) (by positivity)).trans_eq ?_)
    congr 1
    rw [Real.div_rpow hM.le hC.le, Real.rpow_neg hC.le, div_inv_eq_mul]
    ring

theorem IsPLIOMLocalized.wliom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} {β : ℝ} (h : IsPLIOMLocalized μ H β) : IsWLIOMLocalized μ H := by
  obtain ⟨w, _⟩ := h
  exact ⟨w.toWLIOM⟩

theorem IsALIOMLocalized.wliom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsALIOMLocalized μ H) : IsWLIOMLocalized μ H :=
  (h (1 / 2) (by norm_num) (by norm_num)).wliom

theorem IsLIOMLocalized.wliom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsLIOMLocalized μ H) : IsWLIOMLocalized μ H :=
  h.pliom.wliom

end MBL
