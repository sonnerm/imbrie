/-
Ensemble localization implies single-sample localization, almost surely.

`MBL.isLIOMLocalizedSample_ae`: if the ensemble `H` satisfies
`MBL.IsLIOMLocalized μ H`, then for `μ`-almost every `ω` the single sequence
`fun L => H L ω` satisfies `MBL.IsLIOMLocalizedSample`, with the same
unitaries and the same localization length.

Proof. Put `p = ⌈3/α⌉`. By the union bound over the `L` sites and the tail
bound of the ensemble witness, the event "some site of the chain of length `L`
has localization constant above `L^p`" has (outer) measure at most
`|K| / L^2`. This is summable, so by Borel–Cantelli almost every `ω` lies in
only finitely many of these events. For the remaining finitely many lengths
the localization constants are finite, because the tail vanishes once the
ball covers the chain.

The argument does not use the form of the weight `e^{r/ξ}`. It is written for an
arbitrary weight `g r ≥ 0`, and `relations/LIOMToPLIOM.lean` applies it to the
stretched exponential.

The converse does not hold. The sample property is an almost-sure property of
`ω`, and it does not control the probabilities `μ {C_i > M}` uniformly in `L`
and `i`. On a one-point probability space the ensemble definition forces a
bound on `C_i` that is uniform in `L`, which the sample definition does not.
-/
import imbrie.ext.common.SiteOps

open MeasureTheory Matrix Filter

noncomputable section

namespace MBL

theorem tail_nonneg {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ)
    (i : Fin L) (a : Fin 3) (r : ℕ) : 0 ≤ tail U i a r := by
  unfold tail opNorm
  exact norm_nonneg _

theorem ball_eq_univ {L : ℕ} (i : Fin L) {r : ℕ} (h : L ≤ r) :
    ball i r = Finset.univ := by
  ext j
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have := i.isLt
  have := j.isLt
  omega

/-- Once the ball covers the chain there is nothing to truncate. -/
theorem tail_eq_zero {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ)
    (i : Fin L) (a : Fin 3) {r : ℕ} (h : L ≤ r) : tail U i a r = 0 := by
  simp [tail, ball_eq_univ i h, localize_univ, opNorm]

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Borel–Cantelli for an arbitrary weight -/

/-- The event that some site of the chain of length `L` has a `g`-weighted tail
above `L^p`. -/
def badEvent (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ) (g : ℕ → ℝ)
    (p : ℕ) (L : ℕ) : Set Ω :=
  {ω | ∃ (i : Fin L) (a : Fin 3) (r : ℕ), (L : ℝ) ^ p < g r * tail (U L ω) i a r}

/-- For `1 ≤ x` and `3 ≤ p * α`: `x * (x^p)^(-α) ≤ (x^2)⁻¹`. -/
theorem mul_rpow_le_inv_sq {x α : ℝ} {p : ℕ} (hx : 1 ≤ x) (hp : 3 ≤ p * α) :
    x * (x ^ p) ^ (-α) ≤ (x ^ 2)⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : (x ^ p) ^ (-α) = x ^ (-((p : ℝ) * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have h2 : x ^ (-((p : ℝ) * α)) ≤ x ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h3 : x ^ (-(3 : ℝ)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  calc
    x * (x ^ p) ^ (-α) ≤ x * (x ^ 3)⁻¹ := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (h2.trans_eq h3) hx0.le
    _ = (x ^ 2)⁻¹ := by
      field_simp

theorem measure_badEvent_le {μ : Measure Ω}
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ) (g : ℕ → ℝ) {K α : ℝ}
    (htail : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
      μ {ω | ∃ (a : Fin 3) (r : ℕ), M < g r * tail (U L ω) i a r}
        ≤ ENNReal.ofReal (K * M ^ (-α)))
    {p : ℕ} (hp : 3 ≤ p * α) (L : ℕ) :
    μ (badEvent U g p L) ≤ ENNReal.ofReal (|K| * ((L : ℝ) ^ 2)⁻¹) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have he : badEvent U g p 0 = ∅ := by
      ext ω
      refine iff_of_false ?_ (Set.notMem_empty ω)
      rintro ⟨i, -⟩
      exact i.elim0
    simp [he]
  have hx : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hM : (0 : ℝ) < (L : ℝ) ^ p := by positivity
  have hsub : badEvent U g p L ⊆ ⋃ i : Fin L,
      {ω | ∃ (a : Fin 3) (r : ℕ), (L : ℝ) ^ p < g r * tail (U L ω) i a r} := by
    rintro ω ⟨i, a, r, h⟩
    exact Set.mem_iUnion.mpr ⟨i, a, r, h⟩
  calc
    μ (badEvent U g p L) ≤ ∑ i : Fin L, μ {ω | ∃ (a : Fin 3) (r : ℕ),
        (L : ℝ) ^ p < g r * tail (U L ω) i a r} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _i : Fin L, ENNReal.ofReal (K * ((L : ℝ) ^ p) ^ (-α)) :=
      Finset.sum_le_sum fun i _ => htail L i _ hM
    _ = ENNReal.ofReal ((L : ℝ) * (K * ((L : ℝ) ^ p) ^ (-α))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (|K| * ((L : ℝ) ^ 2)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      have hr : 0 ≤ ((L : ℝ) ^ p) ^ (-α) := Real.rpow_nonneg hM.le _
      calc
        (L : ℝ) * (K * ((L : ℝ) ^ p) ^ (-α))
            ≤ (L : ℝ) * (|K| * ((L : ℝ) ^ p) ^ (-α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self _) hr) (Nat.cast_nonneg L)
        _ = |K| * ((L : ℝ) * ((L : ℝ) ^ p) ^ (-α)) := by ring
        _ ≤ |K| * ((L : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (mul_rpow_le_inv_sq hx hp) (abs_nonneg _)

theorem tsum_measure_badEvent_ne_top {μ : Measure Ω}
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ) (g : ℕ → ℝ) {K α : ℝ}
    (htail : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
      μ {ω | ∃ (a : Fin 3) (r : ℕ), M < g r * tail (U L ω) i a r}
        ≤ ENNReal.ofReal (K * M ^ (-α)))
    {p : ℕ} (hp : 3 ≤ p * α) :
    (∑' L, μ (badEvent U g p L)) ≠ ⊤ := by
  have hs : Summable fun L : ℕ => |K| * ((L : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  have hn : ∀ L : ℕ, 0 ≤ |K| * ((L : ℝ) ^ 2)⁻¹ := fun L => by positivity
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (measure_badEvent_le U g htail hp))
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact ENNReal.ofReal_ne_top

/-- If the weighted tails of a single sequence of dressings are at most `L^p` for all
large `L`, they are at most `K * L^p` for all `L`. -/
theorem tail_bound_of_eventually (U : (L : ℕ) → Matrix.unitaryGroup (Config L) ℂ)
    (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r) (p : ℕ)
    (he : ∀ᶠ L in atTop, ∀ (i : Fin L) (a : Fin 3) (r : ℕ),
      g r * tail (U L) i a r ≤ (L : ℝ) ^ p) :
    ∃ K : ℝ, ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
      g r * tail (U L) i a r ≤ K * (L : ℝ) ^ p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let v := fun (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ) => g r * tail (U L) i a r
  have hv : ∀ L i a r, 0 ≤ v L i a r := fun L i a r => mul_nonneg (hg r) (tail_nonneg ..)
  let S := ∑ L ∈ Finset.range N, ∑ i : Fin L, ∑ a : Fin 3, ∑ r ∈ Finset.range L, v L i a r
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun L _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun r _ => hv L i a r
  refine ⟨1 + S, ?_⟩
  intro L i a r
  change v L i a r ≤ (1 + S) * (L : ℝ) ^ p
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast i.pos
  have hpow : (1 : ℝ) ≤ (L : ℝ) ^ p := one_le_pow₀ hL
  by_cases hLN : N ≤ L
  · have h1 : v L i a r ≤ (L : ℝ) ^ p := hN L hLN i a r
    nlinarith
  · by_cases hr : L ≤ r
    · have h0 : v L i a r = 0 := by
        simp [v, tail_eq_zero _ i a hr]
      rw [h0]
      positivity
    · have h1 : v L i a r ≤ S :=
        calc
          v L i a r ≤ ∑ r ∈ Finset.range L, v L i a r :=
            Finset.single_le_sum (f := fun r => v L i a r) (fun r _ => hv L i a r)
              (Finset.mem_range.mpr (not_le.mp hr))
          _ ≤ ∑ a : Fin 3, ∑ r ∈ Finset.range L, v L i a r :=
            Finset.single_le_sum (f := fun a => ∑ r ∈ Finset.range L, v L i a r)
              (fun a _ => Finset.sum_nonneg fun r _ => hv L i a r) (Finset.mem_univ a)
          _ ≤ ∑ i : Fin L, ∑ a : Fin 3, ∑ r ∈ Finset.range L, v L i a r :=
            Finset.single_le_sum
              (f := fun i : Fin L => ∑ a : Fin 3, ∑ r ∈ Finset.range L, v L i a r)
              (fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun r _ => hv L i a r)
              (Finset.mem_univ i)
          _ ≤ S :=
            Finset.single_le_sum
              (f := fun L => ∑ i : Fin L, ∑ a : Fin 3, ∑ r ∈ Finset.range L, v L i a r)
              (fun L _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
                Finset.sum_nonneg fun r _ => hv L i a r)
              (Finset.mem_range.mpr (not_le.mp hLN))
      nlinarith

/-- Borel–Cantelli step: under a power-law tail bound for the `g`-weighted tails, almost
every sample has all its weighted tails bounded by `K * L^p`. -/
theorem ae_tail_bound {μ : Measure Ω}
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ) (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r)
    {K α : ℝ} (hα : 0 < α)
    (htail : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
      μ {ω | ∃ (a : Fin 3) (r : ℕ), M < g r * tail (U L ω) i a r}
        ≤ ENNReal.ofReal (K * M ^ (-α))) :
    ∀ᵐ ω ∂μ, ∃ K' : ℝ, ∀ (L : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
      g r * tail (U L ω) i a r ≤ K' * (L : ℝ) ^ ⌈3 / α⌉₊ := by
  have hp : 3 ≤ ⌈3 / α⌉₊ * α := (div_le_iff₀ hα).mp (Nat.le_ceil (3 / α))
  filter_upwards [ae_eventually_notMem (tsum_measure_badEvent_ne_top U g htail hp)] with ω he
  refine tail_bound_of_eventually (fun L => U L ω) g hg _ ?_
  filter_upwards [he] with L hL i a r
  by_contra hlt
  exact hL ⟨i, a, r, not_le.mp hlt⟩

/-! ### The LIOM predicates -/

/-- **Ensemble localization implies sample localization almost surely.** -/
theorem isLIOMLocalizedSample_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : (L : ℕ) → Ω → Op L} (h : IsLIOMLocalized μ H) :
    ∀ᵐ ω ∂μ, IsLIOMLocalizedSample fun L => H L ω := by
  obtain ⟨w⟩ := h
  filter_upwards [ae_all_iff.mpr w.conserved,
    ae_tail_bound w.U (fun r => Real.exp ((r : ℝ) / w.ξ)) (fun _ => (Real.exp_pos _).le)
      w.α_pos w.tail_bound] with ω hc ⟨K, hK⟩
  exact ⟨{ ξ := w.ξ, K := K, p := ⌈3 / w.α⌉₊, ξ_pos := w.ξ_pos, U := fun L => w.U L ω,
           conserved := hc, tail_bound := hK }⟩

/-- A deterministic family that is not sample localized is not LIOM localized,
whatever the probability space. -/
theorem not_localized_of_not_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : (L : ℕ) → Op L) (hs : ¬ IsLIOMLocalizedSample h) :
    ¬ IsLIOMLocalized μ (fun L (_ : Ω) => h L) := by
  intro hl
  obtain ⟨_, hω⟩ := (isLIOMLocalizedSample_ae hl).exists
  exact hs hω

end MBL

end
