import imbrie.ext.properties.Imbrie
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Approximate integrals of motion with quasi-polynomial tail weight

`MBL.QLAIOMWitness` has the same shape as the approximate stretched-exponential
witness (`MBL.PLAIOMWitness` in `bounded_mbl/Approximate.lean`): one spin frame
per length, a deterministic operator-norm error tending to zero, and a
polynomial law for the random prefactor of the spatial tail. The spatial weight
is `exp(κ log²(1+r))` in place of `exp((r/ξ)^β)`.

This is the weight matched to exceptional probabilities of the form
`exp(-c log² r)`, as in (1.5) of Imbrie, arXiv:1403.7837: if the dressed spin
has a small tail at distance `r` outside an event of that probability, the
prefactor `sup_r exp(κ log²(1+r)) * tail r` has a polynomial law for `κ`
proportional to `c`.

`quasiWeight_le_stretched` compares the two weights. The implication from the
stretched-exponential witness is in `bounded_mbl/Quasi.lean`.
-/

open MeasureTheory Matrix Filter
open scoped Topology ENNReal

noncomputable section
namespace MBL

/-- The quasi-polynomial spatial weight `exp(κ log²(1+r))`. -/
def quasiWeight (κ : ℝ) (r : ℕ) : ℝ := Real.exp (κ * Real.log (1 + (r : ℝ)) ^ 2)

theorem quasiWeight_pos (κ : ℝ) (r : ℕ) : 0 < quasiWeight κ r := Real.exp_pos _

@[simp] theorem quasiWeight_zero (κ : ℝ) : quasiWeight κ 0 = 1 := by simp [quasiWeight]

/-- The rate at which a stretched-exponential weight dominates a quasi-polynomial one. -/
def quasiRate (ξ β : ℝ) : ℝ := β ^ 2 / (4 * max 1 (ξ ^ β))

theorem quasiRate_pos {ξ β : ℝ} (hβ : 0 < β) : 0 < quasiRate ξ β := by
  unfold quasiRate
  have : (0 : ℝ) < max 1 (ξ ^ β) := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

/-- A stretched-exponential weight dominates the quasi-polynomial weight at rate
`quasiRate ξ β`, up to the factor `e`. -/
theorem quasiWeight_le_stretched {ξ β : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hβ1 : β ≤ 1) (r : ℕ) :
    quasiWeight (quasiRate ξ β) r ≤ Real.exp 1 * Real.exp (((r : ℝ) / ξ) ^ β) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set x : ℝ := 1 + (r : ℝ) with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : 1 ≤ x := by linarith
  set y : ℝ := ((r : ℝ) / ξ) ^ β with hy
  have y0 : 0 ≤ y := by positivity
  set m : ℝ := max 1 (ξ ^ β) with hm
  have m1 : 1 ≤ m := le_max_left _ _
  have mξ : ξ ^ β ≤ m := le_max_right _ _
  have mpos : 0 < m := lt_of_lt_of_le one_pos m1
  have half : (0 : ℝ) < β / 2 := by positivity
  have log0 : 0 ≤ Real.log x := Real.log_nonneg x1
  have logle : Real.log x ≤ x ^ (β / 2) / (β / 2) := Real.log_le_rpow_div x0 half
  have sq : Real.log x ^ 2 ≤ (x ^ (β / 2) / (β / 2)) ^ 2 := pow_le_pow_left₀ log0 logle 2
  have root : (x ^ (β / 2)) ^ 2 = x ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0]
    congr 1
    push_cast
    ring
  have sq' : Real.log x ^ 2 ≤ 4 * x ^ β / β ^ 2 := by
    refine sq.trans_eq ?_
    rw [div_pow, root]
    field_simp
    ring
  have sub : x ^ β ≤ 1 + (r : ℝ) ^ β := by
    have := Real.rpow_add_le_add_rpow (zero_le_one' ℝ) hr hβ.le hβ1
    simpa [hx] using this
  have split : (r : ℝ) ^ β = ξ ^ β * y := by
    rw [hy, ← Real.mul_rpow hξ.le (by positivity)]
    congr 1
    field_simp
  have xb : x ^ β ≤ m * (1 + y) := by
    have : ξ ^ β * y ≤ m * y := mul_le_mul_of_nonneg_right mξ y0
    nlinarith
  have key : quasiRate ξ β * Real.log x ^ 2 ≤ 1 + y := by
    have rate0 : 0 ≤ quasiRate ξ β := (quasiRate_pos hβ).le
    calc quasiRate ξ β * Real.log x ^ 2
        ≤ quasiRate ξ β * (4 * x ^ β / β ^ 2) := mul_le_mul_of_nonneg_left sq' rate0
      _ = x ^ β / m := by
          unfold quasiRate
          rw [← hm]
          field_simp
      _ ≤ 1 + y := by
          rw [div_le_iff₀ mpos]
          linarith
  unfold quasiWeight
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr key

/-- A single spin frame for all sites of a box, with a deterministic
operator-norm error tending to zero in the length and a polynomial law for the
prefactor of a quasi-polynomially weighted spatial tail. -/
structure QLAIOMWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : (L : ℕ) → Ω → Op L) where
  κ : ℝ
  K : ℝ
  α : ℝ
  κ_pos : 0 < κ
  α_pos : 0 < α
  U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ
  D : (L : ℕ) → Ω → Op L
  diagonal : ∀ L ω, (D L ω).IsDiag
  ε : ℕ → ℝ
  ε_tendsto : Tendsto ε atTop (𝓝 0)
  approx : ∀ L, ∀ᵐ ω ∂μ, opNorm (Imbrie.inEigenbasis (U L ω) (H L ω) - D L ω) ≤ ε L
  tail_bound : ∀ (L : ℕ) (i : Fin L) (M : ℝ), 0 < M →
    μ {ω | ∃ (a : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (U L ω) i a r}
      ≤ ENNReal.ofReal (K * M ^ (-α))

/-- Approximate localization with quasi-polynomial tail weight. -/
def IsQLAIOMLocalized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : (L : ℕ) → Ω → Op L) : Prop :=
  Nonempty (QLAIOMWitness μ H)

end MBL
