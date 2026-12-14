import imbrie.Quasi
import imbrie.Prices
import imbrie.QuasiHull
import imbrie.Stopping
import imbrie.StoppingOrder
import imbrie.ext.bounded_mbl.ApproximateStopping

/-! # From physical stopped scales to Imbrie's QLAIOM target -/

noncomputable section
open MBL MeasureTheory Matrix BoundedMBL Filter
open scoped Topology ENNReal
namespace ImbrieModel

theorem isQLAIOMLocalized_zero (P : DisorderLaw) :
    IsQLAIOMLocalized (law P) (hamiltonian 0) :=
  (isPLAIOMLocalized_zero P).isQLAIOMLocalized

namespace Multiscale

/-- The hull and exterior estimates of the class pay the entire prefactor
law. Uniform contraction pays the extensive error at any sufficiently late
index. The remaining core interaction may already have been diagonalized. -/
theorem stopped_qlaiom {P γ t} {p : Prices t} (ht : 0 < t) (stop : ℕ → ℕ)
    (x : ∀ L, ScaleClass P γ t p 0 L (stop L))
    (late : ∀ L, stoppingOrder p L ≤ stop L)
    (core : ∀ L, ∀ᵐ ω ∂law P, ((x L).pending ω).total.IsDiag) :
    IsQLAIOMLocalized (law P) (hamiltonian γ) := by
  obtain ⟨κ,K,hκ,_,tails⟩ := quasi_frame_law p ht
  let c := max 0 (p.strength 0)
  apply qlaiom_of_local_strength (ι := fun L => (x L).RIndex) (fun L => (x L).U)
    (fun L => c / (1+(L:ℝ))^2) (κ := κ) (K := K) (α := 1) (le_refl 0)
    hκ one_pos (extensive_stop_decay c (le_max_left _ _))
  · intro L
    filter_upwards [stopped_form (x L) ht.le (core L)] with ω h
    obtain ⟨D,R,diag,form,bound⟩ := h
    exact ⟨D,R,diag,form,fun i => (bound i).trans (strength_at_stop p ht (late L))⟩
  · exact fun L i M hM => tails (x L) i M hM

/-- The continuation may depend on the entire history. It starts at the
attained physical scale one. The terminal predicate is only required along
admissible histories and the terminal index can depend on the volume. -/
theorem qlaiom_of_continuation {P γ t} {p : Prices t} (ht : 0 < t)
    (adm : ∀ {o L k}, ScaleClass P γ t p o L k → Prop)
    (initial : ∀ L, ∃ x : ScaleClass P γ t p 0 L 1, adm x)
    (step : ∀ L k (x : ScaleClass P γ t p 0 L (k+1)), adm x →
      ∃ y : ScaleClass P γ t p 0 L (k+2), adm y ∧ Nonempty (ScaleStep x y))
    (n : ℕ → ℕ) (late : ∀ L, stoppingOrder p L ≤ n L+1)
    (settle : ∀ L (x : ScaleClass P γ t p 0 L (n L+1)), adm x →
      ∀ᵐ ω ∂law P, (x.pending ω).total.IsDiag) :
    IsQLAIOMLocalized (law P) (hamiltonian γ) := by
  have reach (L k : ℕ) : ∃ x : ScaleClass P γ t p 0 L (k+1), adm x := by
    induction k with
    | zero => exact initial L
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy,_⟩ := step L k x hx
      exact ⟨y,hy⟩
  choose x hx using fun L => reach L (n L)
  exact stopped_qlaiom ht (fun L => n L + 1) x late (fun L => settle L _ (hx L))

/-- A sufficient physical induction for the quantified QAStatement.
The small-coupling threshold can depend on the LLA constants. -/
theorem qaStatement_of_price_schedules (P : DisorderLaw)
    (runs : ∀ ν C : ℝ, 0 < ν → ∃ T > (0:ℝ), ∀ γ t : ℝ,
      T ≤ t → |γ| = Real.exp (-t) → LLA P γ ν C →
      ∃ (p : Prices t) (adm : ∀ {o L k}, ScaleClass P γ t p o L k → Prop) (n : ℕ → ℕ),
        (∀ L, ∃ x : ScaleClass P γ t p 0 L 1, adm x) ∧
        (∀ L k (x : ScaleClass P γ t p 0 L (k+1)), adm x →
          ∃ y : ScaleClass P γ t p 0 L (k+2), adm y ∧ Nonempty (ScaleStep x y)) ∧
        (∀ L, stoppingOrder p L ≤ n L+1) ∧
        (∀ L (x : ScaleClass P γ t p 0 L (n L+1)), adm x →
          ∀ᵐ ω ∂law P, (x.pending ω).total.IsDiag)) : QAStatement P := by
  intro ν C hν
  obtain ⟨T,hT,run⟩ := runs ν C hν
  refine ⟨Real.exp (-T),Real.exp_pos _,?_⟩
  intro γ small lla
  by_cases z : γ=0
  · subst γ; exact isQLAIOMLocalized_zero P
  have pos := abs_pos.mpr z
  let t := -Real.log |γ|
  have logBound := Real.log_le_log pos small
  rw [Real.log_exp] at logBound
  have ht : T ≤ t := by dsimp [t]; linarith
  have size : |γ| = Real.exp (-t) := by simp only [t,neg_neg,Real.exp_log pos]
  obtain ⟨p,adm,n,seed,step,late,settle⟩ := run γ t ht size lla
  exact qlaiom_of_continuation (hT.trans_le ht) adm seed step n late settle

/-- The uniform startup schedule gives the same implication with an
extra coupling cutoff that may depend on the LLA constants. -/
theorem qaStatement_of_continuation (P : DisorderLaw)
    (runs : ∀ ν C : ℝ, 0 < ν → ∃ δ > (0:ℝ), ∀ γ t : ℝ,
      max 1000 (960*(P.densityBound:ℝ)) ≤ t → |γ| = Real.exp (-t) → |γ| ≤ δ →
      LLA P γ ν C →
      let p := firstPrices t (firstFrameFactor t)
      ∃ (adm : ∀ {o L k}, ScaleClass P γ t p o L k → Prop) (n : ℕ → ℕ),
        (∀ L, ∃ x : ScaleClass P γ t p 0 L 1, adm x) ∧
        (∀ L k (x : ScaleClass P γ t p 0 L (k+1)), adm x →
          ∃ y : ScaleClass P γ t p 0 L (k+2), adm y ∧ Nonempty (ScaleStep x y)) ∧
        (∀ L, stoppingOrder p L ≤ n L+1) ∧
        (∀ L (x : ScaleClass P γ t p 0 L (n L+1)), adm x →
          ∀ᵐ ω ∂law P, (x.pending ω).total.IsDiag)) : QAStatement P := by
  apply qaStatement_of_price_schedules
  intro ν C hν
  obtain ⟨δ,hδ,run⟩ := runs ν C hν
  let start := max 1000 (960*(P.densityBound:ℝ))
  refine ⟨max start (-Real.log δ), lt_of_lt_of_le (by dsimp [start]; positivity)
    (le_max_left ..), ?_⟩
  intro γ t ht size lla
  have small : |γ| ≤ δ := by
    rw [size,← Real.exp_log hδ]
    exact Real.exp_le_exp.mpr (by linarith [(le_max_right ..).trans ht])
  exact ⟨_,run γ t ((le_max_left ..).trans ht) size small lla⟩

end Multiscale
end ImbrieModel
