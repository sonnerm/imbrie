import imbrie.ScaleClass

/-! # Stopping in a contracted physical scale class

The paper-sized hull budget gives a log-squared exceptional tail. For the
original PLAIOM target we state the additional stretched-exponential budget
explicitly. Both arguments use the same stopped frame.
-/

noncomputable section
open MBL MBL.Imbrie MeasureTheory Matrix BoundedMBL Filter
open BoundedMBL.Multiscale
open scoped Classical ENNReal Topology Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

theorem ContractedBound.unweighted {L : ℕ} {ι : Type} [Fintype ι]
    {B : Hulls L} {R : Interaction L ι} {μ a : ℝ} (h : ContractedBound B R μ a)
    (hm : 0 ≤ μ) : R.Bounded 0 a := by
  intro i
  refine (Finset.sum_le_sum (g := fun x =>
    if atom B i ∈ contracted B (R.region x) then
      Real.exp (μ * (contracted B (R.region x)).card) * ‖R.term x‖ else 0) ?_).trans (h i)
  intro x _
  by_cases hi : i ∈ R.region x
  · have hat : atom B i ∈ contracted B (R.region x) := Finset.mem_image_of_mem _ hi
    simp only [hi, hat, ite_true, Interaction.weight, zero_mul, Real.exp_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  · simp only [hi, ite_false]
    split <;> positivity

/-- Residual bound for the selected frame at any stopping time at which the
remaining pending interaction is diagonal. -/
theorem stopped_form {P γ t} {p : Prices t} {L k} (x : ScaleClass P γ t p 0 L k)
    (ht : 0 ≤ t) (endcores : ∀ᵐ ω ∂law P, (x.pending ω).total.IsDiag) :
    ∀ᵐ ω ∂law P, ∃ (D : Op L) (R : Interaction L x.RIndex), D.IsDiag ∧
      inEigenbasis (x.U ω) (hamiltonian γ L ω) = D+R.total ∧ R.Bounded 0 (p.strength k) := by
  filter_upwards [x.form, x.residual, endcores] with ω form rem diag
  exact ⟨_, _, (isDiag_diagonal _).add diag, form,
    rem.2.unweighted (mul_nonneg (p.floor_pos.le.trans (p.floor_le _)) ht)⟩

/-- Conditional endgame at the spatial tail supplied by (4.33). Every length
uses the same frame for the operator-norm approximation and its tails. -/
theorem stopped_log_squared {P γ t} {p : Prices t} (ht : 0 ≤ t) (stop : ℕ → ℕ)
    (x : ∀ L, ScaleClass P γ t p 0 L (stop L))
    (endcores : ∀ L, ∀ᵐ ω ∂law P, ((x L).pending ω).total.IsDiag)
    (decay : Tendsto (fun L : ℕ => (L:ℝ)*p.strength (stop L)) atTop (𝓝 0)) :
    ∃ (ε : ℕ → ℝ) (U : (L : ℕ) → ImbrieModel.Disorder → Frame L),
      Tendsto ε atTop (𝓝 0) ∧
      (∀ L, ∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
        ‖inEigenbasis (U L ω) (hamiltonian γ L ω) - D‖ ≤ ε L) ∧
      ∀ L (i : Fin L) m, law P {ω | ∃ (a : Fin 3) (r : ℕ), 4*m ≤ r ∧
        p.exteriorFactor * Real.exp (-p.exteriorRate*t*r) < tail (U L ω) i a r} ≤
        hullPrice p (m+1) := by
  refine ⟨_, fun L => (x L).U, decay, ?_, fun L => tail_above_radius (x L)⟩
  intro L
  filter_upwards [stopped_form (x L) ht (endcores L)] with ω h
  obtain ⟨D,R,diag,form,bound⟩ := h
  rw [form]
  exact diagonal_error_of_local_strength D diag R (le_refl 0) bound

/-- The stronger physical hull law needed to close the original working
target. This is an additional probability input, not a consequence of (4.33). -/
theorem stopped_plaiom_of_hull_budget {P γ t} {p : Prices t} (ht : 0 ≤ t)
    (stop : ℕ → ℕ) (x : ∀ L, ScaleClass P γ t p 0 L (stop L))
    (endcores : ∀ L, ∀ᵐ ω ∂law P, ((x L).pending ω).total.IsDiag)
    (decay : Tendsto (fun L : ℕ => (L:ℝ)*p.strength (stop L)) atTop (𝓝 0))
    {ξ K α β : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (weight : ∀ r : ℕ, ((r:ℝ)/ξ)^β ≤ p.exteriorRate*t*r)
    (budget : ∀ L (i : Fin L) M, 0 < M →
      law P {ω | M < p.exteriorFactor ∨ ∃ I ∈ (x L).paid ω, NearHull i I ∧
        M < 2*Real.exp (((4*(I.card:ℝ))/ξ)^β)} ≤ ENNReal.ofReal (K*M^(-α))) :
    IsPLAIOMLocalized (law P) (hamiltonian γ) β := by
  apply plaiom_of_local_strength (ι := fun L => (x L).RIndex) (fun L => (x L).U)
    (fun L => p.strength (stop L)) (le_refl 0) hξ hα hβ hβ₁ decay
    (fun L => stopped_form (x L) ht (endcores L))
  intro L i M pos
  apply (measure_mono_ae _).trans (budget L i M pos)
  filter_upwards [(x L).exterior] with ω ext
  rintro ⟨a,r,hit⟩
  by_cases cl : ClearAt ((x L).paid ω) i r
  · left
    refine hit.trans_le ?_
    calc
      _ ≤ Real.exp (p.exteriorRate*t*r) * tail ((x L).U ω) i a r :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (weight r)) (norm_nonneg _)
      _ ≤ Real.exp (p.exteriorRate*t*r) *
          (p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :=
        mul_le_mul_of_nonneg_left (ext i a r cl) (Real.exp_pos _).le
      _ = _ := by rw [← mul_left_comm, ← Real.exp_add]; ring_nf; simp
  · unfold ClearAt at cl
    push Not at cl
    obtain ⟨I,hi,near,lt⟩ := cl
    right
    refine ⟨I,hi,near,hit.trans_le ?_⟩
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul _ (WeakLink.tail_le_two ..) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg r) hξ.le) _ hβ.le
    apply div_le_div_of_nonneg_right _ hξ.le
    exact_mod_cast lt.le

end ImbrieModel.Multiscale
