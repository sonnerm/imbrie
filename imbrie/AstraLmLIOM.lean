import imbrie.AstraRadius
import imbrie.AstraMoments

/-! # Log-moment LIOM for the exact Imbrie frame

The RG radius has outer probability estimates. Replacing each strict upper
level set by a measurable hull gives a measurable majorant of the radius
with the same estimates. This suffices for ordinary integrals of log caps.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL MeasureTheory Real ImbrieModel ImbrieModel.PKOutputs AstraRadius AstraMoments

namespace AstraLmLIOM

/-- Stop at the first missed measurable hull, or at the deterministic bound.
The hulls need not be nested. -/
theorem measurable_radius {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → ℕ) (L : ℕ) (hL : ∀ ω, R ω ≤ L) :
    ∃ S : Ω → ℕ, Measurable S ∧ (∀ ω, R ω ≤ S ω) ∧
      ∀ m, μ {ω | m < S ω} ≤ μ {ω | m < R ω} := by
  let E := fun m : ℕ => toMeasurable μ {ω | m < R ω}
  have hit : ∀ ω, ∃ m, ω ∉ E m ∨ L ≤ m := fun ω => ⟨L, Or.inr le_rfl⟩
  refine ⟨fun ω => Nat.find (hit ω), measurable_find hit ?_, ?_, ?_⟩
  · intro m
    by_cases h : L ≤ m
    · simp [h]
    · simp only [h, or_false]
      exact (measurableSet_toMeasurable μ _).compl
  · intro ω
    rcases Nat.find_spec (hit ω) with miss | stop
    · exact le_of_not_gt fun h => miss (subset_toMeasurable μ _ h)
    · exact (hL ω).trans stop
  · intro m
    refine (measure_mono (t := E m) ?_).trans_eq (measure_toMeasurable {ω | m < R ω})
    intro ω h
    by_contra miss
    exact (Nat.find_min (hit ω) h) (Or.inl miss)

variable {P : DisorderLaw} {γ A b : ℝ}

/-- The radius majorant can be used in the prefactor without weakening the rate. -/
private theorem spatial (w : Witness P γ A b) (L : ℕ) (i : Fin L) (ω : Disorder)
    (a : Fin 3) (r s : ℕ) (hs : w.R L i ω ≤ s) :
    exp ((r : ℝ) / 2) * tail (w.U L ω) i a r ≤ Outputs.capOf Kw (1/2) s := by
  have hk := zero_lt_one.trans_le one_le_Kw
  unfold Outputs.capOf
  by_cases hr : w.R L i ω ≤ r
  · refine (mul_le_mul_of_nonneg_left (w.decay L i ω a r hr) (exp_pos _).le).trans ?_
    rw [mul_left_comm, ← exp_add,
      show (r : ℝ) / 2 + -(1 / 2 : ℝ) * ((r : ℝ) - w.R L i ω) =
        1 / 2 * (w.R L i ω : ℝ) by ring]
    gcongr
  · have h1 : (2 : ℝ) ≤ 2 * Kw * (2 * (s : ℝ) + 1) := by
      nlinarith [one_le_Kw, mul_nonneg hk.le (Nat.cast_nonneg (α := ℝ) s)]
    rw [mul_comm, div_eq_inv_mul, ← one_div]
    exact mul_le_mul ((WeakLink.tail_le_two ..).trans h1)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (show r ≤ s by omega))
        (by norm_num))) (exp_pos _).le (by positivity)

/-- One measurable cap per site controls all distances and axes. -/
theorem same_frame (w : Witness P γ A b) (hA : 0 < A) (hb : 0 < b) :
    ∃ v : LmLIOMWitness (law P) (hamiltonian γ),
      v.U = w.U ∧ v.ξ = 2 ∧ v.momentBound = momentConst Kw (1/2) A b ζ := by
  choose S meas dom rare using fun L i =>
    measurable_radius (law P) (w.R L i) L (w.cap L i)
  have hk := zero_lt_one.trans_le one_le_Kw
  have hm : ∀ L i (p : ℝ), 0 < p →
      Integrable (fun ω => logCap (Outputs.capOf Kw (1/2) (S L i ω)) ^ p) (law P) ∧
      (∫ ω, logCap (Outputs.capOf Kw (1/2) (S L i ω)) ^ p ∂law P) ≤
        momentConst Kw (1/2) A b ζ p := by
    intro L i p hp
    refine nat_moment (law P) (S L i) (meas L i)
      (fun m => logCap (Outputs.capOf Kw (1/2) m) ^ p) ?_
      (logCap_capOf_mono hk.le (by norm_num) hp) (tailFn A b ζ)
      (fun _ => mul_nonneg hA.le (exp_pos _).le)
      (fun m => (rare L i m).trans (w.rare L i m))
      (summable_moment hk.le (by norm_num) hb (by linarith [two_lt]) hp)
    intro m
    apply rpow_nonneg
    unfold logCap
    exact log_nonneg ((one_le_exp zero_le_one).trans (le_add_of_nonneg_right (le_max_left _ _)))
  refine ⟨{
    ξ := 2
    ξ_pos := by norm_num
    U := w.U
    cap := fun L i ω => Outputs.capOf Kw (1/2) (S L i ω)
    cap_nonneg := by intros; unfold Outputs.capOf; positivity
    cap_measurable := fun L i => (measurable_from_nat (f := Outputs.capOf Kw (1/2))).comp (meas L i)
    conserved := fun L => Filter.Eventually.of_forall (w.conserved L)
    spatial := fun L => Filter.Eventually.of_forall fun ω i a r =>
      spatial w L i ω a r _ (dom L i ω)
    momentBound := momentConst Kw (1/2) A b ζ
    momentBound_nonneg := fun _ _ => momentConst_nonneg hA.le
    log_integrable := fun L i p hp => (hm L i p hp).1
    log_moment := fun L i p hp => (hm L i p hp).2
  }, rfl, rfl, rfl⟩

/-- One length and one moment function for all laws and eligible couplings. -/
theorem uniform :
    ∃ K : ℝ → ℝ, ∀ (P : DisorderLaw) (ν C : ℝ), 0 < ν →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ → LLA P γ ν C →
    ∃ v : LmLIOMWitness (law P) (hamiltonian γ), v.ξ = 2 ∧ v.momentBound = K := by
  obtain ⟨A, b, hA, hb, run⟩ := AstraRadius.imbrie
  refine ⟨momentConst Kw (1/2) A b ζ, ?_⟩
  intro P ν C hν
  obtain ⟨γ₀, hγ₀, h⟩ := run P ν C hν
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hl
  obtain ⟨w⟩ := h γ hγ hl
  obtain ⟨v, _, hv⟩ := same_frame w hA hb
  exact ⟨v, hv⟩

theorem imbrie (P : DisorderLaw) (ν C : ℝ) (hν : 0 < ν) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ → LLA P γ ν C →
      lmLIOM (law P) (hamiltonian γ) := by
  obtain ⟨_, run⟩ := uniform
  obtain ⟨γ₀, hγ₀, h⟩ := run P ν C hν
  exact ⟨γ₀, hγ₀, fun γ hγ hl => ⟨(h γ hγ hl).choose⟩⟩

end AstraLmLIOM
