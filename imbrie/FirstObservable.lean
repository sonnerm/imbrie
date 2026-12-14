import imbrie.PhysicalStep
import imbrie.ext.bounded_mbl.FrameResampling
import imbrie.ext.bounded_mbl.WeightedSpins

/-! # Pauli observables in the first perturbative frame -/

open MBL Matrix NormedSpace MeasureTheory MBL.Imbrie BoundedMBL
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel

variable {L : ℕ}

private theorem first_frame_skew (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (good : Finset (Fin L)) (A : Interaction L (Fin L))
    (terms : ∀ i, A.term i =
      if i ∈ good then swGenerator (bareEnergy ω o) (flipTerm γ ω o i) else 0) :
    star A.total = -A.total := by
  simp only [Interaction.total, star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases on : j ∈ good
  · rw [terms j, ite_eq_left on]
    exact swGenerator_skew _ (flipTerm_isHermitian γ ω o j)
  · simp [terms j, on]

/-- Dressing the Z spin in the first perturbative frame has a norm cost
only from the generator centered at that spin. -/
theorem first_frame_spin_change (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (good : Finset (Fin L)) (A : Interaction L (Fin L)) (W : unitaryGroup (Config L) ℂ)
    {ρ : ℝ} (hr : 0 ≤ ρ)
    (pass : ∀ i ∈ good, FirstRotation.Pass (bareEnergy ω o)
      (γ * transverse ω (o + (i.val : ℤ))) i ρ)
    (terms : ∀ i, A.term i =
      if i ∈ good then swGenerator (bareEnergy ω o) (flipTerm γ ω o i) else 0)
    (frame : W.val = exp A.total) (i : Fin L) :
    ‖inEigenbasis W (siteOp i (pauli 2)) - siteOp i (pauli 2)‖ ≤ 2 * ρ := by
  let Z := siteOp i (pauli 2)
  have cert (j : Fin L) (hj : j ∈ good) :=
    FirstRotation.spin_generator (bareEnergy ω o) _ j hr (pass j hj)
  have norms (j : Fin L) : ‖A.term j‖ ≤ ρ := by
    by_cases on : j ∈ good
    · rw [terms j, ite_eq_left on]
      exact (cert j on).2.1
    · simpa [terms j, on] using hr
  have skew := first_frame_skew γ ω o good A terms
  have far (j : Fin L) (ne : i ≠ j) (s t : Config L) (diff : s i ≠ t i) :
      A.term j s t = 0 := by
    by_cases on : j ∈ good
    · rw [terms j, ite_eq_left on]
      have dst : t ≠ flip s j := by
        rintro rfl
        exact diff ((flip_other s ne).symm)
      have off : flipTerm γ ω o j s t = 0 :=
        (FirstRotation.transverse_entry _ j s t).trans (ite_eq_right dst)
      simp [swGenerator, off]
    · simp [terms j, on]
  have fixed (j : Fin L) (ne : i ≠ j) : A.term j * Z - Z * A.term j = 0 := by
    apply sub_eq_zero.mpr
    change A.term j * siteOp i (pauli 2) = siteOp i (pauli 2) * A.term j
    rw [Anderson.siteOp_pauli_two]
    ext s t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases same : s i = t i
    · rw [same, mul_comm]
    · rw [far j ne s t same, zero_mul, mul_zero]
  have comm : A.total * Z - Z * A.total = A.term i * Z - Z * A.term i := by
    rw [Interaction.total, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single i
    · intro j _ hj
      exact fixed j hj.symm
    · simp
  have bound : ‖A.total * Z - Z * A.total‖ ≤ 2 * ρ := by
    rw [comm]
    have nz : ‖Z‖ ≤ 1 := Anderson.norm_siteOp_pauli_le i 2
    calc
      _ ≤ ‖A.term i‖ * ‖Z‖ + ‖Z‖ * ‖A.term i‖ :=
        (norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
      _ ≤ ρ * 1 + 1 * ρ := by gcongr <;> exact norms i
      _ = _ := by ring
  have expComm := (exp_intertwining_le A.total A.total Z skew skew).trans bound
  rw [← frame] at expComm
  have eq : (inEigenbasis W Z - Z) * W.val = W.val * Z - Z * W.val := by
    rw [inEigenbasis, sub_mul, Matrix.mul_assoc (W.val * Z), show star W.val * W.val = 1 from
      Unitary.coe_star_mul_self W, Matrix.mul_one]
  rw [← eq, CStarRing.norm_mul_coe_unitary] at expComm
  exact expComm

/-- The diagonal Z expectations in the perturbative frame remain aligned
with the bare product basis up to the first ratio threshold. -/
theorem first_frame_diagonal_z {W : unitaryGroup (Config L) ℂ} {i : Fin L} {ρ : ℝ}
    (change_norm : ‖inEigenbasis W (siteOp i (pauli 2)) - siteOp i (pauli 2)‖ ≤ 2 * ρ)
    (s : Config L) : 1 - 2 * ρ ≤ ‖inEigenbasis W (siteOp i (pauli 2)) s s‖ := by
  have entry := (entry_le_norm _ s s).trans change_norm
  rw [Matrix.sub_apply] at entry
  have zentry : siteOp i (pauli 2) s s = Anderson.zsign (s i) := by
    rw [Anderson.siteOp_pauli_two, Matrix.diagonal_apply_eq]
  rw [zentry] at entry
  have z : ‖Anderson.zsign (s i)‖ = 1 := by
    unfold Anderson.zsign
    split <;> simp
  have h := norm_le_norm_sub_add (Anderson.zsign (s i)) (inEigenbasis W (siteOp i (pauli 2)) s s)
  rw [z, norm_sub_rev] at h
  linarith

/-- Both directions of the first rotation admit exponential Pauli tails.
The bound uses the scale weight loss of the same generator as the Hamiltonian. -/
theorem first_frame_pauli_tails (A : Interaction L (Fin L))
    (W : unitaryGroup (Config L) ℂ) (frame : W.val = exp A.total)
    (skew : star A.total = -A.total) (regions : ∀ i, A.region i = ball i 1)
    {μ ν a : ℝ} (hν : 0 < ν) (loss : ν < μ) (ha : 0 ≤ a) (hA : A.Bounded μ a)
    (small : 4 * Real.exp 1 * a / (μ - ν) < 1) (i : Fin L) (p : Fin 3) (r : ℕ) :
    let b := (2 * Real.exp μ / (1 - 4 * Real.exp 1 * a / (μ - ν))) * Real.exp (-ν * r)
    tail W i p r ≤ b ∧ observableTail W i (siteOp i (pauli p)) r ≤ b := by
  dsimp only
  have ints := Interaction.intervals_of_balls id (fun _ => 1) regions
  refine ⟨lbit_tail_of_generator A ints W frame skew hν loss ha hA small i p r, ?_⟩
  let G := Interaction.scaled (-1) A
  have total : G.total = -A.total := by simp [G, Interaction.scaled_total]
  have fr : (star W : unitaryGroup (Config L) ℂ).val = exp G.total := by
    change star W.val = _
    rw [frame, star_exp, skew, total]
  have sk : star G.total = -G.total := by rw [total, star_neg, skew]
  have bound : G.Bounded μ a := by
    intro j
    simpa [G, Interaction.scaled, Interaction.weight] using hA j
  rw [observableTail_siteOp]
  exact lbit_tail_of_generator G (Interaction.intervals_scaled ints _) (star W) fr sk
    hν loss ha bound small i p r

/-- The same first-step unitary gives the physical Hamiltonian decomposition
and the Pauli estimates. The diagonal entries refer to its product-basis
labels, while later rotations are still required to obtain exact eigenstates. -/
theorem first_step_observables_with_frame_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let ε := Real.exp (-t/20)
      let ρ := Real.exp (-t)/ε
      let μ := t/20
      let ν := t/40
      let a := 3 * Real.exp (3*μ) * ρ
      let q := 4 * Real.exp 1 * a / (μ - ν)
      let good := regularSites L o ε ω
      ∃ (W : unitaryGroup (Config L) ℂ)
          (F : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        inEigenbasis W (boxHam γ ω o L) =
          bareDiagonal ω o L + (∑ i ∈ goodᶜ, flipTerm γ ω o i) + F.total ∧
        F.Intervals ∧ F.Bounded ν (Real.exp (-(3*t/2))) ∧
        (∀ i p r, tail W i p r ≤ (2 * Real.exp μ / (1-q)) * Real.exp (-ν*r) ∧
          observableTail W i (siteOp i (pauli p)) r ≤
            (2 * Real.exp μ / (1-q)) * Real.exp (-ν*r)) ∧
        (∀ i s, 1 - 2*ρ ≤ ‖inEigenbasis W (siteOp i (pauli 2)) s s‖) ∧
        W.val = exp (∑ i ∈ good, swGenerator (bareEnergy ω o) (flipTerm γ ω o i)) := by
  classical
  filter_upwards [ae_transverse_bound P] with ω hω
  intro o L
  let ε := Real.exp (-t/20)
  let good := regularSites L o ε ω
  let ρ := Real.exp (-t)/ε
  have hr : 0 ≤ ρ := by dsimp [ρ, ε]; positivity
  have amp (i : Fin L) : |γ * transverse ω (o + (i.val : ℤ))| ≤ Real.exp (-t) := by
    rw [abs_mul, ← size]
    exact mul_le_of_le_one_right (abs_nonneg γ) (hω _)
  have pass (i : Fin L) (hi : i ∈ good) :
      FirstRotation.Pass (bareEnergy ω o) (γ * transverse ω (o + (i.val : ℤ))) i ρ := by
    change FirstRotation.Pass _ _ _ (Real.exp (-t)/ε)
    rw [← size]
    exact pass_of_not_siteResonant γ (Real.exp_pos _) (Finset.mem_filter.mp hi).2 (hω _)
  have prices := first_scale_prices t ht
  have hν : 0 < t/40 := by linarith
  have loss : t/40 < t/20 := by linarith
  obtain ⟨A, W, F, regions, terms, frame, bound, form, ints, remainder⟩ :=
    FirstRotation.weighted_first_rotation γ ω o good (Real.exp_pos _).le hr
      hν.le loss amp pass prices.1
  refine ⟨W, F, form, ints, (fun i => (remainder i).trans prices.2), ?_, ?_, ?_⟩
  · intro i p r
    exact first_frame_pauli_tails A W frame (first_frame_skew γ ω o good A terms) regions
      hν loss (by positivity) bound prices.1 i p r
  · intro i s
    exact first_frame_diagonal_z (first_frame_spin_change γ ω o good A W hr pass terms frame i) s

  · rw [frame]
    congr 1
    simp only [Interaction.total, terms, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, good, ε]

theorem first_step_observables_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let ε := Real.exp (-t/20)
      let ρ := Real.exp (-t)/ε
      let μ := t/20
      let ν := t/40
      let a := 3 * Real.exp (3*μ) * ρ
      let q := 4 * Real.exp 1 * a / (μ - ν)
      let good := regularSites L o ε ω
      ∃ (W : unitaryGroup (Config L) ℂ)
          (F : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        inEigenbasis W (boxHam γ ω o L) =
          bareDiagonal ω o L + (∑ i ∈ goodᶜ, flipTerm γ ω o i) + F.total ∧
        F.Intervals ∧ F.Bounded ν (Real.exp (-(3*t/2))) ∧
        (∀ i p r, tail W i p r ≤ (2 * Real.exp μ / (1-q)) * Real.exp (-ν*r) ∧
          observableTail W i (siteOp i (pauli p)) r ≤
            (2 * Real.exp μ / (1-q)) * Real.exp (-ν*r)) ∧
        (∀ i s, 1 - 2*ρ ≤ ‖inEigenbasis W (siteOp i (pauli 2)) s s‖) := by
  filter_upwards [first_step_observables_with_frame_ae P γ t ht size] with ω h o L
  obtain ⟨W,F,form,fi,fb,tail,spin,_⟩ := h o L
  exact ⟨W,F,form,fi,fb,tail,spin⟩

end ImbrieModel
