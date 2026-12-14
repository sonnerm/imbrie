import imbrie.Model

/-! # The two fixed-coupling targets and their stopping-radius reduction -/

noncomputable section
open MBL MeasureTheory Matrix

namespace ImbrieModel.AJTarget

/-- One candidate frame per volume works simultaneously for every certified site and radius. -/
def DeterministicOn (E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder) (γ Kw μ : ℝ) : Prop :=
  ∀ L : ℕ, ∃ V : Disorder → unitaryGroup (Config L) ℂ,
    ∀ ω i m, ω ∈ E γ L i m →
      (Imbrie.inEigenbasis (V ω) (boxHam γ ω 0 L)).IsDiag ∧
      ∀ (a : Fin 3) (r : ℕ), m ≤ r →
        tail (V ω) i a r ≤ 2 * Kw * (2 * (m : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - m))

/-- The probabilistic input concerns the explicit bad event, independently of the frame. -/
def ProbabilityOn (E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder)
    (P : DisorderLaw) (γ ζ C₀ c₀ : ℝ) : Prop :=
  ∀ (L : ℕ) (i : Fin L) (m : ℕ),
    law P (E γ L i m)ᶜ ≤
      ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ))

private theorem tail_box_zero {L : ℕ} (U : unitaryGroup (Config L) ℂ)
    (i : Fin L) (a : Fin 3) {r : ℕ} (hr : L ≤ r) : tail U i a r = 0 := by
  have whole : ball i r = Finset.univ := by
    ext j
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := i.isLt
    have := j.isLt
    omega
  simp [tail, whole, localize_univ, opNorm]

/-- Assemble a frame and stopping radius from the two independent fixed-coupling inputs. -/
theorem fixed_reductionOn {E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder} {P : DisorderLaw} {γ ζ C₀ c₀ Kw μ : ℝ} (hKw : 1 ≤ Kw)
    (det : DeterministicOn E γ Kw μ) (prob : ProbabilityOn E P γ ζ C₀ c₀) (L : ℕ) :
    ∃ (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
      (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam γ ω 0 L)).IsDiag) ∧
      (∀ᵐ ω ∂law P, ∀ (i : Fin L) (a : Fin 3) (r : ℕ), R ω i ≤ r →
        tail (V ω) i a r ≤ 2 * Kw * (2 * (R ω i : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - R ω i))) ∧
      (∀ (i : Fin L) (m : ℕ), law P {ω | m < R ω i} ≤
        ENNReal.ofReal (C₀ * Real.exp (-c₀ * Real.log (Real.exp 1 + m) ^ ζ))) := by
  classical
  obtain ⟨U, hu⟩ := det L
  let existsGood (ω : Disorder) := ∃ i m, ω ∈ E γ L i m
  let V (ω : Disorder) : unitaryGroup (Config L) ℂ :=
    if existsGood ω then U ω else star (boxHam_isHermitian γ ω 0 L).eigenvectorUnitary
  let R (ω : Disorder) (i : Fin L) : ℕ :=
    if h : ∃ m, ω ∈ E γ L i m then min L (Nat.find h) else L
  have diag (ω : Disorder) : (Imbrie.inEigenbasis (V ω) (boxHam γ ω 0 L)).IsDiag := by
    by_cases h : existsGood ω
    · obtain ⟨i, m, hm⟩ := h
      have he : existsGood ω := ⟨i, m, hm⟩
      simpa [V, he] using (hu ω i m hm).1
    · let herm := boxHam_isHermitian γ ω 0 L
      have eq : Imbrie.inEigenbasis (star herm.eigenvectorUnitary) (boxHam γ ω 0 L) =
          diagonal (fun i => (herm.eigenvalues i : ℂ)) := by
        simpa only [Imbrie.inEigenbasis, Unitary.coe_star, star_star,
          Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc,
          RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using herm.conjStarAlgAut_star_eigenvectorUnitary
      simp only [V,ite_eq_right h]
      change (Imbrie.inEigenbasis (star herm.eigenvectorUnitary) (boxHam γ ω 0 L)).IsDiag
      rw [eq]
      exact Matrix.isDiag_diagonal _
  refine ⟨V, R, diag, Filter.Eventually.of_forall ?_, ?_⟩
  · intro ω i a r hr
    by_cases h : ∃ m, ω ∈ E γ L i m
    · have hg := Nat.find_spec h
      have he : existsGood ω := ⟨i, Nat.find h, hg⟩
      have hv : V ω = U ω := by simp [V, he]
      by_cases hl : L ≤ Nat.find h
      · have rL : L ≤ r := by simpa [R, h, min_eq_left hl] using hr
        rw [tail_box_zero _ _ _ rL]
        positivity
      · have hm : Nat.find h ≤ L := Nat.le_of_lt (Nat.lt_of_not_ge hl)
        have rfind : Nat.find h ≤ r := by simpa [R, h, min_eq_right hm] using hr
        simpa [R, h, min_eq_right hm, hv] using (hu ω i (Nat.find h) hg).2 a r rfind
    · have rL : L ≤ r := by simpa [R, h] using hr
      rw [tail_box_zero _ _ _ rL]
      positivity
  · intro i m
    apply (measure_mono ?_).trans (prob L i m)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_compl_iff]
    intro hg
    have ex : ∃ n, ω ∈ E γ L i n := ⟨m, hg⟩
    have findle := Nat.find_min' ex hg
    have : R ω i ≤ m := by
      exact (by simpa [R, ex] using (le_trans (min_le_right L (Nat.find ex)) findle))
    omega

end ImbrieModel.AJTarget
