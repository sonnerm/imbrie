import imbrie.CDTail
import imbrie.CDRadius
import imbrie.AJRate

/-! # From the operational tail to the target's probability field (paper F)

* `MachineReadout`: the one structure of remaining hypotheses: per volume `L` an event family
  under the disorder law with the product bound over disjoint boxes and single prices
  `e^{-λ a}`, `λ > 2 Ecount`, and the **radius readout** (a large radius at `i` is witnessed by
  a machine root of comparable mass near `i`).
* `probability_on_of_machine`: `AJTarget.ProbabilityOn` for `{R_i ≤ m}` with `ζ = 1/α`.
* `twoHalves_of_machine`: with the deterministic field, `AJRate.TwoHalvesOnLe`, hence
  `QAStatement P`. -/

noncomputable section
namespace ImbrieModel.CD
open Real ReserveFunction MeasureTheory

/-- The remaining hypotheses of the route through the machine, for one coupling. -/
structure MachineReadout (M : Params) (P : DisorderLaw) (R : ∀ L, Fin L → Disorder → ℕ) where
  Ev : ℕ → Key → Set Disorder
  lam : ℝ
  lam_gt : 2 * M.Ecount < lam
  indep : ∀ L (S : Finset Key), (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e')) →
    law P (⋂ e ∈ S, Ev L e) ≤ ∏ e ∈ S, law P (Ev L e)
  price : ∀ L e, law P (Ev L e) ≤ ENNReal.ofReal (exp (-lam * scale e))
  K : ℝ
  readout : ∀ L (i : Fin L) m ω, m < R L i ω →
    ∃ n : ℕ, ∃ x : ℤ, 1 ≤ n ∧ (m : ℝ) < K * n ∧
      |((x - (i.val : ℤ) : ℤ) : ℝ)| ≤ K * n ∧ ω ∈ BigEv M (Ev L) x n

/-- **The probability field of the target** from the operational tail and the readout. -/
theorem probability_on_of_machine {M : Params} (hα : alpha M.p < 1 / 2) {P : DisorderLaw}
    {R : ∀ L, Fin L → Disorder → ℕ} (H : MachineReadout M P R) (γ : ℝ) :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
      AJTarget.ProbabilityOn (fun _ L i m => {ω | R L i ω ≤ m}) P γ (alpha M.p)⁻¹ C₀ c₀ := by
  set δ := H.lam / 2 - M.Ecount
  have hδ : 0 < δ := by have := H.lam_gt; simp only [δ]; linarith
  set ζ := (alpha M.p)⁻¹
  have hα0 := alpha_pos M.hp
  have hζ : 1 < ζ := by
    simp only [ζ]; rw [lt_inv_comm₀ one_pos hα0]; linarith
  set C := 1 / (1 - exp (-δ))
  set c := δ / (M.Bc * (log (exp 1 + 1) + M.Cs) ^ ζ)
  have hq : exp (-δ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  have hC : 1 ≤ C := by
    simp only [C]
    rw [le_div_iff₀ (by linarith)]
    linarith [exp_pos (-δ)]
  have hL : 0 < log (exp 1 + 1) + M.Cs := by
    have : 0 < log (exp 1 + 1) := log_pos (by linarith [exp_pos 1])
    linarith [M.Cs_nonneg]
  have hc : 0 < c := by
    simp only [c]; exact div_pos hδ (mul_pos M.Bc_pos (rpow_pos_of_pos hL _))
  refine CD.probability_on P R (fun L x n => BigEv M (H.Ev L) x n) (K := H.K)
    (C := C * exp c) (c := c) (by positivity) hc hζ ?_ H.readout
  intro L x n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    have : log (exp 1 + ((0 : ℕ) : ℝ)) ^ ζ = 1 := by simp
    rw [this, mul_one, mul_assoc, ← exp_add]
    simp only [add_neg_cancel, exp_zero, mul_one]
    exact hC
  · have t := tail M hα (law P) (H.Ev L) H.lam_gt (H.indep L) (H.price L) x
      (R := (n : ℝ)) (by exact_mod_cast hn)
    refine t.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 1 ≤ exp c := one_le_exp hc.le
    have h2 : 0 ≤ exp (-c * log (exp 1 + n) ^ ζ) := (exp_pos _).le
    have e : -(δ / (M.Bc * (log (exp 1 + 1) + M.Cs) ^ ζ)) * log (exp 1 + n) ^ ζ =
        -c * log (exp 1 + n) ^ ζ := by simp only [c]
    rw [e]
    have hC0 : 0 ≤ C := by linarith
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 h1) h2

/-- **The route through the machine to `QAStatement`.** For a fixed family of radii `R γ`,
if for every LLA cutoff each small coupling has machine constants with `p < √2`, a
`MachineReadout` for `R γ` and the deterministic field, then `TwoHalvesOnLe` holds. -/
theorem twoHalves_of_machine {P : DisorderLaw} (R : ℝ → ∀ L, Fin L → Disorder → ℕ)
    (h : ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < |γ| → |γ| < δ →
      LLA P γ ν C → ∃ M : Params, alpha M.p < 1 / 2 ∧ Nonempty (MachineReadout M P (R γ)) ∧
        ∃ Kw μ : ℝ, 1 ≤ Kw ∧ 0 < μ ∧
          AJTarget.DeterministicOn (fun γ L i m => {ω | R γ L i ω ≤ m}) γ Kw μ) :
    AJRate.TwoHalvesOnLe (fun γ L i m => {ω | R γ L i ω ≤ m}) P := by
  intro ν C hν hC
  obtain ⟨δ, hδ, run⟩ := h ν C hν hC
  refine ⟨δ, hδ, fun γ h1 h2 hl => ?_⟩
  obtain ⟨M, hα, ⟨H⟩, Kw, μ, hKw, hμ, det⟩ := run γ h1 h2 hl
  obtain ⟨C₀, c₀, hC₀, hc₀, prob⟩ := probability_on_of_machine hα H γ
  have hα0 := alpha_pos M.hp
  have hζ : 2 ≤ (alpha M.p)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hα0]; linarith
  exact ⟨_, C₀, c₀, Kw, μ, hζ, hC₀, hc₀, hKw, hμ, det, prob⟩

/-- **Consistency of `MachineReadout`** (not the physical instance): the radius `R ≡ 0` and
empty events satisfy every field. The physical instance (events of a Hamiltonian run and its
radius readout) is not available. -/
def MachineReadout.trivial (M : Params) (P : DisorderLaw) :
    MachineReadout M P (fun _ _ _ => 0) where
  Ev := fun _ _ => ∅
  lam := 2 * M.Ecount + 1
  lam_gt := by linarith
  indep := by
    intro L S _
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have : (⋂ e ∈ S, (∅ : Set Disorder)) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨e, he, id⟩
      rw [this]; simp
  price := by intro L e; simp
  K := 1
  readout := by intro L i m ω h; exact absurd h (Nat.not_lt_zero _)

end ImbrieModel.CD
