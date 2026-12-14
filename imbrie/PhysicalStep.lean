import imbrie.FirstResonance
import imbrie.FirstRotation
import imbrie.FirstScaleWeights

/-! # Passing the first ratio test on the physical ensemble -/

noncomputable section
open MBL MeasureTheory
namespace ImbrieModel

theorem ae_transverse_bound (P : DisorderLaw) :
    ∀ᵐ ω ∂law P, ∀ x, |transverse ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => transverse ω x) (law P) (P.marginal (x, 1)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 1)) x).comp
      ((measurePreserving_fst (μ := streamLaw P 1) (ν := streamLaw P 2)).comp
      (measurePreserving_snd (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2))))
  exact h.quasiMeasurePreserving.ae (P.supported (x,1))

theorem pass_of_not_siteResonant {L : ℕ} (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {ω : Disorder} {o : ℤ} {i : Fin L} (h : ¬SiteResonant ε ω (o + (i.val : ℤ)))
    (amplitude : |transverse ω (o + (i.val : ℤ))| ≤ 1) :
    FirstRotation.Pass (bareEnergy ω o) (γ * transverse ω (o + (i.val : ℤ))) i (|γ|/ε) := by
  intro s
  calc
    _ ≤ |γ| * 1 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left amplitude (abs_nonneg γ)
    _ = (|γ| / ε) * ε := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (gap_le_of_not_siteResonant h s) (by positivity)

/-- Sites at which every one of the four bare denominators passes the cutoff. -/
def regularSites (L : ℕ) (o : ℤ) (ε : ℝ) (ω : Disorder) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i => ¬ SiteResonant ε ω (o + (i.val : ℤ)))

/-- Almost surely, in every box, the first rotation leaves the linear resonant
flips plus an interval interaction of strength at most |γ|^(3/2) at spatial
weight log(1/|γ|)/40. The constant 1000 is a sufficient smallness threshold. -/
theorem first_step_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let good := regularSites L o (Real.exp (-t/20)) ω
      ∃ (W : Matrix.unitaryGroup (Config L) ℂ)
          (F : BoundedMBL.Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        MBL.Imbrie.inEigenbasis W (boxHam γ ω o L) =
          bareDiagonal ω o L + (∑ i ∈ goodᶜ, flipTerm γ ω o i) + F.total ∧
        F.Intervals ∧ F.Bounded (t/40) (Real.exp (-(3*t/2))) := by
  classical
  filter_upwards [ae_transverse_bound P] with ω hω
  intro o L
  let ε := Real.exp (-t/20)
  let good := regularSites L o ε ω
  have amp (i : Fin L) : |γ * transverse ω (o + (i.val : ℤ))| ≤ Real.exp (-t) := by
    rw [abs_mul, ← size]
    exact mul_le_of_le_one_right (abs_nonneg γ) (hω _)
  have pass (i : Fin L) (hi : i ∈ good) :
      FirstRotation.Pass (bareEnergy ω o) (γ * transverse ω (o + (i.val : ℤ))) i
        (Real.exp (-t)/ε) := by
    rw [← size]
    exact pass_of_not_siteResonant γ (Real.exp_pos _) (Finset.mem_filter.mp hi).2 (hω _)
  have prices := first_scale_prices t ht
  obtain ⟨_, W, F, _, _, _, _, form, intervals, remainder⟩ :=
    FirstRotation.weighted_first_rotation γ ω o good (Real.exp_pos _).le
      (show 0 ≤ Real.exp (-t)/ε by dsimp [ε]; positivity)
      (show 0 ≤ t/40 by linarith) (show t/40 < t/20 by linarith) amp pass prices.1
  exact ⟨W, F, form, intervals, fun i => (remainder i).trans prices.2⟩

end ImbrieModel
