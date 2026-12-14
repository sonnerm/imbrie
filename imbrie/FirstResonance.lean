import imbrie.FlipGap
import imbrie.Resonance

/-! # The site test and the probability of a resonant run

All four neighboring sign choices are allowed in the test, including at the
boundary. This covers every transition of the plus-boundary Hamiltonian.
-/

noncomputable section
open MBL MeasureTheory
open scoped ENNReal
namespace ImbrieModel

def neighborShift (x : ℤ) (q : Neighbors) (z : Stream × Stream) : ℝ :=
  z.2 (x-1) * spinSign q.1 + z.2 x * spinSign q.2

def SiteResonant (ε : ℝ) (ω : Disorder) (x : ℤ) : Prop :=
  ∃ q, field ω x ∈ flipWindow ε (neighborShift x q ω.2)

/-- A uniform joint probability bound, including adjacent tests that share bonds. -/
theorem law_sites_resonant_le (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) :
    law P {ω | ∀ i ∈ S, SiteResonant ε ω i} ≤
      (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε)) ^ S.card := by
  apply law_four_windows_le (fun i => P.marginal (i, 0))
      ((streamLaw P 1).prod (streamLaw P 2)) _ (fun i => P.dominated (i, 0))
      neighborShift
  intro i q
  unfold neighborShift
  fun_prop

/-- The probability that every site from x up to and including y is resonant.
In one dimension this is precisely connectivity by nearest-neighbor resonant sites. -/
theorem law_resonant_run_le (P : DisorderLaw) (x y : ℤ) (ε : ℝ) :
    law P {ω | ∀ i ∈ Finset.Icc x y, SiteResonant ε ω i} ≤
      (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε)) ^ (y+1-x).toNat := by
  simpa only [Int.card_Icc] using law_sites_resonant_le P (Finset.Icc x y) ε

private theorem left_sign_exists {L : ℕ} (s : Config L) (k : Fin (L+1)) :
    ∃ q, leftSpin s k = spinSign q := by
  refine Fin.cases ⟨0, by simp [leftSpin, spinSign]⟩ (fun j => ⟨s j, by simp [leftSpin]⟩) k

private theorem right_sign_exists {L : ℕ} (s : Config L) (k : Fin (L+1)) :
    ∃ q, rightSpin s k = spinSign q := by
  refine Fin.lastCases ⟨0, by simp [rightSpin, spinSign]⟩
    (fun j => ⟨s j, by simp [rightSpin]⟩) k

/-- Outside the four-sign test all physical flip denominators are safe,
including the one-site box with two exterior bonds. -/
theorem gap_le_of_not_siteResonant {L : ℕ} {ε : ℝ} {ω : Disorder} {o : ℤ}
    {i : Fin L} (h : ¬SiteResonant ε ω (o + (i.val : ℤ))) (s : Config L) :
    ε ≤ |bareEnergy ω o s - bareEnergy ω o (flip s i)| := by
  obtain ⟨l, hl⟩ := left_sign_exists s i.castSucc
  obtain ⟨r, hr⟩ := right_sign_exists s i.succ
  have safe : ε ≤ |2 * (field ω (o + (i.val : ℤ)) +
      neighborShift (o + (i.val : ℤ)) (l,r) ω.2)| :=
    not_lt.mp (fun bad => h ⟨(l,r), bad⟩)
  rw [bareEnergy_flip_sub, hl, hr]
  have habs : |spinSign (s i)| = 1 := by unfold spinSign; split <;> norm_num
  rw [abs_mul, abs_mul, habs, mul_one]
  simpa only [neighborShift, bond, abs_mul, ← add_assoc] using safe

end ImbrieModel
