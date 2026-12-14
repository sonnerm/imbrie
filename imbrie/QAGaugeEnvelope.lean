import imbrie.QAGaugeStitch
import imbrie.QAGaugeReach
import imbrie.QAGaugePositive
import imbrie.QFEtHp

/-! # Positive mass using the envelope at promotion

The lower bound on the exponent and the bound on the anchor radius
are measured on the original interval of each positive atom.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW

namespace QAGauge

section Bound
variable {L : ℕ} {Y : GState L} {A : Finset Y.st.aIdx} {M : ℕ} {φ : Fin L → ℝ}
    {W ε us : ℝ}

def originalLevel (Y : GState L) (φ : Fin L → ℝ) (j : Y.st.aIdx) : ℕ :=
  ⌊max ((Y.st.atom j).grade : ℝ) (QRS4C.sFloor φ (I1RLDefs.kindSupp (Y.st.atom j).kind))⌋₊

def posTail (W ε us : ℝ) (M : ℕ) (f : ℝ) : ℝ :=
  2 * W * (2 * (M : ℝ) + 1) * (4 * QPConstExCI.DsT * ε ^ us) ^ (exitGrade M f) / (1 - 4 * QPConstExCI.DsT * ε ^ us)

theorem original_sum (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (hq : 4 * QPConstExCI.DsT * ε ^ us < 1) (hreg : PosReg Y.st A QPConstExCI.DsT) (f : ℝ) (z : ℤ)
    (hr : ∀ j ∈ A, |anchor (Y.st.atom j) - z| ≤ (↑M : ℤ) * (↑(originalLevel Y φ j) + 1) ∧
      exitGrade M f ≤ originalLevel Y φ j) :
    ∑ j ∈ A, 2 * originalEnvelope W ε us φ (Y.st.atom j) ≤ posTail W ε us M f := by
  have hg : ∀ j ∈ A, (Y.st.atom j).grade ≤ originalLevel Y φ j :=
    fun _ _ => Nat.le_floor (le_max_left _ _)
  have hD := QPConstExCI.one_le_DsT
  refine le_trans ?_ (QFEtHp.fiber_bound A (originalLevel Y φ) (fun j => |(Y.st.atom j).weight|)
    (exitGrade M f) hW (by positivity) (by positivity) (Real.rpow_nonneg hε.le us) hq
    (fun _ hj => (hr _ hj).2) (shell_mass hD (fun _ _ => abs_nonneg _) hreg hg
      (fun _ hj => (hr _ hj).1)))
  refine Finset.sum_le_sum fun j _ => ?_
  have h : (originalLevel Y φ j : ℝ) ≤ max (max ((Y.st.atom j).grade : ℝ) ↑(0 : ℕ))
      (QRS4C.sFloor φ (I1RLDefs.kindSupp (Y.st.atom j).kind)) := by
    refine le_trans (Nat.floor_le (le_trans (Nat.cast_nonneg _) (le_max_left _ _))) ?_
    exact max_le_max (le_max_left _ _) le_rfl
  unfold originalEnvelope QPS2.env
  have hp : (ε ^ us) ^ (originalLevel Y φ j) = ε ^ (us * (originalLevel Y φ j : ℝ)) := by
    rw [Real.rpow_mul hε.le,Real.rpow_natCast]
  rw [← mul_assoc,← mul_assoc,hp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (mul_le_mul_of_nonneg_left h hus)

/-- Reserve the spatial factor before discretizing grades. This avoids
the factor of two one would lose near the first shell transition. -/
def posContribution (W ε us r : ℝ) (M : ℕ) (f : ℝ) : ℝ :=
  ε ^ (r * f) * posTail W ε (us - r * M / 2) M f

theorem scaled_sum {r : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r)
    (hus : 0 ≤ us - r * M / 2) (hq : 4 * QPConstExCI.DsT * ε ^ (us - r * M / 2) < 1)
    (hreg : PosReg Y.st A QPConstExCI.DsT) (f : ℝ) (z : ℤ)
    (h : ∀ j ∈ A, |anchor (Y.st.atom j) - z| ≤ (↑M : ℤ) * (↑(originalLevel Y φ j) + 1) ∧
      exitGrade M f ≤ originalLevel Y φ j ∧
      2*f ≤ M * max ((Y.st.atom j).grade : ℝ) (QRS4C.sFloor φ (I1RLDefs.kindSupp (Y.st.atom j).kind))) :
    ∑ j ∈ A, 2 * originalEnvelope W ε us φ (Y.st.atom j) ≤ posContribution W ε us r M f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (original_sum hW hε hε1 hus hq hreg f z
    (φ := φ) (fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩)) (Real.rpow_nonneg hε.le (r * f)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let a := Y.st.atom j
  let u := max (a.grade : ℝ) (QRS4C.sFloor φ (I1RLDefs.kindSupp a.kind))
  have hu : 2 * f ≤ (M : ℝ) * u := (h j hj).2.2
  have he : us * u ≥ r * f + (us - r * M / 2) * u := by
    linarith only [mul_le_mul_of_nonneg_left hu hr]
  have hh := Real.rpow_le_rpow_of_exponent_ge hε hε1 he
  rw [Real.rpow_add hε] at hh
  unfold originalEnvelope QPS2.env
  simp only [Nat.cast_zero,max_eq_left (Nat.cast_nonneg _)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg hW (abs_nonneg a.weight))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  change 2 * (W * |a.weight| * (ε ^ (r * f) * ε ^ ((us - r * M / 2) * u))) ≤
    ε ^ (r * f) * (2 * (W * |a.weight| * ε ^ ((us - r * M / 2) * u)))
  exact le_of_eq (by ring)

end Bound
end QAGauge
