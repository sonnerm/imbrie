import imbrie.ext.bounded_mbl.RatioOperator
import imbrie.ScaleClass

/-! # The accepted part of a graded trial in the installed frame -/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}

/-- Input tests describe the physical source before the rotation. The
generator window can exceed the support of the source through the gap. -/
structure ClearTrial (x : ScaleClass P γ t p o L k) (ι : Type) [Fintype ι] where
  source : ImbrieModel.Disorder → Interaction L ι
  rest : ImbrieModel.Disorder → Interaction L x.RIndex
  split : ∀ᵐ ω ∂law P, (x.remainder ω).total = (source ω).total + (rest ω).total
  degree : ι → ℕ
  degree_pos : ∀ j, 0 < degree j
  pass : ImbrieModel.Disorder → Finset ι
  herm : ∀ ω j, ((source ω).term j).IsHermitian
  ratio : ∀ᵐ ω ∂law P, ∀ j ∈ pass ω, ∀ s u,
    ‖(source ω).term j s u‖ ≤ Real.exp (-p.gain*t*degree j)*|x.energy ω s-x.energy ω u|
  failure_price : ∀ (i : Fin L) (d : ℕ),
    law P {ω | ∃ j, j ∉ pass ω ∧ (source ω).term j ≠ 0 ∧ i ∈ (source ω).region j ∧
      d ≤ degree j} ≤ ENNReal.ofReal (p.hullFactor*Real.exp (-p.hullRate*t*d))
  window : ImbrieModel.Disorder → ι → Region L
  local_generator : ∀ ω j, j ∈ pass ω →
    MFI.SupportedOn (window ω j) (swGenerator (x.energy ω) ((source ω).term j))
  clear_window : ∀ ω j, j ∈ pass ω → ∀ I ∈ x.paid ω, Disjoint (window ω j) I

namespace ClearTrial
variable {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] (v : ClearTrial x ι)

def accepted (ω : ImbrieModel.Disorder) := (v.source ω).select (· ∈ v.pass ω)

def kept (ω : ImbrieModel.Disorder) :=
  ((v.source ω).select (· ∉ v.pass ω)).append (v.rest ω)

theorem split_accepted : ∀ᵐ ω ∂law P,
    (x.remainder ω).total = (v.accepted ω).total + (v.kept ω).total := by
  filter_upwards [v.split] with ω h
  rw [h,Interaction.select_complement (v.source ω) (· ∈ v.pass ω)]
  simp only [accepted,kept,Interaction.append_total,add_assoc]

def generator (ω : ImbrieModel.Disorder) : Interaction L ι where
  region := v.window ω
  term := fun j => if j ∈ v.pass ω then swGenerator (x.energy ω) ((v.source ω).term j) else 0
  supported := by
    intro j
    split_ifs with h
    · exact v.local_generator ω j h
    · exact fun _ _ _ => Commute.zero_right _

theorem generator_total (ω : ImbrieModel.Disorder) : (v.generator ω).total =
    ∑ j ∈ v.pass ω, swGenerator (x.energy ω) ((v.source ω).term j) := by
  simp [Interaction.total,generator]

theorem skew (ω : ImbrieModel.Disorder) : star (v.generator ω).total = -(v.generator ω).total := by
  rw [generator_total,star_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => swGenerator_skew _ (v.herm ω j)

def rotation (ω : ImbrieModel.Disorder) : Frame L :=
  ⟨NormedSpace.exp (v.generator ω).total, WeakLink.Approx.matrix_exp_skew_unitary _ (v.skew ω)⟩

theorem cancel : ∀ᵐ ω ∂law P, let D := diagonal fun s => (x.energy ω s : ℂ)
    (v.generator ω).total * D - D * (v.generator ω).total = -(v.accepted ω).total := by
  filter_upwards [v.ratio] with ω ratio
  intro D
  have sel : (v.accepted ω).total = ∑ j ∈ v.pass ω, (v.source ω).term j := by
    simp [accepted,Interaction.total,Interaction.select]
  rw [generator_total,sel,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ext s u
  simp only [D,Matrix.sub_apply,mul_diagonal,diagonal_mul,swGenerator,Matrix.of_apply,Matrix.neg_apply]
  by_cases eq : x.energy ω s = x.energy ω u
  · have z := norm_le_zero_iff.mp (by simpa [eq] using ratio j hj s u)
    rw [z]
    simp
  · push_cast
    field_simp [show (x.energy ω s : ℂ)-x.energy ω u ≠ 0 by exact_mod_cast sub_ne_zero.mpr eq]
    ring

theorem commute_pending : ∀ᵐ ω ∂law P, Commute (v.generator ω).total (x.pending ω).total := by
  filter_upwards [x.reserved] with ω old
  rw [generator_total]
  apply Commute.sum_left
  intro j hj
  apply Commute.sum_right
  intro l _
  by_cases z : (x.pending ω).term l = 0
  · simp [z]
  obtain ⟨I,hI,sub⟩ := old l z
  obtain ⟨J,hJ,sub'⟩ := x.covered ω I hI
  exact commute_supported_disjoint (v.local_generator ω j hj) ((x.pending ω).supported l)
    ((v.clear_window ω j hj J hJ).mono_right (sub.trans sub'))

end ClearTrial
end ImbrieModel.Multiscale
