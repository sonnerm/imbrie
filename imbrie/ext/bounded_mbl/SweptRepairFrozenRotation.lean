import imbrie.ext.bounded_rg.SpectatorProfile
import imbrie.ext.bounded_mbl.RatioOperator
import imbrie.ext.bounded_mbl.SpectatorGenerator

/-! # Canonical rotation of tested transitions in a frozen spectator sector -/

open MBL MBL.Imbrie Matrix BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.SweptRepairFrozenRotation
variable {L : ℕ}

def energy (W : Finset (Fin L)) (Y : Op L) (s : Config L) : ℝ :=
  (Y (splice W s 0) (splice W s 0)).re

def source (W : Finset (Fin L)) (P : Config L → Config L → Prop) (Y : Op L) : Op L :=
  freeze W 0 (Matrix.of fun s t => if P s t then Y s t else 0)

theorem source_apply (W : Finset (Fin L)) (P : Config L → Config L → Prop) (Y : Op L)
    (s t : Config L) : source W P Y s t =
    if ∀ j∉W, s j=t j then
      if P (splice W s 0) (splice W t 0) then Y (splice W s 0) (splice W t 0) else 0
    else 0 := by rw [source,freeze_apply]; rfl

def generator (W : Finset (Fin L)) (P : Config L → Config L → Prop) (Y : Op L) : Op L :=
  swGenerator (energy W Y) (source W P Y)

variable (W : Finset (Fin L)) (P : Config L → Config L → Prop) (Y : Op L)

theorem source_supported : MFI.SupportedOn W (source W P Y) := by
  unfold source freeze
  rw [← lift_fixed W]
  exact MFI.supportedOn_localize _ _

theorem generator_supported : MFI.SupportedOn W (generator W P Y) :=
  swGenerator_frozen_support W (fun s => (Y s s).re) (source_supported W P Y)

theorem source_hermitian (sym : ∀ s t, P s t ↔ P t s) (herm : Y.IsHermitian) :
    (source W P Y).IsHermitian := by
  ext s t
  simp only [conjTranspose_apply,source_apply]
  by_cases out : ∀ j∉W,s j=t j
  · have rev : ∀ j∉W,t j=s j := fun j hj => (out j hj).symm
    rw [ite_eq_left out,ite_eq_left rev,← sym (splice W s 0) (splice W t 0)]
    split_ifs
    · exact herm.apply _ _
    · exact star_zero _
  · have rev : ¬∀ j∉W,t j=s j := fun h => out fun j hj => (h j hj).symm
    simp [out,rev]

def Pass (q : ℝ) : Prop :=
  ∀ s t, P (splice W s 0) (splice W t 0) →
    ‖Y (splice W s 0) (splice W t 0)‖ ≤ q*|energy W Y s-energy W Y t|

theorem source_ratio {q : ℝ} (hq : 0≤q) (pass : Pass W P Y q) (s t : Config L) :
    ‖source W P Y s t‖≤q*|energy W Y s-energy W Y t| := by
  rw [source_apply]
  split_ifs with _ h
  · exact pass s t h
  all_goals rw [norm_zero]; positivity

theorem frozen_rotation (sym : ∀ s t, P s t ↔ P t s) (herm : Y.IsHermitian)
    {q : ℝ} (hq : 0≤q) (pass : Pass W P Y q) :
    let A := generator W P Y
    let D := diagonal fun s => (energy W Y s : ℂ)
    MFI.SupportedOn W A ∧ star A= -A ∧ A*D-D*A= -source W P Y ∧
      ‖A‖ ≤ (2:ℝ)^W.card*q := by
  intro A D
  have h := source_hermitian W P Y sym herm
  have ratio := source_ratio W P Y hq pass
  refine ⟨generator_supported W P Y,swGenerator_skew _ h,?_,?_⟩
  · ext s t
    simp only [A,D,generator,swGenerator,Matrix.sub_apply,mul_diagonal,diagonal_mul,
      Matrix.of_apply,Matrix.neg_apply]
    by_cases eq : energy W Y s=energy W Y t
    · have z : source W P Y s t=0 := norm_le_zero_iff.mp (by simpa [eq] using ratio s t)
      simp [z]
    · push_cast
      field_simp [show (energy W Y s : ℂ)-energy W Y t≠0 by exact_mod_cast sub_ne_zero.mpr eq]
      ring
  · simpa [A,generator] using supported_degree_ratio_norm W (energy W Y) (source W P Y) h
      (source_supported W P Y) W.card 1 (by simp) hq (by simpa using ratio)

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

def gate (sym : ∀ s t, P s t ↔ P t s) (herm : Y.IsHermitian) : unitaryGroup (Config L) ℂ :=
  ⟨NormedSpace.exp (generator W P Y),
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (swGenerator_skew _ (source_hermitian W P Y sym herm))⟩

theorem gate_supported (sym : ∀ s t, P s t ↔ P t s) (herm : Y.IsHermitian) :
    MFI.SupportedOn W (gate W P Y sym herm).val :=
  fun j hj Q => (generator_supported W P Y j hj Q).exp_right

/-- An exterior pivot changes and all changes lie in the allowed block. -/
def pivotPairs (F : Finset (Fin L)) (i : Fin L) (s t : Config L) : Prop :=
  s i ≠ t i ∧ ∀ j∉F,s j=t j

theorem pivotPairs_symm (F : Finset (Fin L)) (i : Fin L) (s t : Config L) :
    pivotPairs F i s t ↔ pivotPairs F i t s :=
  ⟨fun h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩,
   fun h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩⟩

/-- The norm counts only spins allowed to change, even when the tested
coefficients read a much larger spectator collar. -/
theorem generator_norm_of_flips (F : Finset (Fin L))
    (flips : ∀ s t, P s t → ∀ j∉F,s j=t j)
    (sym : ∀ s t, P s t ↔ P t s) (herm : Y.IsHermitian)
    {q : ℝ} (hq : 0≤q) (pass : Pass W P Y q) :
    ‖generator W P Y‖ ≤ (2:ℝ)^F.card*q := by
  let menu (s : Config L) := Finset.univ.filter fun t : Config L => ∀ j∉F,s j=t j
  have off (s t : Config L) (ht : t∉menu s) : source W P Y s t=0 := by
    rw [source_apply]
    split_ifs with out pair
    · exfalso
      apply ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun j hj => ?_⟩
      by_cases inside : j∈W
      · simpa [splice,inside] using flips _ _ pair j hj
      · exact out j inside
    all_goals rfl
  have size (s : Config L) : (menu s).card≤2^F.card :=
    card_agree_outside F s _ fun _ ht => (Finset.mem_filter.mp ht).2
  simpa [generator] using swGenerator_ratio_menu (energy W Y) (source W P Y)
    (source_hermitian W P Y sym herm) menu off _ size hq (fun s t _ => source_ratio W P Y hq pass s t)

end BoundedMBL.SweptRepairFrozenRotation
