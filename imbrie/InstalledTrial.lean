import imbrie.FiniteOrderStep

/-! # Numerator-priced inversion against a finite-range installed reference -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.InstalledTrial

variable {L : ℕ}

def Pass (e : Config L → ℝ) (X : Op L) (η : ℝ) : Prop :=
  (∀ s u, X s u ≠ 0 → e s ≠ e u) ∧ ‖swGenerator e X‖ ≤ η

private theorem agree_of_entry {F : Region L} {X : Op L} (supp : MFI.SupportedOn F X)
    {s u : Config L} (hit : X s u ≠ 0) : ∀ j ∉ F, s j = u j := by
  intro j outside
  by_contra ne
  exact hit (HeavyTail.apply_eq_zero_of_commute_z X j (supp j outside (pauli 2)).symm s u ne)

theorem pass_of_separated {F : Region L} {X : Op L} {e : Config L → ℝ} {g η : ℝ}
    (supp : MFI.SupportedOn F X) (diag : ∀ s, X s s = 0) (hg : 0 < g)
    (sep : ∀ s u, s ≠ u → (∀ j ∉ F, s j = u j) → g ≤ |e s-e u|)
    (cost : (2/g)*‖X‖ ≤ η) : Pass e X η := by
  let label (s : Config L) : {j : Fin L // j ∉ F} → Fin 2 := fun j => s j.val
  have same {s u : Config L} (h : label s = label u) : ∀ j ∉ F, s j = u j :=
    fun j hj => congrFun h ⟨j,hj⟩
  constructor
  · intro s u hit
    have ne : s ≠ u := fun su => hit (su ▸ diag u)
    exact sub_ne_zero.mp (abs_pos.mp (hg.trans_le (sep s u ne (agree_of_entry supp hit))))
  · apply (swGenerator_bound label e X ?_ hg (fun s u h eq => sep s u h (same eq))).trans cost
    intro s u diff
    by_contra hit
    exact diff (funext fun j => agree_of_entry supp hit j.val j.property)

/-- For a passing term the cancellation is exact even on degenerate spectra,
since the test checks every nonzero matrix entry for an exact resonance. -/
theorem cancel_term {e : Config L → ℝ} {X : Op L} {η : ℝ} (ok : Pass e X η) :
    let D := diagonal (fun s => (e s : ℂ))
    swGenerator e X * D - D * swGenerator e X = -X := by
  intro D
  ext s u
  simp only [D, Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,
    swGenerator,Matrix.of_apply]
  by_cases hit : X s u = 0
  · simp [hit]
  · have ne : (e s:ℂ)-(e u:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ok.1 s u hit)
    push_cast
    field_simp
    ring

theorem supported_generator {X : Op L} {e : Config L → ℝ} {F W : Region L}
    (supp : MFI.SupportedOn F X) (sub : F ⊆ W) (locality : LocalEnergyDifferences e F W) :
    MFI.SupportedOn W (swGenerator e X) := by
  have eq : swGenerator e X = swGenerator (fun s => e (splice W s 0)) X := by
    ext s u
    by_cases h : X s u = 0
    · simp [swGenerator,h]
    · simp only [swGenerator,Matrix.of_apply,locality s u (agree_of_entry supp h) 0]
  rw [eq]
  exact swGenerator_frozen_support W e (supp.mono sub)

variable {ι : Type} [Fintype ι]

def accepted (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ) :=
  X.select (fun i => Pass e (X.term i) (η i))

def deferred (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ) :=
  X.select (fun i => ¬Pass e (X.term i) (η i))

def generator (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ)
    (W : ι → Region L) (sub : ∀ j, X.region j ⊆ W j)
    (loc : ∀ j, LocalEnergyDifferences e (X.region j) (W j)) : Interaction L ι where
  region := W
  term j := swGenerator e ((accepted e X η).term j)
  supported j := supported_generator ((accepted e X η).supported j) (sub j) (loc j)

omit [Fintype ι] in
theorem generator_term_bound (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ)
    (hp : ∀ j, 0 ≤ η j) (W : ι → Region L) (sub loc) (j : ι) :
    ‖(generator e X η W sub loc).term j‖ ≤ η j := by
  change ‖swGenerator e (if Pass e (X.term j) (η j) then X.term j else 0)‖ ≤ _
  split_ifs with h
  · exact h.2
  · have z : swGenerator e (0 : Op L) = 0 := by ext; simp [swGenerator]
    simpa only [z,norm_zero] using hp j

omit [Fintype ι] in
theorem accepted_hermitian (e : Config L → ℝ) {X : Interaction L ι} (η : ι → ℝ)
    (h : ∀ j, (X.term j).IsHermitian) (j : ι) : ((accepted e X η).term j).IsHermitian := by
  change (if Pass e (X.term j) (η j) then X.term j else 0).IsHermitian
  split_ifs <;> first | exact h j | exact Matrix.isHermitian_zero

theorem generator_skew (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ)
    (W : ι → Region L) (sub loc) (h : ∀ j, (X.term j).IsHermitian) :
    star (generator e X η W sub loc).total = -(generator e X η W sub loc).total := by
  rw [Interaction.total,star_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => swGenerator_skew e (accepted_hermitian e η h j)

theorem cancel (e : Config L → ℝ) (X : Interaction L ι) (η : ι → ℝ)
    (W : ι → Region L) (sub loc) :
    let A := (generator e X η W sub loc).total
    let D := diagonal (fun s => (e s : ℂ))
    A*D-D*A = -(accepted e X η).total := by
  intro A D
  dsimp only [A,Interaction.total]
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change swGenerator e (if Pass e (X.term j) (η j) then X.term j else 0)*D -
    D*swGenerator e (if Pass e (X.term j) (η j) then X.term j else 0) = -_
  by_cases h : Pass e (X.term j) (η j)
  · simpa only [accepted,Interaction.select,ite_eq_left h] using cancel_term h
  · have z : swGenerator e (0 : Op L) = 0 := by ext; simp [swGenerator]
    simp [accepted,Interaction.select,h,z]

end ImbrieModel.Multiscale.InstalledTrial
