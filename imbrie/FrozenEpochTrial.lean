import imbrie.InstalledTrial

/-! # Fixed-floor inversion during an epoch with a frozen reference -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FrozenEpoch

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- An eligible window avoids the previous epoch's reserve even after the
generator is padded. All comparisons use the same energy and floor. -/
def Pass (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old F : Region L) : Prop :=
  Disjoint (pad d F) old ∧ ∀ s u : Config L, s ≠ u →
    (∀ j ∉ F, s j = u j) → g ≤ |e s-e u|

def accepted (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) := X.select (fun j => Pass e g d old (X.region j))

def deferred (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) := X.select (fun j => ¬Pass e g d old (X.region j))

def generator (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L) (X : Interaction L ι)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F)) : Interaction L ι where
  region j := pad d (X.region j)
  term j := swGenerator e ((accepted e g d old X).term j)
  supported j := InstalledTrial.supported_generator ((accepted e g d old X).supported j)
    (fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩) (loc _)

private theorem sw_zero (e : Config L → ℝ) : swGenerator e (0 : Op L) = 0 := by
  ext; simp [swGenerator]

omit [Fintype ι] in
theorem generator_term_bound (e : Config L → ℝ) {g : ℝ} (hg : 0 < g) (d : ℕ)
    (old : Region L) (X : Interaction L ι) (loc) (off : ∀ j s, X.term j s s = 0) (j : ι) :
    ‖(generator e g d old X loc).term j‖ ≤ (2/g)*‖X.term j‖ := by
  change ‖swGenerator e (if Pass e g d old (X.region j) then X.term j else 0)‖ ≤ _
  split_ifs with h
  · exact (InstalledTrial.pass_of_separated (X.supported j) (off j) hg h.2 le_rfl).2
  · rw [sw_zero,norm_zero]
    positivity

/-- The price of the collar is paid at the epoch weight. It depends on
the width of the old reference, independently of the maximum trial width. -/
theorem generator_bounded (e : Config L → ℝ) {g : ℝ} (hg : 0 < g) (d : ℕ)
    (old : Region L) (X : Interaction L ι) (loc) (off : ∀ j s, X.term j s s = 0)
    {μ m : ℝ} (μ0 : 0 ≤ μ) (m0 : 0 ≤ m) (ints : X.Intervals) (bd : X.Bounded μ m) :
    (generator e g d old X loc).Bounded μ ((2*(d:ℝ)+1)*Real.exp (μ*(2*d))*((2/g)*m)) := by
  let A := generator e g d old X loc
  let C := Real.exp (μ*(2*d))*(2/g)
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  intro i
  have localMass := Interaction.touch_sum bd (ball i d)
  have card : ((ball i d).card:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i d
  have price : C*((ball i d).card*m) ≤ (2*(d:ℝ)+1)*Real.exp (μ*(2*d))*((2/g)*m) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card m0) c0).trans_eq (by dsimp [C]; ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left localMass c0).trans price)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (if i ∈ A.region j then A.weight μ j else 0) ≤ _
  by_cases hi : i ∈ A.region j
  · obtain ⟨z,hz,near⟩ := Finset.mem_biUnion.mp hi
    have meets : ¬Disjoint (ball i d) (X.region j) :=
      Finset.not_disjoint_iff.mpr ⟨z,by simpa [ball,and_comm] using near,hz⟩
    simp only [hi,ite_true,meets,ite_false,Interaction.weight]
    have hb := generator_term_bound e hg d old X loc off j
    change ‖A.term j‖ ≤ _ at hb
    by_cases zero : X.term j = 0
    · simp only [zero,norm_zero,mul_zero] at hb ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb
    · have width := pad_card (ints j zero) d
      have w : ((A.region j).card:ℝ) ≤ (X.region j).card+2*(d:ℝ) := by
        change ((pad d (X.region j)).card:ℝ) ≤ _
        exact_mod_cast width
      have ew : Real.exp (μ*(A.region j).card) ≤ Real.exp (μ*(2*d))*Real.exp (μ*(X.region j).card) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left w μ0])
      exact (mul_le_mul ew hb (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)
  · simp only [hi,ite_false]
    exact mul_nonneg c0 (by split_ifs <;> first | exact le_rfl | exact X.weight_nonneg ..)

omit [Fintype ι] in
theorem generator_intervals (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc) (ints : X.Intervals) : (generator e g d old X loc).Intervals := by
  intro j nz
  have live : (accepted e g d old X).term j ≠ 0 := by
    intro z
    exact nz (by simp [generator,z,sw_zero])
  exact pad_interval (Interaction.intervals_select ints _ j live) d

theorem cancel (e : Config L → ℝ) {g : ℝ} (hg : 0 < g) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc) (off : ∀ j s, X.term j s s = 0) :
    let A := (generator e g d old X loc).total
    let D := diagonal (fun s => (e s:ℂ))
    A*D-D*A = -(accepted e g d old X).total := by
  intro A D
  dsimp only [A,Interaction.total]
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ok : Pass e g d old (X.region j)
  · have selected : (accepted e g d old X).term j = X.term j := ite_eq_left ok
    change swGenerator e _ * D - D * swGenerator e _ = -_
    rw [selected]
    exact InstalledTrial.cancel_term (InstalledTrial.pass_of_separated (X.supported j) (off j) hg ok.2 le_rfl)
  · have unselected : (accepted e g d old X).term j = 0 := ite_eq_right ok
    change swGenerator e _ * D - D * swGenerator e _ = -_
    rw [unselected,sw_zero,zero_mul,mul_zero,sub_zero,neg_zero]

theorem skew (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc) (herm : ∀ j, (X.term j).IsHermitian) :
    star (generator e g d old X loc).total = -(generator e g d old X loc).total := by
  rw [Interaction.total,star_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply swGenerator_skew
  change (if _ then X.term j else 0).IsHermitian
  split_ifs <;> first | exact herm j | exact isHermitian_zero

/-- The old reserve is carried through the exact rotation at zero cost.
Only newly reserved terms enter this epoch's Lie-series input. -/
theorem fixes_reserve (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc) (herm : ∀ j, (X.term j).IsHermitian)
    (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old) :
    inEigenbasis (ClearSweep.frame (generator e g d old X loc) (skew e g d old X loc herm)) P.total =
      P.total := by
  let A := generator e g d old X loc
  let V := ClearSweep.frame A (skew e g d old X loc herm)
  have comm : Commute A.total P.total := by
    apply Commute.sum_left
    intro j _
    apply Commute.sum_right
    intro k _
    by_cases h : Pass e g d old (X.region j)
    · by_cases nz : P.term k = 0
      · rw [nz]; exact Commute.zero_right _
      · exact commute_supported_disjoint (A.supported j) (P.supported k) (h.1.mono_right (inside k nz))
    · have z : A.term j = 0 := by
        change swGenerator e (if _ then _ else _) = 0
        rw [ite_eq_right h,sw_zero]
      rw [z]; exact Commute.zero_left _
  have fixed : Commute (V:Op L) P.total := comm.exp_left
  change (V:Op L)*P.total*star (V:Op L) = _
  rw [fixed.eq,Matrix.mul_assoc,show (V:Op L)*star (V:Op L) = 1 from V.property.2,mul_one]

end ImbrieModel.Multiscale.FrozenEpoch
