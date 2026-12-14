import imbrie.ScaleClass
import imbrie.ext.bounded_mbl.RetainedInteraction

/-! # Per-atom residual mass after reserving hull interiors

A nonzero interval interaction meeting a hull and leaving it contains its
left or right endpoint. These two physical site budgets control its total
mass at the contracted atom independently of the length of the hull.
-/

noncomputable section
open MBL BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

variable {L r : ℕ} {ι : Type} [Fintype ι]

def Internal (B : Hulls L) (R : Interaction L ι) (h : ι) : Prop :=
  ∃ I ∈ B, R.region h ⊆ I

theorem mem_atom (B : Hulls L) (i : Fin L) : i ∈ atom B i :=
  Finset.mem_insert_self ..

theorem atom_of_mem {B : Hulls L} (geometry : CoreGeometry B r) {I : Region L}
    (hI : I ∈ B) {i : Fin L} (hi : i ∈ I) : atom B i = I := by
  apply Finset.Subset.antisymm
  · intro j hj
    obtain he | hmem := Finset.mem_insert.mp hj
    · exact he ▸ hi
    · obtain ⟨J,hJ,hjJ⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨hJB,hiJ⟩ := Finset.mem_filter.mp hJ
      have e : J = I := by
        by_contra hne
        exact (Finset.disjoint_left.mp (geometry.disjoint J hJB I hI hne)) hiJ hi
      exact e ▸ hjJ
  · intro j hj
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨I,Finset.mem_filter.mpr ⟨hI,hi⟩,hj⟩

theorem atom_of_clear {B : Hulls L} {i : Fin L} (hi : Clear B i) : atom B i = {i} := by
  have empty : B.filter (fun I => i ∈ I) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun I h => (hi I (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)
  simp [atom,empty]

private theorem hit_endpoint {B : Hulls L} (geometry : CoreGeometry B r) {I S : Region L}
    (hI : I ∈ B) (ne : I.Nonempty) (ints : ∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S)
    {z : Fin L} (inside : z ∈ I) (hit : z ∈ S) (leaves : ¬ S ⊆ I) :
    I.min' ne ∈ S ∨ I.max' ne ∈ S := by
  obtain ⟨w,hw,out⟩ := Finset.not_subset.mp leaves
  have hw' : w < I.min' ne ∨ I.max' ne < w := by
    by_contra! he
    exact out (geometry.intervals I hI _ (Finset.min'_mem ..) _ (Finset.max'_mem ..)
      (Finset.mem_Icc.mpr ⟨he.1,he.2⟩))
  rcases hw' with h | h
  · exact Or.inl (ints w hw z hit (Finset.mem_Icc.mpr ⟨h.le,I.min'_le z inside⟩))
  · exact Or.inr (ints z hit w hw (Finset.mem_Icc.mpr ⟨I.le_max' z inside,h.le⟩))

/-- The ordinary per-site mass budget pays twice after contraction if
all internal nonzero terms have been reserved. -/
theorem contractedBound_of_exterior {B : Hulls L} (geometry : CoreGeometry B r)
    {R : Interaction L ι} (intervals : R.Intervals) {μ b : ℝ} (hμ : 0 ≤ μ)
    (bound : R.Bounded μ b) (exterior : ∀ h, R.term h ≠ 0 → ¬ Internal B R h) :
    ContractedBound B R μ (2*b) := by
  intro i
  let W h := Real.exp (μ * (contracted B (R.region h)).card) * ‖R.term h‖
  let localMass (j : Fin L) (h : ι) := if j ∈ R.region h then R.weight μ h else 0
  have nn j h : 0 ≤ localMass j h := by
    dsimp only [localMass]
    split <;> simp [Interaction.weight, mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
  have shrink h : W h ≤ R.weight μ h := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Finset.card_image_le) hμ
  change (∑ h, if atom B i ∈ contracted B (R.region h) then W h else 0) ≤ _
  by_cases covered : ∃ I ∈ B, i ∈ I
  · obtain ⟨I,hI,hi⟩ := covered
    let lo := I.min' ⟨i,hi⟩
    let up := I.max' ⟨i,hi⟩
    calc
      _ ≤ ∑ h, (localMass lo h + localMass up h) := by
        apply Finset.sum_le_sum
        intro h _
        split_ifs with touches
        · by_cases nz : R.term h = 0
          · simpa [W,nz] using add_nonneg (nn lo h) (nn up h)
          · obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp touches
            have hzI : z ∈ I := by
              rw [← atom_of_mem geometry hI hi, ← ez]
              exact mem_atom B z
            have out : ¬ R.region h ⊆ I := fun sub => exterior h nz ⟨I,hI,sub⟩
            rcases hit_endpoint geometry hI ⟨i,hi⟩ (intervals h nz) hzI hz out with hl | hu
            · exact (shrink h).trans ((show localMass lo h = R.weight μ h from ite_eq_left hl) ▸
                le_add_of_nonneg_right (nn up h))
            · exact (shrink h).trans ((show localMass up h = R.weight μ h from ite_eq_left hu) ▸
                le_add_of_nonneg_left (nn lo h))
        · exact add_nonneg (nn lo h) (nn up h)
      _ = (∑ h, localMass lo h) + ∑ h, localMass up h := Finset.sum_add_distrib
      _ ≤ 2*b := (add_le_add (bound lo) (bound up)).trans_eq (two_mul b).symm
  · have clear : Clear B i := fun I hi h => covered ⟨I,hi,h⟩
    have bnn := (Finset.sum_nonneg (fun h _ => nn i h)).trans (bound i)
    refine (le_trans (Finset.sum_le_sum (g := localMass i) ?_) (bound i)).trans (by linarith)
    intro h _
    split_ifs with touches
    · obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp touches
      have zi : z = i := by
        apply Finset.mem_singleton.mp
        rw [← atom_of_clear clear, ← ez]
        exact mem_atom B z
      subst z
      simpa only [localMass, ite_eq_left hz] using shrink h
    · exact nn i h

theorem contractedBound_select_exterior {B : Hulls L} (geometry : CoreGeometry B r)
    (R : Interaction L ι) (intervals : R.Intervals) {μ b : ℝ} (hμ : 0 ≤ μ)
    (bound : R.Bounded μ b) :
    ContractedBound B (R.select (fun h => ¬ Internal B R h)) μ (2*b) := by
  apply contractedBound_of_exterior geometry (Interaction.intervals_select intervals _) hμ
    (Interaction.bounded_select _ bound)
  intro h nz hi
  exact nz (by simp [Interaction.select, show Internal B R h from hi])

/-- The pending interaction consists of the internal labels. Exterior labels
retain their physical supports, and the two totals add exactly to the input. -/
theorem reserve_split (B : Hulls L) (R : Interaction L ι) :
    R.total = (R.select (Internal B R)).total + (R.select (fun h => ¬ Internal B R h)).total ∧
      ∀ h, (R.select (Internal B R)).term h ≠ 0 →
        ∃ I ∈ B, (R.select (Internal B R)).region h ⊆ I := by
  refine ⟨Interaction.select_complement .., ?_⟩
  intro h hn
  by_contra hbad
  exact hn (by simp [Interaction.select, show ¬Internal B R h from hbad])

end ImbrieModel.Multiscale
