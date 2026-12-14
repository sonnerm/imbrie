import imbrie.ScaleJointWindow
import imbrie.ext.bounded_mbl.JointPrefixWindow
import imbrie.ext.bounded_mbl.DressedWindowMoment
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.MeanValue

/-! # Laminar tree subtraction and the column-budget Jacobian bound

Formalization of A Thm 38.1 and Ex. 38.2 (Fable §§15.2, 49.2):
1. `treeMatrix_det_eq_one`, `treeMatrix_bare_diagonal`, `treeMatrix_hereditary_colSum_le`:
   subtracting maximal retained children in an injective laminar family has determinant `1`,
   reduces the leading pivot sum to `2 s_v h_{x_v}` under the private-pivot condition (P),
   and counts each path step at most once per diagonal increment under hereditary snapshots (H).
2. `volume_window_le_of_column_budget`, `law_column_budget_rectangle`,
   `law_tree_moment_of_hereditary_rectangles`: a `C¹` global map whose tree-subtracted
   correction has column derivative sum at most `η < 2` (condition (V)) is globally
   injective with Jacobian determinant at least `(2 - η)^m`, satisfies the rectangle window
   bound, and yields finite joint `p`-moments `(0 < p < 1)` independent of nesting depth.
3. `nonhereditaryGaps_not_injective`: A Ex. 38.2, showing that dropping (H) makes the map
   non-injective with nontrivial kernel even as per-field path variation tends to `0`.
-/

noncomputable section
open MeasureTheory Matrix Set OrderDual
open BoundedMBL.DressedWindowMoment
open scoped ENNReal BigOperators

namespace ImbrieModel.GraphTreeJacobian

section LaminarAlgebra

variable {ι Step : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Step]

/-- `w` is a maximal proper retained descendant of `v` in the step-interval family `J`. -/
def IsMaxChild (J : ι → Finset Step) (w v : ι) : Prop :=
  J w ⊂ J v ∧ ¬∃ u : ι, J w ⊂ J u ∧ J u ⊂ J v

instance (J : ι → Finset Step) : DecidableRel (IsMaxChild J) := by
  intro w v
  unfold IsMaxChild
  infer_instance

/-- Unit-triangular tree subtraction matrix `G_v = F_v - ∑_{w maximal child of v} F_w`. -/
def treeMatrix (J : ι → Finset Step) : Matrix ι ι ℝ :=
  fun v w => if v = w then 1 else if IsMaxChild J w v then -1 else 0

/-- Ordering blocks by descending interval cardinality shows `det (treeMatrix J) = 1`. -/
theorem treeMatrix_det_eq_one (J : ι → Finset Step) : (treeMatrix J).det = 1 := by
  let b : ι → OrderDual ℕ := fun v => toDual (J v).card
  have hbt : BlockTriangular (treeMatrix J) b := by
    intro v w hlt
    have hcard : (J v).card < (J w).card := hlt
    have hne : v ≠ w := fun e => Nat.ne_of_lt hcard (congrArg (fun u => (J u).card) e)
    have hnot : ¬IsMaxChild J w v := fun hm =>
      not_lt_of_ge (Finset.card_lt_card hm.1).le hcard
    simp [treeMatrix, hne, hnot]
  rw [hbt.det]
  apply Finset.prod_eq_one
  intro a _
  have block_one : (treeMatrix J).toSquareBlock b a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hsame : (J i).card = (J j).card := by
      have : b i = b j := hi.trans hj.symm
      exact OrderDual.ofDual_inj.mp this
    by_cases heq : i = j
    · subst heq
      simp [Matrix.toSquareBlock_def, treeMatrix]
    · have hnot : ¬IsMaxChild J j i := fun hm =>
        Nat.ne_of_lt (Finset.card_lt_card hm.1) hsame.symm
      have hsub_ne : (⟨i, hi⟩ : {x // b x = a}) ≠ ⟨j, hj⟩ := fun e =>
        heq (congrArg Subtype.val e)
      simp [Matrix.toSquareBlock_def, treeMatrix, heq, hnot, hsub_ne]
  rw [block_one, det_one]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Step] in
/-- Two distinct maximal children of `v` in an injective laminar family are disjoint. -/
private theorem disjoint_of_isMaxChild {J : ι → Finset Step}
    (hlaminar : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (hinj : Function.Injective J) {v w1 w2 : ι}
    (h1 : IsMaxChild J w1 v) (h2 : IsMaxChild J w2 v) (hne : w1 ≠ w2) :
    Disjoint (J w1) (J w2) := by
  rcases hlaminar w1 w2 with hdisj | hsub12 | hsub21
  · exact hdisj
  · exfalso
    have hss : J w1 ⊂ J w2 := ssubset_of_subset_of_ne hsub12 (fun e => hne (hinj e))
    exact h1.2 ⟨w2, hss, h2.1⟩
  · exfalso
    have hss : J w2 ⊂ J w1 := ssubset_of_subset_of_ne hsub21 (fun e => hne (hinj e).symm)
    exact h2.2 ⟨w1, hss, h1.1⟩

/-- Property (P): if each `v` has a private pivot `piv v ∈ J v` absent from all proper
descendants, tree subtraction diagonalizes the leading pivot sum. -/
theorem treeMatrix_bare_diagonal {J : ι → Finset Step}
    (hlaminar : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (hinj : Function.Injective J)
    (piv : ι → Step) (hpiv_mem : ∀ v, piv v ∈ J v)
    (hpiv_priv : ∀ v w, J w ⊂ J v → piv v ∉ J w)
    (val : ι → ℝ) (v : ι) :
    (treeMatrix J *ᵥ fun w => ∑ u : ι, if piv u ∈ J w then val u else 0) v = val v := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have term_eq (u : ι) :
      (∑ w : ι, treeMatrix J v w * (if piv u ∈ J w then val u else 0)) =
        if u = v then val v else 0 := by
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single u]
      · simp [treeMatrix, hpiv_mem u]
      · intro w _ hne
        by_cases hmc : IsMaxChild J w u
        · have hnot : piv u ∉ J w := hpiv_priv u w hmc.1
          simp [treeMatrix, Ne.symm hne, hmc, hnot]
        · simp [treeMatrix, Ne.symm hne, hmc]
      · simp
    · rw [ite_eq_right huv]
      by_cases hmem : piv u ∈ J v
      · have hss_uv : J u ⊂ J v := by
          rcases hlaminar u v with hdisj | hsub | hsup
          · exact (Finset.disjoint_left.mp hdisj (hpiv_mem u) hmem).elim
          · exact ssubset_of_subset_of_ne hsub (fun e => huv (hinj e))
          · exfalso
            have hss_vu : J v ⊂ J u := ssubset_of_subset_of_ne hsup (fun e => huv (hinj e).symm)
            exact hpiv_priv u v hss_vu hmem
        let C := Finset.univ.filter fun w : ι => J u ⊆ J w ∧ J w ⊂ J v
        have hC_ne : C.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hss_uv⟩⟩
        obtain ⟨w0, hw0_mem, hw0_max⟩ := Finset.exists_max_image C (fun w => (J w).card) hC_ne
        obtain ⟨_, hsub_uw0, hss_w0v⟩ := Finset.mem_filter.mp hw0_mem
        have hmc_w0 : IsMaxChild J w0 v := by
          refine ⟨hss_w0v, ?_⟩
          rintro ⟨z, hss1, hss2⟩
          have hz_mem : z ∈ C := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hsub_uw0.trans hss1.1, hss2⟩
          exact not_lt_of_ge (hw0_max z hz_mem) (Finset.card_lt_card hss1)
        have hpiv_w0 : piv u ∈ J w0 := hsub_uw0 (hpiv_mem u)
        have hv_ne_w0 : v ≠ w0 := fun e => hss_w0v.2 (e ▸ Subset.rfl)
        have pair_sub : ({v, w0} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset pair_sub]
        · rw [Finset.sum_pair hv_ne_w0]
          simp [treeMatrix, hv_ne_w0, hmc_w0, hmem, hpiv_w0]
        · intro w _ hw_out
          have hne1 : w ≠ v := fun e => hw_out (by simp [e])
          have hne2 : w ≠ w0 := fun e => hw_out (by simp [e])
          by_cases hmc : IsMaxChild J w v
          · have hnot : piv u ∉ J w := fun hpw =>
              Finset.disjoint_left.mp (disjoint_of_isMaxChild hlaminar hinj hmc hmc_w0 hne2)
                hpw hpiv_w0
            simp [treeMatrix, Ne.symm hne1, hmc, hnot]
          · simp [treeMatrix, Ne.symm hne1, hmc]
      · apply Finset.sum_eq_zero
        intro w _
        by_cases hwv : v = w
        · subst hwv; simp [treeMatrix, hmem]
        · by_cases hmc : IsMaxChild J w v
          · have hnot : piv u ∉ J w := fun hpw => hmem (hmc.1.1 hpw)
            simp [treeMatrix, hwv, hmc, hnot]
          · simp [treeMatrix, hwv, hmc]
  simp_rw [term_eq]
  simp

/-- Property (H): for an ancestor-closed active vertex predicate (`J w ⊂ J v → active w → active v`),
a single step `j : Step` contributes `d` to at most one row of `treeMatrix J *ᵥ Δ`. -/
theorem treeMatrix_hereditary_single_step_le {J : ι → Finset Step}
    (hlaminar : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (hinj : Function.Injective J)
    (active : ι → Prop) [DecidablePred active]
    (hhered : ∀ w v, J w ⊂ J v → active w → active v)
    (j : Step) (d : ℝ) :
    (∑ v : ι, |(treeMatrix J *ᵥ fun w => if active w ∧ j ∈ J w then d else 0) v|) ≤ |d| := by
  let Δ (w : ι) : ℝ := if active w ∧ j ∈ J w then d else 0
  let S := Finset.univ.filter fun v : ι => active v ∧ j ∈ J v
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hzero (w : ι) : Δ w = 0 := by
      have : w ∉ S := hS_empty ▸ Finset.notMem_empty w
      have hna : ¬(active w ∧ j ∈ J w) := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ite_eq_right hna
    have hvec : Δ = 0 := funext hzero
    change ∑ v : ι, |(treeMatrix J *ᵥ Δ) v| ≤ |d|
    rw [hvec, mulVec_zero]
    simp [abs_nonneg d]
  · obtain ⟨vmin, hvmin_mem, hvmin_min⟩ := Finset.exists_min_image S (fun v => (J v).card) hS_ne
    have hvmin_pair : active vmin ∧ j ∈ J vmin := (Finset.mem_filter.mp hvmin_mem).2
    have row_val (v : ι) : (treeMatrix J *ᵥ Δ) v = if v = vmin then d else 0 := by
      simp only [mulVec, dotProduct]
      by_cases hvv : v = vmin
      · subst hvv
        rw [Finset.sum_eq_single v]
        · have hΔv : Δ v = d := ite_eq_left hvmin_pair
          simp [treeMatrix, hΔv]
        · intro w _ hne
          by_cases hmc : IsMaxChild J w v
          · have hnot : ¬(active w ∧ j ∈ J w) := by
              intro hw
              have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
              exact not_lt_of_ge (hvmin_min w hwS) (Finset.card_lt_card hmc.1)
            have hΔw : Δ w = 0 := ite_eq_right hnot
            simp [treeMatrix, Ne.symm hne, hmc, hΔw]
          · simp [treeMatrix, Ne.symm hne, hmc]
        · simp
      · rw [ite_eq_right hvv]
        by_cases hvS : v ∈ S
        · have hv_pair : active v ∧ j ∈ J v := (Finset.mem_filter.mp hvS).2
          have hss_min : J vmin ⊂ J v := by
            rcases hlaminar vmin v with hdisj | hsub | hsup
            · exact (Finset.disjoint_left.mp hdisj hvmin_pair.2 hv_pair.2).elim
            · exact ssubset_of_subset_of_ne hsub (fun e => hvv (hinj e).symm)
            · exfalso
              have hss_vmin : J v ⊂ J vmin := ssubset_of_subset_of_ne hsup (fun e => hvv (hinj e))
              exact not_lt_of_ge (hvmin_min v hvS) (Finset.card_lt_card hss_vmin)
          let C := S.filter fun w => J w ⊂ J v
          have hC_ne : C.Nonempty := ⟨vmin, Finset.mem_filter.mpr ⟨hvmin_mem, hss_min⟩⟩
          obtain ⟨w0, hw0_mem, hw0_max⟩ := Finset.exists_max_image C (fun w => (J w).card) hC_ne
          obtain ⟨hw0_S, hss_w0v⟩ := Finset.mem_filter.mp hw0_mem
          have hw0_pair : active w0 ∧ j ∈ J w0 := (Finset.mem_filter.mp hw0_S).2
          have hmc_w0 : IsMaxChild J w0 v := by
            refine ⟨hss_w0v, ?_⟩
            rintro ⟨z, hss1, hss2⟩
            have hact_z : active z := hhered w0 z hss1 hw0_pair.1
            have hj_z : j ∈ J z := hss1.1 hw0_pair.2
            have hzC : z ∈ C := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact_z, hj_z⟩, hss2⟩
            exact not_lt_of_ge (hw0_max z hzC) (Finset.card_lt_card hss1)
          have hv_ne_w0 : v ≠ w0 := fun e => hss_w0v.2 (e ▸ Subset.rfl)
          rw [← Finset.sum_subset (Finset.subset_univ ({v, w0} : Finset ι))]
          · rw [Finset.sum_pair hv_ne_w0]
            have hΔv : Δ v = d := ite_eq_left hv_pair
            have hΔw0 : Δ w0 = d := ite_eq_left hw0_pair
            simp [treeMatrix, hv_ne_w0, hmc_w0, hΔv, hΔw0]
          · intro w _ hw_out
            have hne1 : w ≠ v := fun e => hw_out (by simp [e])
            have hne2 : w ≠ w0 := fun e => hw_out (by simp [e])
            by_cases hmc : IsMaxChild J w v
            · have hnot : ¬(active w ∧ j ∈ J w) := fun hw =>
                Finset.disjoint_left.mp (disjoint_of_isMaxChild hlaminar hinj hmc hmc_w0 hne2)
                  hw.2 hw0_pair.2
              have hΔw : Δ w = 0 := ite_eq_right hnot
              simp [treeMatrix, Ne.symm hne1, hmc, hΔw]
            · simp [treeMatrix, Ne.symm hne1, hmc]
        · apply Finset.sum_eq_zero
          intro w _
          by_cases hwv : v = w
          · subst hwv
            have hna : ¬(active v ∧ j ∈ J v) := fun h => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hΔv : Δ v = 0 := ite_eq_right hna
            simp [treeMatrix, hΔv]
          · by_cases hmc : IsMaxChild J w v
            · have hna : ¬(active w ∧ j ∈ J w) := fun hw =>
                hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hhered w v hmc.1 hw.1, hmc.1.1 hw.2⟩)
              have hΔw : Δ w = 0 := ite_eq_right hna
              simp [treeMatrix, hwv, hmc, hΔw]
            · simp [treeMatrix, hwv, hmc]
    change ∑ v : ι, |(treeMatrix J *ᵥ Δ) v| ≤ |d|
    simp_rw [row_val]
    rw [Finset.sum_eq_single vmin]
    · simp
    · intro v _ hne; simp [hne]
    · simp

/-- Summing `treeMatrix_hereditary_single_step_le` over increments `a ∈ incs` and path
steps `j ∈ steps` derives the column budget from the path-variation sum. -/
theorem treeMatrix_hereditary_colSum_le {Inc : Type*} [DecidableEq Inc] {J : ι → Finset Step}
    (hlaminar : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (hinj : Function.Injective J)
    (incs : Finset Inc) (steps : Finset Step)
    (cover : ∀ v, J v ⊆ steps)
    (U : ι → Finset Inc) (U_sub : ∀ v, U v ⊆ incs)
    (hhered : ∀ w v, J w ⊂ J v → U w ⊆ U v)
    (d : Inc → Step → ℝ) :
    (∑ v : ι, |(treeMatrix J *ᵥ fun w => ∑ a ∈ U w, ∑ j ∈ J w, d a j) v|) ≤
      ∑ a ∈ incs, ∑ j ∈ steps, |d a j| := by
  have rewrite_vec : (fun w => ∑ a ∈ U w, ∑ j ∈ J w, d a j) =
      ∑ a ∈ incs, ∑ j ∈ steps, fun w : ι => if (a ∈ U w) ∧ j ∈ J w then d a j else 0 := by
    funext w
    simp only [Finset.sum_apply]
    have h1 : (∑ a ∈ incs, ∑ j ∈ steps, if a ∈ U w ∧ j ∈ J w then d a j else 0) =
        ∑ a ∈ U w, ∑ j ∈ steps, if a ∈ U w ∧ j ∈ J w then d a j else 0 := by
      symm
      apply Finset.sum_subset (U_sub w)
      intro a _ ha
      apply Finset.sum_eq_zero
      intro j _
      simp [ha]
    rw [h1]
    apply Finset.sum_congr rfl
    intro a ha
    have h2 : (∑ j ∈ J w, if a ∈ U w ∧ j ∈ J w then d a j else 0) =
        ∑ j ∈ steps, if a ∈ U w ∧ j ∈ J w then d a j else 0 := by
      apply Finset.sum_subset (cover w)
      intro j _ hj
      simp [hj]
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j hj
    simp [ha, hj]
  rw [rewrite_vec]
  calc
    (∑ v : ι, |(treeMatrix J *ᵥ ∑ a ∈ incs, ∑ j ∈ steps,
        fun w : ι => if a ∈ U w ∧ j ∈ J w then d a j else 0) v|) =
        ∑ v : ι, |∑ a ∈ incs, ∑ j ∈ steps,
          (treeMatrix J *ᵥ fun w : ι => if a ∈ U w ∧ j ∈ J w then d a j else 0) v| := by
      congr 1
      ext v
      congr 1
      simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ ≤ ∑ v : ι, ∑ a ∈ incs, ∑ j ∈ steps,
        |(treeMatrix J *ᵥ fun w : ι => if a ∈ U w ∧ j ∈ J w then d a j else 0) v| := by
      apply Finset.sum_le_sum
      intro v _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ a ∈ incs, ∑ j ∈ steps, ∑ v : ι,
        |(treeMatrix J *ᵥ fun w : ι => if a ∈ U w ∧ j ∈ J w then d a j else 0) v| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ ≤ ∑ a ∈ incs, ∑ j ∈ steps, |d a j| := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro j _
      exact treeMatrix_hereditary_single_step_le hlaminar hinj (fun w => a ∈ U w)
        (fun w v hss hw => hhered w v hss hw) j (d a j)

end LaminarAlgebra

section NonlinearJacobian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global `ℓ¹` contraction and injectivity under a column-sum derivative budget `η < 2`
after applying a matrix `T`. -/
theorem l1_contraction_of_column_budget (T : Matrix ι ι ℝ)
    (F R : (ι → ℝ) → (ι → ℝ))
    (R' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ)))
    (sign : ι → ℝ) (hsign : ∀ v, |sign v| = 1)
    (hTF : ∀ x, T *ᵥ F x = fun v => 2 * sign v * x v + R x v)
    (hR' : ∀ x, HasFDerivAt R (R' x) x)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hcol : ∀ x k, ∑ v : ι, |R' x (Pi.single k 1) v| ≤ η)
    (x y : ι → ℝ) :
    (2 - η) * ∑ k : ι, |x k - y k| ≤ ∑ v : ι, |(T *ᵥ F x) v - (T *ᵥ F y) v| := by
  let _ := hη0
  let eps (v : ι) : ℝ := if 0 ≤ R x v - R y v then 1 else -1
  have heps_abs (v : ι) : |eps v| = 1 := by
    dsimp [eps]
    split <;> norm_num
  have heps_mul (v : ι) : eps v * (R x v - R y v) = |R x v - R y v| := by
    dsimp [eps]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let g (t : ℝ) : ι → ℝ := y + t • (x - y)
  let φ (t : ℝ) : ℝ := ∑ v : ι, eps v * R (g t) v
  let φ' (t : ℝ) : ℝ := ∑ v : ι, eps v * R' (g t) (x - y) v
  have hg_deriv (t : ℝ) : HasDerivAt g (x - y) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    dsimp [φ, φ']
    apply HasDerivAt.fun_sum
    intro v _
    let pv : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj v
    have hRv : HasDerivAt (fun s => R (g s) v) (R' (g t) (x - y) v) t :=
      (pv.hasFDerivAt.comp (g t) (hR' (g t))).comp_hasDerivAt t (hg_deriv t)
    exact hRv.const_mul (eps v)
  have hφ'_bound (t : ℝ) : ‖φ' t‖ ≤ η * ∑ k : ι, |x k - y k| := by
    rw [Real.norm_eq_abs]
    have decomp : x - y = ∑ k : ι, (x k - y k) • Pi.single k (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have expand : φ' t = ∑ k : ι, (x k - y k) *
        ∑ v : ι, eps v * R' (g t) (Pi.single k 1) v := by
      dsimp [φ']
      have lin (v : ι) : R' (g t) (x - y) v =
          ∑ k : ι, (x k - y k) * R' (g t) (Pi.single k 1) v := by
        conv_lhs => rw [decomp]
        rw [map_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [lin, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [expand]
    calc
      |∑ k : ι, (x k - y k) * ∑ v : ι, eps v * R' (g t) (Pi.single k 1) v| ≤
          ∑ k : ι, |(x k - y k) * ∑ v : ι, eps v * R' (g t) (Pi.single k 1) v| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : ι, |x k - y k| * η := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          |∑ v : ι, eps v * R' (g t) (Pi.single k 1) v| ≤
              ∑ v : ι, |eps v * R' (g t) (Pi.single k 1) v| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ v : ι, |R' (g t) (Pi.single k 1) v| := by
            apply Finset.sum_congr rfl
            intro v _
            rw [abs_mul, heps_abs, one_mul]
          _ ≤ η := hcol (g t) k
      _ = η * ∑ k : ι, |x k - y k| := by
        rw [← Finset.sum_mul, mul_comm]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hφ_deriv t).hasDerivWithinAt) (fun t _ => hφ'_bound t)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = y := by simp [g]
  have hg1 : g 1 = x := by simp [g]
  have hdiff : φ 1 - φ 0 = ∑ v : ι, |R x v - R y v| := by
    dsimp [φ]
    rw [hg1, hg0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← mul_sub, heps_mul]
  have hR_l1 : ∑ v : ι, |R x v - R y v| ≤ η * ∑ k : ι, |x k - y k| := by
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hmvt
    simpa using hmvt
  have hlead : ∑ v : ι, |2 * sign v * (x v - y v)| = 2 * ∑ v : ι, |x v - y v| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsign v, mul_one]
  have htri : 2 * ∑ v : ι, |x v - y v| ≤
      (∑ v : ι, |(T *ᵥ F x) v - (T *ᵥ F y) v|) + ∑ v : ι, |R x v - R y v| := by
    rw [← hlead, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hTFx := congrFun (hTF x) v
    have hTFy := congrFun (hTF y) v
    have heq : 2 * sign v * (x v - y v) = ((T *ᵥ F x) v - (T *ᵥ F y) v) - (R x v - R y v) := by
      rw [hTFx, hTFy]
      ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- Global injectivity of `F` when `η < 2`. -/
theorem injective_of_column_budget (T : Matrix ι ι ℝ)
    (F R : (ι → ℝ) → (ι → ℝ))
    (R' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ)))
    (sign : ι → ℝ) (hsign : ∀ v, |sign v| = 1)
    (hTF : ∀ x, T *ᵥ F x = fun v => 2 * sign v * x v + R x v)
    (hR' : ∀ x, HasFDerivAt R (R' x) x)
    {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η < 2)
    (hcol : ∀ x k, ∑ v : ι, |R' x (Pi.single k 1) v| ≤ η) :
    Function.Injective F := by
  intro x y hxy
  have h := l1_contraction_of_column_budget T F R R' sign hsign hTF hR' hη0 hcol x y
  simp only [hxy, sub_self, abs_zero, Finset.sum_const_zero] at h
  have hsum_nn : 0 ≤ ∑ k : ι, |x k - y k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum_zero : ∑ k : ι, |x k - y k| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h (by linarith)) hsum_nn
  funext k
  have hk0 : |x k - y k| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum_zero k (Finset.mem_univ k)
  exact sub_eq_zero.mp (abs_eq_zero.mp hk0)

/-- Lebesgue volume bound of A Thm 38.1 on `(ι → ℝ)` for any unimodular `T` (`|T.det| = 1`). -/
theorem volume_window_le_of_column_budget (T : Matrix ι ι ℝ) (hdet : |T.det| = 1)
    (F R : (ι → ℝ) → (ι → ℝ))
    (R' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ)))
    (sign : ι → ℝ) (hsign : ∀ v, |sign v| = 1)
    (hTF : ∀ x, T *ᵥ F x = fun v => 2 * sign v * x v + R x v)
    (hR' : ∀ x, HasFDerivAt R (R' x) x)
    {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η < 2)
    (hcol : ∀ x k, ∑ v : ι, |R' x (Pi.single k 1) v| ≤ η)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B)
    (c r : ι → ℝ) (hr : ∀ v, 0 ≤ r v) :
    volume {x ∈ B | ∀ v, |F x v - c v| ≤ r v} ≤
      ∏ v : ι, ENNReal.ofReal (2 * r v / (2 - η)) := by
  have hunit : IsUnit T.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (hdet.trans_ne one_ne_zero))
  let G (x : ι → ℝ) (v : ι) : ℝ := 2 * sign v * x v + R x v
  have hFG (x : ι → ℝ) : F x = T⁻¹ *ᵥ G x := by
    have := congrArg (T⁻¹ *ᵥ ·) (hTF x)
    simpa [G, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using this
  let L0 : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun v => (2 * sign v) • ContinuousLinearMap.proj v
  let G' (x : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) := L0 + R' x
  have hG' (x : ι → ℝ) : HasFDerivAt G (G' x) x := L0.hasFDerivAt.add (hR' x)
  let TinvL : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.toLin' T⁻¹).toContinuousLinearMap
  let F' (x : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) := TinvL.comp (G' x)
  have hF' (x : ι → ℝ) : HasFDerivAt F (F' x) x := by
    rw [funext hFG]
    exact TinvL.hasFDerivAt.comp x (hG' x)
  have hF_diff : Differentiable ℝ F := fun x => (hF' x).differentiableAt
  have hF_cont : Continuous F := hF_diff.continuous
  have hF_inj : Function.Injective F :=
    injective_of_column_budget T F R R' sign hsign hTF hR' hη0 hη2 hcol
  have hdet_Tinv : |T⁻¹.det| = 1 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hdet, inv_one]
  have hdet_lower (x : ι → ℝ) : (2 - η) ^ Fintype.card ι ≤ |(F' x).det| := by
    let M : Matrix ι ι ℝ := LinearMap.toMatrix' (G' x).toLinearMap
    have hmargin (k : ι) : (2 - η) + ∑ j ∈ Finset.univ.erase k, |M j k| ≤ |M k k| := by
      have hM_apply (j : ι) : M j k = 2 * sign j * Pi.single (M := fun _ : ι => ℝ) k (1 : ℝ) j +
          R' x (Pi.single k 1) j := by
        simp [M, LinearMap.toMatrix'_apply, G', L0]
      have hdiag : 2 - |R' x (Pi.single k 1) k| ≤ |M k k| := by
        rw [hM_apply k, Pi.single_eq_same, mul_one]
        have h2 : |2 * sign k| = 2 := by rw [abs_mul, hsign k]; norm_num
        have := abs_sub (2 * sign k + R' x (Pi.single k 1) k) (R' x (Pi.single k 1) k)
        rw [add_sub_cancel_right, h2] at this
        linarith
      have hoff : ∑ j ∈ Finset.univ.erase k, |M j k| =
          ∑ j ∈ Finset.univ.erase k, |R' x (Pi.single k 1) j| := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ k := Finset.ne_of_mem_erase hj
        rw [hM_apply j, Pi.single_eq_of_ne hne, mul_zero, zero_add]
      have htot := hcol x k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      rw [hoff]
      linarith
    have hM_det := BoundedMBL.det_lower_of_column_margin M (by linarith) hmargin
    rw [LinearMap.det_toMatrix'] at hM_det
    have hF_det : |(F' x).det| = |(G' x).toLinearMap.det| := by
      change |(TinvL.toLinearMap.comp (G' x).toLinearMap).det| = _
      rw [LinearMap.det_comp, abs_mul, show TinvL.toLinearMap = Matrix.toLin' T⁻¹ from rfl,
        LinearMap.det_toLin', hdet_Tinv, one_mul]
    rwa [hF_det]
  let S : Set (ι → ℝ) := B ∩ ⋂ v : ι, {x : ι → ℝ | |F x v - c v| ≤ r v}
  have hS_eq : {x ∈ B | ∀ v, |F x v - c v| ≤ r v} = S := by
    ext x; simp [S]
  rw [hS_eq]
  have hS_meas : MeasurableSet S := hB.inter (MeasurableSet.iInter fun v =>
    measurableSet_le ((((continuous_apply v).comp hF_cont).sub continuous_const).abs.measurable)
      measurable_const)
  have himg_sub : F '' S ⊆ Icc (c - r) (c + r) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxv (v : ι) : |F x v - c v| ≤ r v := (mem_iInter.mp hx.2) v
    refine ⟨fun v => ?_, fun v => ?_⟩
    · change c v - r v ≤ F x v
      linarith [(abs_le.mp (hxv v)).1]
    · change F x v ≤ c v + r v
      linarith [(abs_le.mp (hxv v)).2]
  have hjac := lintegral_abs_det_fderiv_le_addHaar_image (μ := (volume : Measure (ι → ℝ)))
    hS_meas (fun x _ => (hF' x).hasFDerivWithinAt) hF_inj.injOn
  let gpow : ℝ := (2 - η) ^ Fintype.card ι
  have hgpow_pos : 0 < gpow := pow_pos (by linarith) _
  have hconst_le : ENNReal.ofReal gpow * volume S ≤ volume (Icc (c - r) (c + r)) := by
    calc
      ENNReal.ofReal gpow * volume S =
          ∫⁻ _ in S, ENNReal.ofReal gpow ∂volume := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ x in S, ENNReal.ofReal |(F' x).det| ∂volume :=
        setLIntegral_mono' hS_meas fun x _ => ENNReal.ofReal_le_ofReal (hdet_lower x)
      _ ≤ volume (F '' S) := hjac
      _ ≤ volume (Icc (c - r) (c + r)) := measure_mono himg_sub
  have hbox : volume (Icc (c - r) (c + r)) = ∏ v : ι, ENNReal.ofReal (2 * r v) := by
    rw [Real.volume_Icc_pi]
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    simp [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hbox] at hconst_le
  have hne0 : ENNReal.ofReal gpow ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hgpow_pos
  have hnetop : ENNReal.ofReal gpow ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : volume S ≤ (∏ v : ι, ENNReal.ofReal (2 * r v)) / ENNReal.ofReal gpow := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
    exact hconst_le
  have hprod_eq : ∏ v : ι, ENNReal.ofReal (2 * r v) ≤
      (∏ v : ι, ENNReal.ofReal (2 * r v / (2 - η))) * ENNReal.ofReal gpow := by
    apply le_of_eq
    symm
    have hpow_prod : ENNReal.ofReal gpow = ∏ _v : ι, ENNReal.ofReal (2 - η) := by
      dsimp [gpow]
      rw [ENNReal.ofReal_pow (by linarith), Finset.prod_const, Finset.card_univ]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    have h2n : 0 < 2 - η := by linarith
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hr v]) h2n.le),
      div_mul_cancel₀ _ h2n.ne']
  exact hdiv.trans ((ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop)).mpr hprod_eq)

private theorem pi_unif_le_volume {τ : Type*} [Fintype τ] :
    Measure.pi (fun _ : τ => WeakLink.unif) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ • (volume : Measure (τ → ℝ)) := by
  have eq_rest : Measure.pi (fun _ : τ => WeakLink.unif) =
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ •
        (volume : Measure (τ → ℝ)).restrict (Set.univ.pi fun _ => Icc (-1 : ℝ) 1) := by
    apply Measure.pi_eq
    intro s hs
    have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ : τ => Icc (-1 : ℝ) 1) =
        Set.univ.pi fun j => s j ∩ Icc (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]
    rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.pi (to_countable _) fun j _ => hs j),
      hinter, show (volume : Measure (τ → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.pi_pi]
    have hprod : (∏ i : τ, WeakLink.unif (s i)) =
        ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ * ∏ i : τ, volume (s i ∩ Icc (-1) 1) := by
      have each (i : τ) : WeakLink.unif (s i) = (2 : ℝ≥0∞)⁻¹ * volume (s i ∩ Icc (-1) 1) := by
        simp [WeakLink.unif, Measure.smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]
      simp_rw [each]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simpa only [smul_eq_mul] using hprod.symm
  rw [eq_rest]
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self E) _

/-- Disorder-law rectangle bound from fiberwise unimodular column contraction. -/
theorem law_column_budget_rectangle (P : DisorderLaw) (S : Finset ℤ)
    (G : Set Disorder) (mG : MeasurableSet G)
    (T : Disorder → Matrix S S ℝ)
    (F R : Disorder → (S → ℝ) → (S → ℝ))
    (R' : Disorder → (S → ℝ) → ((S → ℝ) →L[ℝ] (S → ℝ)))
    (sign : Disorder → S → ℝ)
    (c r : S → ℝ) (hr : ∀ v, 0 ≤ r v)
    {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η < 2)
    (hdet : ∀ ω, |(T ω).det| = 1)
    (hsign : ∀ ω v, |sign ω v| = 1)
    (hTF : ∀ ω x, T ω *ᵥ F ω x = fun v => 2 * sign ω v * x v + R ω x v)
    (hR' : ∀ ω x, HasFDerivAt (R ω) (R' ω x) x)
    (hcol : ∀ ω x k, ∑ v : S, |R' ω x (Pi.single k 1) v| ≤ η)
    (hwin : ∀ ω x, Multiscale.JointWindow.replacePivots S ω x ∈ G →
      ∀ v, |F ω x v - c v| ≤ r v) :
    law P G ≤ ∏ v : S, ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r v / (2 - η))) := by
  apply Multiscale.JointWindow.law_le_of_fibers P S G mG
  intro ω
  let B := Multiscale.JointWindow.replacePivots S ω ⁻¹' G
  have hjoin_meas : Measurable (Multiscale.JointWindow.replacePivots S ω) := by
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simp only [Function.updateFinset, hj, ↓reduceDIte]; fun_prop
    · simp only [Function.updateFinset, hj, ↓reduceDIte]; fun_prop
  have mB : MeasurableSet B := hjoin_meas mG
  have hsub : B ⊆ {x ∈ B | ∀ v, |F ω x v - c v| ≤ r v} := fun x hx => ⟨hx, hwin ω x hx⟩
  have hvol := volume_window_le_of_column_budget (T ω) (hdet ω) (F ω) (R ω) (R' ω)
    (sign ω) (hsign ω) (hTF ω) (hR' ω) hη0 hη2 (hcol ω) mB c r hr
  have cmp1 := finite_marginals_le_uniform P (fun j : S => (j.val, 0))
  have cmp2 := pi_unif_le_volume (τ := S)
  calc
    (Measure.pi fun j : S => P.marginal (j.val, 0)) B ≤
        (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (Measure.pi fun _ : S => WeakLink.unif) B := by
      simpa [Measure.smul_apply, smul_eq_mul] using cmp1 B
    _ ≤ (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (((2 : ℝ≥0∞)⁻¹) ^ Fintype.card S * volume B) := by
      apply mul_le_mul_right
      simpa [Measure.smul_apply, smul_eq_mul] using cmp2 B
    _ ≤ (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (((2 : ℝ≥0∞)⁻¹) ^ Fintype.card S *
            ∏ v : S, ENNReal.ofReal (2 * r v / (2 - η))) := by
      gcongr
      exact (measure_mono hsub).trans hvol
    _ = (P.densityBound : ℝ≥0∞) ^ Fintype.card S *
          ∏ v : S, ENNReal.ofReal (2 * r v / (2 - η)) := by
      rw [← mul_assoc, mul_pow, mul_assoc (2 ^ Fintype.card S),
        mul_comm ((P.densityBound : ℝ≥0∞) ^ Fintype.card S), ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    _ = ∏ v : S, ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r v / (2 - η))) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ← mul_assoc, mul_comm (P.densityBound : ℝ≥0∞) 2]

/-- Joint inverse-gap fractional moment of A Thm 38.1 from hereditary subset rectangles. -/
theorem law_tree_moment_of_hereditary_rectangles {κ : Type*}
    (P : DisorderLaw) (gaps : κ → Disorder → ℝ)
    (mg : ∀ v, Measurable (gaps v))
    (Kset : Finset κ) (event : Set Disorder)
    {η p : ℝ} (hη2 : η < 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hrect : RectangleBound (law P) gaps event 1
      ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1 / (2 - η))) Kset) :
    (∫⁻ ω in event, ∏ v ∈ Kset, ENNReal.ofReal ((|gaps v ω|⁻¹) ^ p) ∂law P) ≤
      (cost ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1 / (2 - η))) p) ^ Kset.card := by
  let _ := hη2
  simpa only [one_mul] using joint_moment (law P) gaps mg Kset event 1
    ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1 / (2 - η))) hrect hp0 hp1

end NonlinearJacobian

section NonhereditaryCounterexample

/-- Alternating sign `(-1)^j` used in A Ex. 38.2. -/
def altSign (j : ℕ) : ℝ := (-1 : ℝ) ^ j

/-- Non-hereditary gap family of A Ex. 38.2 (`m` steps, `J_i = [0, i]`, one increment
`-(2/m) ∑_j (-1)^j h_j` included only at even zero-based indices `i`, i.e. every other level). -/
def nonhereditaryGaps (m : ℕ) (h : Fin m → ℝ) (i : Fin m) : ℝ :=
  (2 * ∑ j ∈ Finset.Iic i, h j) +
    if Even i.val then -(2 / (m : ℝ)) * ∑ j : Fin m, altSign j.val * h j else 0

/-- Although the single-increment derivative with respect to every field has magnitude
`2 / m → 0`, dropping hereditarity (H) makes `nonhereditaryGaps m` vanish on the nonzero
alternating vector `j ↦ (-1)^j` for every `m ≥ 1`, so it is never injective. -/
theorem nonhereditaryGaps_kernel {m : ℕ} (hm : 1 ≤ m) :
    let s : Fin m → ℝ := fun j => altSign j.val
    s ≠ 0 ∧ nonhereditaryGaps m s = 0 ∧ nonhereditaryGaps m 0 = 0 := by
  intro s
  have hs_ne : s ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hm⟩
    simp [s, altSign] at this
  have hsq : ∑ j : Fin m, altSign j.val * s j = (m : ℝ) := by
    have each (j : Fin m) : altSign j.val * s j = 1 := by
      dsimp [s, altSign]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    simp [each]
  have prefix_alt (k : ℕ) :
      ∑ j ∈ Finset.range (k + 1), altSign j = if Even k then 1 else 0 := by
    induction k with
    | zero => simp [altSign]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd k with hk | hk
      · have hnot : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
        have hodd : altSign (k + 1) = -1 := by
          dsimp [altSign]
          rw [pow_succ, hk.neg_one_pow, one_mul]
        simp [hk, hnot, hodd]
      · have hev : Even (k + 1) := by
          rw [Nat.even_add_one]
          exact Nat.not_even_iff_odd.mpr hk
        have heven : altSign (k + 1) = 1 := by
          dsimp [altSign]
          exact hev.neg_one_pow
        simp [Nat.not_even_iff_odd.mpr hk, hev, heven]
  have hIic_eq (i : Fin m) : ∑ j ∈ Finset.Iic i, s j = if Even i.val then 1 else 0 := by
    rw [← prefix_alt i.val]
    let emb : Fin (i.val + 1) ↪ Fin m :=
      ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt i.isLt⟩,
       by intro a b e; dsimp only at e; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) e)⟩
    have himg : Finset.univ.map emb = Finset.Iic i := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def, emb]
      refine ⟨?_, fun hj => ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, Fin.ext rfl⟩⟩
      rintro ⟨k, rfl⟩
      exact Nat.le_of_lt_succ k.isLt
    rw [← himg, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    rfl
  refine ⟨hs_ne, ?_, ?_⟩
  · funext i
    unfold nonhereditaryGaps
    rw [hIic_eq i, hsq]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    by_cases hev : Even i.val
    · simp [hev]
      field_simp
      ring
    · simp [hev]
  · funext i
    simp [nonhereditaryGaps]

theorem nonhereditaryGaps_not_injective {m : ℕ} (hm : 1 ≤ m) :
    ¬Function.Injective (nonhereditaryGaps m) := by
  obtain ⟨hs_ne, hs0, h00⟩ := nonhereditaryGaps_kernel hm
  intro hinj
  exact hs_ne (hinj (hs0.trans h00.symm))

end NonhereditaryCounterexample

end ImbrieModel.GraphTreeJacobian
