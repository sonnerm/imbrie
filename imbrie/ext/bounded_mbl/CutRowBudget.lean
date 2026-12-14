import imbrie.ext.bounded_mbl.JointCutSpectrum
import imbrie.ext.bounded_mbl.FrameProduct
import imbrie.ext.bounded_mbl.SpectralComparison

/-! # Summing transfer widths from the spatial expansion of the hopping -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

private lemma supported_entry_zero {S : Finset (Fin L)} {X : Op L} (hx : MFI.SupportedOn S X)
    {s t : Config L} {i : Fin L} (hi : i ∉ S) (ne : s i ≠ t i) : X s t = 0 := by
  have comm := congrFun (congrFun (hx i hi (pauli 2)).eq s) t
  rw [Anderson.siteOp_pauli_two,diagonal_mul,mul_diagonal] at comm
  have diff : Anderson.zsign (s i) ≠ Anderson.zsign (t i) := by
    generalize s i=a at ne ⊢
    generalize t i=d at ne ⊢
    fin_cases a <;> fin_cases d <;> norm_num [Anderson.zsign] at *
  exact (mul_eq_zero.mp (show (Anderson.zsign (s i)-Anderson.zsign (t i))*X s t=0 by
    rw [sub_mul,comm,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr diff)

theorem card_agree_outside (S : Finset (Fin L)) (s : Config L) (T : Finset (Config L))
    (agree : ∀ t ∈ T, ∀ j ∉ S, s j = t j) : T.card ≤ 2^S.card := by
  let f (t : Config L) (j : S) := t j
  have h := Finset.card_le_card_of_injOn (s := T) (t := Finset.univ) f (by simp [Set.MapsTo])
    (by
      intro p hp q hq he
      funext j
      by_cases hj : j ∈ S
      · exact congrFun he ⟨j,hj⟩
      · exact (agree p hp j hj).symm.trans (agree q hq j hj))
  simpa using h

/-- A term on n spin sites has row sum at most 2^(n/2) times its operator norm. -/
theorem supported_row_sum {S : Finset (Fin L)} {X : Op L} (hx : MFI.SupportedOn S X)
    (s : Config L) : ∑ t, ‖X s t‖ ≤ Real.exp (Real.log 2 / 2 * S.card) * ‖X‖ := by
  let F := Finset.univ.filter fun t : Config L => ∀ j ∉ S, s j = t j
  have card : F.card ≤ 2^S.card := card_agree_outside S s F (fun _ ht => (Finset.mem_filter.mp ht).2)
  have restrict : ∑ t, ‖X s t‖ = ∑ t ∈ F, ‖X s t‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have bad : ¬ ∀ j ∉ S, s j = t j := by simpa [F] using ht
    push Not at bad
    obtain ⟨j,hj,ne⟩ := bad
    simp [supported_entry_zero hx hj ne]
  have sq : ∑ t ∈ F, ‖X s t‖^2 ≤ ‖X‖^2 := by
    apply (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
    simpa only [conjTranspose_apply,norm_star,Matrix.l2_opNorm_conjTranspose] using column_sq_le Xᴴ s
  have root : Real.sqrt F.card ≤ Real.exp (Real.log 2 / 2 * S.card) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [← Real.exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)*(Real.log 2/2*S.card)=(S.card:ℝ)*Real.log 2 by ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact_mod_cast card
  rw [restrict]
  calc
    _ ≤ Real.sqrt F.card * Real.sqrt (∑ t ∈ F, ‖X s t‖^2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt F (fun _ => (1:ℝ)) (fun t => ‖X s t‖)
    _ ≤ _ := mul_le_mul root (by simpa only [Real.sqrt_sq (norm_nonneg X)] using Real.sqrt_le_sqrt sq)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le

/-- Remote changes in a fixed row of an anchored expansion have a total
amplitude decaying at the input exponent minus (log 2)/2. -/
theorem Interaction.ObservableExpansion.far_row {i : Fin L} {μ B : ℝ} {X : Op L}
    (hx : Interaction.ObservableExpansion i μ B X) (room : Real.log 2 / 2 ≤ μ)
    (s : Config L) (T : Finset (Config L)) (r : ℕ)
    (far : ∀ t ∈ T, ∃ j ∉ ball i r, s j ≠ t j) :
    ∑ t ∈ T, ‖X s t‖ ≤ Real.exp (-(μ-Real.log 2/2)*r)*B := by
  obtain ⟨A,eq,ints,root,mass⟩ := hx
  subst X
  calc
    _ ≤ ∑ t ∈ T, ∑ x, ‖A.term x s t‖ := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [Interaction.total,Matrix.sum_apply] using norm_sum_le (Finset.univ) (fun x => A.term x s t)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ x, Real.exp (-(μ-Real.log 2/2)*r)*A.weight μ x := by
      apply Finset.sum_le_sum
      intro x _
      by_cases z : A.term x = 0
      · simp [z,Interaction.weight]
      by_cases inside : A.region x ⊆ ball i r
      · have zero (t) (ht : t ∈ T) : A.term x s t=0 := by
          obtain ⟨j,hj,ne⟩ := far t ht
          exact supported_entry_zero (A.supported x) (fun h => hj (inside h)) ne
        simp only [Finset.sum_congr rfl (fun t ht => congrArg norm (zero t ht)),norm_zero,Finset.sum_const_zero]
        exact mul_nonneg (Real.exp_pos _).le (A.weight_nonneg μ x)
      · have hit := Finset.not_disjoint_iff.mpr ⟨i,root x z,(by simp [ball] : i ∈ ball i 0)⟩
        have long := Interaction.crossing_size (r := 0) (d := r) (ints x z) hit (by simpa using inside)
        exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans
          ((supported_row_sum (A.supported x) s).trans (A.long_weight_le room x long))
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le

/-- An interval-generator product gives the needed expansion for the
actual restored XX+YY hopping, with a length-independent initial mass. -/
theorem frameProduct_cut_expansion {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (a : ℕ → ℝ) (n : ℕ) (J μ : ℝ) (i : Fin L) (hμ : 0 ≤ μ)
    (ints : ∀ j < n, (A j).Intervals) (ha : ∀ j < n, 0 ≤ a j)
    (bounds : ∀ j < n, (A j).Bounded μ (a j))
    (frame : ∀ j < n, (U j : Op L) = NormedSpace.exp (A j).total)
    (skew : ∀ j < n, star (A j).total = -(A j).total)
    (room : 2*∑ j ∈ Finset.range n, a j ≤ μ) :
    Interaction.ObservableExpansion i (μ-2*∑ j ∈ Finset.range n,a j)
      (Real.exp (3*μ)*(2*|J|)) (star (frameProduct U n : Op L)*cutBond J 0 i*(frameProduct U n : Op L)) := by
  have supp := MFI.supportedOn_localize (ball i 1) (cutBond J 0 i)
  rw [localize_cutBond] at supp
  obtain ⟨B,eq,interval,anchor,mass⟩ := frameProduct_expansion A U a n
    (Interaction.observableExpansion_ball i 1 supp μ) ints ha bounds frame skew room
  refine ⟨B,eq,interval,anchor,mass.trans ?_⟩
  have size : ((ball i 1).card : ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le i 1
  have hb : ‖cutBond J 0 i‖ ≤ 2*|J| := by simpa using norm_cutBond_le J 0 i
  apply mul_le_mul _ hb (norm_nonneg _) (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left size hμ])

/-- Test every target in a transferred-charge row at its own first-order
width. On the complement, all tested hopping entries are at most τ times
their exact cut detunings. The spatial cost is uniform in the box length. -/
def SplitBox.rowWindow (b : SplitBox L) (J Δ : ℝ) (A B : CutHistory)
    (leftSites : A.sites = regionFields b.offset b.left)
    (rightSites : B.sites = regionFields b.offset b.leftᶜ)
    (s : Config L) (T : Finset (Config L))
    (transfer : ∀ t ∈ T, blockCharge b.left s ≠ blockCharge b.left t)
    (total : ∀ t ∈ T, blockCharge Finset.univ s = blockCharge Finset.univ t)
    (X : (Fin L → ℝ) → Op L) (mx : ∀ t ∈ T, Measurable fun x => X x s t)
    (i : Fin L) (r : ℕ) (far : ∀ t ∈ T, ∃ j ∉ ball i r, s j ≠ t j)
    (μ M τ : ℝ) (room : Real.log 2/2 ≤ μ) (ht : 0 < τ)
    (expand : ∀ x, Interaction.ObservableExpansion i μ M (X x)) :
    CutHistory.SliceWindow A B :=
  b.transferFamily (ι := T) J Δ A B leftSites rightSites
    (fun _ _ => s) (fun t _ => t.val) (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ _ => 0) (fun t x => ‖X x s t.val‖/τ) (fun _ => measurable_const)
    (fun t => (mx _ t.property).norm.div_const _)
    (fun t => blockCharge b.left s - blockCharge b.left t.val)
    (fun t => sub_ne_zero.mpr (transfer _ t.property)) (fun _ _ => rfl) (fun t _ => total _ t.property)
    (ENNReal.ofReal (Real.exp (-(μ-Real.log 2/2)*r)*M/(2*τ))) (by
      intro x
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∑ t : T, ‖X x s t.val‖/(2*τ) := by
          apply Finset.sum_le_sum
          intro t _
          rw [div_div]
          apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          rw [mul_comm (2:ℝ)]
          exact mul_le_mul_of_nonneg_left (blockCharge_separation b.left (transfer _ t.property)) ht.le
        _ ≤ _ := by
          rw [← Finset.sum_div,Finset.sum_coe_sort T (fun t => ‖X x s t‖)]
          exact div_le_div_of_nonneg_right ((expand x).far_row room s T r far) (by positivity))

/-- Probability form of the row test with both descendant histories. -/
theorem SplitBox.law_remote_transfer (b : SplitBox L) (J Δ : ℝ) (A B : CutHistory)
    (leftSites : A.sites = regionFields b.offset b.left)
    (rightSites : B.sites = regionFields b.offset b.leftᶜ)
    (s : Config L) (T : Finset (Config L))
    (transfer : ∀ t ∈ T, blockCharge b.left s ≠ blockCharge b.left t)
    (total : ∀ t ∈ T, blockCharge Finset.univ s = blockCharge Finset.univ t)
    (X : (Fin L → ℝ) → Op L) (mx : ∀ t ∈ T, Measurable fun x => X x s t)
    (i : Fin L) (r : ℕ) (far : ∀ t ∈ T, ∃ j ∉ ball i r, s j ≠ t j)
    (μ M τ : ℝ) (room : Real.log 2/2 ≤ μ) (ht : 0 < τ)
    (expand : ∀ x, Interaction.ObservableExpansion i μ M (X x)) :
    law ((A.event ∩ B.event) ∩ {ω | ∃ t ∈ T,
      τ * |b.energy J Δ ω s - b.energy J Δ ω t| ≤ ‖X (b.shape ω) s t‖}) ≤
      ENNReal.ofReal (Real.exp (-(μ-Real.log 2/2)*r)*M/τ) * A.budget * B.budget := by
  let w := b.rowWindow J Δ A B leftSites rightSites s T transfer total X mx i r far μ M τ room ht expand
  have event : w.merge.event = (A.event ∩ B.event) ∩ {ω | ∃ t ∈ T,
      τ * |b.energy J Δ ω s - b.energy J Δ ω t| ≤ ‖X (b.shape ω) s t‖} := by
    ext ω
    change (_ ∧ ω ∈ ⋃ t : T, {ν | |b.energy J Δ ν s - b.energy J Δ ν t.val - 0| ≤
      ‖X (b.shape ν) s t.val‖/τ}) ↔ _
    simp only [Set.mem_inter_iff,Set.mem_iUnion,Set.mem_ofPred_eq,sub_zero,le_div_iff₀ ht]
    simp [mul_comm τ]
  have price : 2 * w.cost = ENNReal.ofReal (Real.exp (-(μ-Real.log 2/2)*r)*M/τ) := by
    change 2 * ENNReal.ofReal (_/(2*τ)) = _
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [← event,← price]
  exact (le_max_left _ _).trans w.merge_budget

end BoundedMBL
