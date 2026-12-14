import imbrie.FullVolumeInverse
import imbrie.ext.bounded_mbl.ConjugationWindow
import imbrie.ext.bounded_mbl.WeightTransport

/-! # Weighted support estimates for the local inverse series -/

noncomputable section

open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeInverse

open InstalledCollarGenerator

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Total weighted mass of a finite family based at a fixed flip support. -/
abbrev weightedMass (A : Interaction L ι) (μ : ℝ) : ℝ := A.totalMass μ

theorem weightedMass_nonneg (A : Interaction L ι) (μ : ℝ) : 0 ≤ weightedMass A μ :=
  A.totalMass_nonneg μ

theorem weightedMass_bracket_le (A : Interaction L ι) (B : Interaction L κ)
    {μ : ℝ} (μ0 : 0 ≤ μ) :
    weightedMass (A.bracket B) μ ≤ 2*weightedMass A μ*weightedMass B μ := by
  unfold weightedMass Interaction.totalMass
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, 2*A.weight μ i*B.weight μ j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [mul_assoc] using Interaction.bracket_weight_le A B μ0 i j
    _ = ∑ i, (2*A.weight μ i)*(∑ j, B.weight μ j) := by simp_rw [Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem weightedMass_nested_le (A : Interaction L ι) (B : Interaction L κ)
    {μ : ℝ} (μ0 : 0 ≤ μ) (n : ℕ) :
    weightedMass (A.nested B n) μ ≤ (2*weightedMass A μ)^n*weightedMass B μ := by
  induction n with
  | zero =>
    change weightedMass B μ ≤ _
    simp
  | succ n ih =>
    change weightedMass (A.bracket (A.nested B n)) μ ≤ _
    rw [pow_succ',mul_assoc]
    exact (weightedMass_bracket_le A (A.nested B n) μ0).trans
      (mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num) (weightedMass_nonneg A μ)))

theorem weightedMass_signed (A : Interaction L ι) (μ : ℝ) (n : ℕ) :
    weightedMass (A.scaled ((-1:ℝ)^n)) μ = weightedMass A μ := by
  unfold weightedMass Interaction.totalMass Interaction.weight
  apply Finset.sum_congr rfl
  intro j _
  simp [Interaction.scaled,norm_smul]

theorem degree_mass_le (far : Interaction L ι) {F B : Region L} (near : Config L → ℝ)
    {X : Op L} (support : MFI.SupportedOn B X) (flips : FlipsIn F X)
    {μ g : ℝ} (μ0 : 0 ≤ μ) (hg : 0 < g) (sep : Separated (frozenEnergy B near) F g) (n : ℕ) :
    weightedMass (degree far B near X support n) μ ≤
      (Real.exp (μ*B.card)*(2/g)*‖X‖)*(2*(2/g)*weightedMass far μ)^n := by
  rw [degree,weightedMass_signed]
  refine (weightedMass_nested_le far (seed B near X support (n+1)) μ0 n).trans ?_
  have norm := inversePower_bound flips hg sep (n+1)
  have seedMass : weightedMass (seed B near X support (n+1)) μ ≤
      Real.exp (μ*B.card)*((2/g)^(n+1)*‖X‖) := by
    simpa [weightedMass,Interaction.totalMass,seed,Interaction.weight] using mul_le_mul_of_nonneg_left norm
      (Real.exp_pos (μ*B.card)).le
  calc
    _ ≤ (2*weightedMass far μ)^n*(Real.exp (μ*B.card)*((2/g)^(n+1)*‖X‖)) :=
      mul_le_mul_of_nonneg_left seedMass (by positivity [weightedMass_nonneg far μ])
    _ = _ := by
      rw [pow_succ,show 2*(2/g)*weightedMass far μ = (2*weightedMass far μ)*(2/g) by ring,
        mul_pow (2*weightedMass far μ) (2/g)]
      ring

omit [Fintype ι] [Fintype κ] in
private theorem nested_base_subset (far : Interaction L ι) (V : Interaction L κ) (B : Region L)
    (base : ∀ j, B ⊆ V.region j) (n : ℕ) (j : Interaction.Word ι κ n) :
    B ⊆ (far.nested V n).region j := by
  induction n with
  | zero => exact base j
  | succ n ih =>
    rcases j with ⟨i,j⟩
    exact (ih j).trans Finset.subset_union_right

omit [Fintype ι] [Fintype κ] in
private theorem nested_live_subset (far : Interaction L ι) (V : Interaction L κ) (W : Region L)
    (farFit : ∀ j, far.term j ≠ 0 → far.region j ⊆ W)
    (baseFit : ∀ j, V.term j ≠ 0 → V.region j ⊆ W)
    (n : ℕ) (j : Interaction.Word ι κ n) (live : (far.nested V n).term j ≠ 0) :
    (far.nested V n).region j ⊆ W := by
  induction n with
  | zero => exact baseFit j live
  | succ n ih =>
    rcases j with ⟨i,j⟩
    change far.term i*(far.nested V n).term j-(far.nested V n).term j*far.term i ≠ 0 at live
    change far.region i ∪ (far.nested V n).region j ⊆ W
    exact Finset.union_subset (farFit i (fun z => live (by simp [z])))
      (ih j (fun z => live (by simp [z])))

omit [Fintype ι] in
theorem degree_base_subset (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (X : Op L) (support : MFI.SupportedOn B X) (n : ℕ) (j : Interaction.Word ι PUnit n) :
    B ⊆ (degree far B near X support n).region j :=
  nested_base_subset far _ B (fun _ => le_rfl) n j

omit [Fintype ι] in
theorem degree_live_subset (far : Interaction L ι) {B W : Region L} (fit : B ⊆ W)
    (farFit : ∀ j, far.term j ≠ 0 → far.region j ⊆ W)
    (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X)
    (n : ℕ) (j : Interaction.Word ι PUnit n) (live : (degree far B near X support n).term j ≠ 0) :
    (degree far B near X support n).region j ⊆ W :=
  nested_live_subset far _ W farFit (fun _ _ => fit) n j
    (fun z => live (by simp [degree,Interaction.scaled,z]))

omit [Fintype ι] in
theorem degree_intervals (far : Interaction L ι) (farInt : far.Intervals)
    {B : Region L} (baseInt : ∀ i ∈ B, ∀ j ∈ B, Finset.Icc i j ⊆ B)
    (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X) (n : ℕ) :
    (degree far B near X support n).Intervals := by
  intro j live
  exact Interaction.nested_intervals farInt (fun _ _ => baseInt) n j
    (fun zero => live (by simp [degree,Interaction.scaled,zero]))

theorem bank_live_witness (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (X : Op L) (support : MFI.SupportedOn B X) {S : Region L}
    (live : (bank far B near X support).term S ≠ 0) :
    ∃ (n : ℕ) (j : Interaction.Word ι PUnit n), (degree far B near X support n).region j = S ∧
      (degree far B near X support n).term j ≠ 0 := by
  by_contra! no
  apply live
  have all (n : ℕ) : (degree far B near X support n).piece S = 0 := by
    unfold Interaction.piece
    exact Finset.sum_eq_zero fun j _ => by
      split_ifs with eq
      · exact no n j eq
      · rfl
  change (∑' n, (degree far B near X support n).piece S) = 0
  simp [all]

theorem bank_support_geometry (far : Interaction L ι) {B W : Region L} (fit : B ⊆ W)
    (farFit : ∀ j, far.term j ≠ 0 → far.region j ⊆ W)
    (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X) {S : Region L}
    (live : (bank far B near X support).term S ≠ 0) : B ⊆ S ∧ S ⊆ W := by
  obtain ⟨n,j,rfl,nz⟩ := bank_live_witness far B near X support live
  exact ⟨degree_base_subset far B near X support n j,degree_live_subset far fit farFit near X support n j nz⟩

theorem bank_intervals (far : Interaction L ι) (farInt : far.Intervals)
    {B : Region L} (baseInt : ∀ i ∈ B, ∀ j ∈ B, Finset.Icc i j ⊆ B)
    (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X) :
    (bank far B near X support).Intervals := by
  intro S nz
  obtain ⟨n,j,rfl,live⟩ := bank_live_witness far B near X support nz
  exact degree_intervals far farInt baseInt near X support n j live

private theorem interaction_eq {A B : Interaction L (Region L)}
    (sameRegion : A.region = B.region) (sameTerms : A.term = B.term) : A = B := by
  cases A
  cases B
  congr

/-- Regroup the convergent inverse series and recover its absolute weighted
mass from any one pivot of its common near collar. -/
theorem bank_hasSum (far : Interaction L ι) {F B : Region L} (pivot : B.Nonempty)
    (near : Config L → ℝ) {X : Op L} (support : MFI.SupportedOn B X) (flips : FlipsIn F X)
    {μ g : ℝ} (μ0 : 0 ≤ μ) (hg : 0 < g) (sep : Separated (frozenEnergy B near) F g)
    (small : 2*(2/g)*weightedMass far μ < 1) :
    let V := bank far B near X support
    let q := 2*(2/g)*weightedMass far μ
    HasSum (fun n => (degree far B near X support n).total) V.total ∧
      weightedMass V μ ≤ Real.exp (μ*B.card)*(2/g)*‖X‖/(1-q) ∧
      ∀ S, HasSum (fun n => (degree far B near X support n).piece S) (V.term S) := by
  intro V q
  let Q := degree far B near X support
  let C := Real.exp (μ*B.card)*(2/g)*‖X‖
  have q0 : 0 ≤ q := by dsimp [q]; positivity [weightedMass_nonneg far μ]
  have geo := (hasSum_geometric_of_lt_one q0 small).mul_left C
  have each (i : Fin L) (n : ℕ) : (Q n).siteMass μ i ≤ C*q^n := by
    apply le_trans _ (degree_mass_le far near support flips μ0 hg sep n)
    unfold Interaction.siteMass weightedMass Interaction.totalMass
    exact Finset.sum_le_sum fun j _ => by
      split_ifs <;> first | exact le_rfl | exact (Q n).weight_nonneg μ j
  have sums (i : Fin L) : Summable (fun n => (Q n).siteMass μ i) := by
    apply Summable.of_nonneg_of_le _ (each i) geo.summable
    intro n
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact (Q n).weight_nonneg μ j | rfl
  have total (i : Fin L) : (∑' n, (Q n).siteMass μ i) ≤ C/(1-q) := by
    rw [div_eq_mul_inv,← geo.tsum_eq]
    exact (sums i).tsum_le_tsum (each i) geo.summable
  have empty (n : ℕ) (j : Interaction.Word ι PUnit n) (zero : (Q n).region j = ∅) : (Q n).term j = 0 := by
    obtain ⟨i,hi⟩ := pivot
    have impossible : i ∈ (Q n).region j := degree_base_subset far B near X support n j hi
    rw [zero] at impossible
    exact (Finset.notMem_empty i impossible).elim
  obtain ⟨R,ser,bd,reg,term⟩ := Interaction.resum_local Q μ0 empty (fun i => ⟨sums i,total i⟩)
  have isV : R = V := interaction_eq (funext reg) (funext fun S => (term S).tsum_eq.symm)
  subst R
  refine ⟨ser,?_,term⟩
  obtain ⟨i,hi⟩ := pivot
  apply le_trans _ (bd i)
  unfold weightedMass Interaction.totalMass
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : V.term S = 0
  · simp [Interaction.weight,hz]
  · have touch : i ∈ V.region S := by
      obtain ⟨n,j,eq,_⟩ := bank_live_witness far B near X support hz
      change i ∈ S
      rw [← eq]
      exact degree_base_subset far B near X support n j hi
    simp [touch]

theorem far_gap_le (far : Interaction L ι) (diag : far.RealDiagonal)
    {μ : ℝ} (μ0 : 0 ≤ μ) (s u : Config L) :
    |far.energy s-far.energy u| ≤ 2*weightedMass far μ := by
  have norm : ‖far.total‖ ≤ weightedMass far μ := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans_eq rfl
  have ene (v : Config L) : |far.energy v| ≤ weightedMass far μ := by
    have h := (entry_le_norm far.total v v).trans norm
    rwa [diag.total_eq,Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [abs_sub (far.energy s) (far.energy u),ene s,ene u]

/-- The weighted regrouping represents the exact full inverse when the two
gaps agree on the source flip sectors. -/
theorem bank_exact (far : Interaction L ι) (diag : far.RealDiagonal)
    {F B : Region L} (pivot : B.Nonempty) (near full : Config L → ℝ) {X : Op L}
    (support : MFI.SupportedOn B X) (flips : FlipsIn F X)
    {μ g : ℝ} (μ0 : 0 ≤ μ) (hg : 0 < g) (sep : Separated (frozenEnergy B near) F g)
    (small : 2*(2/g)*weightedMass far μ < 1)
    (gaps : ∀ s u, (∀ i ∉ F, s i = u i) →
      full s-full u =
        (frozenEnergy B near s+far.energy s)-(frozenEnergy B near u+far.energy u)) :
    let V := bank far B near X support
    V.total = swGenerator full X ∧
      weightedMass V μ ≤ Real.exp (μ*B.card)*(2/g)*‖X‖/(1-2*(2/g)*weightedMass far μ) := by
  intro V
  obtain ⟨series,mass,_⟩ := bank_hasSum far pivot near support flips μ0 hg sep small
  have farSmall : 2*weightedMass far μ < g := by
    have h : 4*weightedMass far μ/g < 1 := by
      convert small using 1
      ring
    have h := (div_lt_iff₀ hg).mp h
    linarith only [h,weightedMass_nonneg far μ]
  have eq := total_eq_of_hasSum far diag near support flips hg sep
    (fun s u _ => (far_gap_le far diag μ0 s u).trans_lt farSmall) series
  refine ⟨eq.trans ?_,mass⟩
  ext s u
  by_cases same : ∀ i ∉ F, s i = u i
  · simp only [swGenerator,Matrix.of_apply,gaps s u same]
  · push Not at same
    obtain ⟨i,hi,ne⟩ := same
    simp [swGenerator,flips s u ⟨i,hi,ne⟩]

end ImbrieModel.Multiscale.FullVolumeInverse
