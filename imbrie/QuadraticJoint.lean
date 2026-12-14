import imbrie.QuadraticWindow
import imbrie.ScaleJointWindow
import imbrie.CollarGeometry

/-! # A joint rectangle law for the quadratic BCH diagonal -/

open MBL MeasureTheory BoundedMBL.PerturbedRankWindow
open scoped ENNReal

noncomputable section
namespace ImbrieModel.Multiscale.QuadraticJoint

variable {L : ℕ}

private def address (o : ℤ) (i : Fin L) : ℤ := o + (i.val : ℤ)

private theorem address_injective (o : ℤ) : Function.Injective (address o (L := L)) := by
  intro i j h
  apply Fin.ext
  unfold address at h
  exact_mod_cast (add_left_cancel h)

/-- The selected rows are indexed by their distinct spin-flip sites. -/
def pivotSites (o : ℤ) (F : Finset (Fin L)) : Finset ℤ := F.image (address o)

private def pivot (o : ℤ) (F : Finset (Fin L)) (i : F) : pivotSites o F :=
  ⟨address o i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩

private theorem pivot_injective (o : ℤ) (F : Finset (Fin L)) :
    Function.Injective (pivot o F) :=
  fun _ _ h => Subtype.ext (address_injective o (congrArg Subtype.val h))

private theorem pivot_surjective (o : ℤ) (F : Finset (Fin L)) :
    Function.Surjective (pivot o F) := by
  intro j
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp j.property
  exact ⟨⟨i,hi⟩, Subtype.ext eq⟩

private def paired {F : Finset (Fin L)} (s : F → Config L) (i : F) : Config L :=
  flip (s i) i

private theorem sign_abs (b : Fin 2) : |spinSign b| = 1 := by
  unfold spinSign
  split <;> norm_num

private theorem signed_row (o : ℤ) (F : Finset (Fin L)) (s : F → Config L)
    (a : pivotSites o F → ℝ) (i : F) :
    row (JointWindow.rows o s (paired s) (pivotSites o F)) a i =
      spinSign (s i i) * a (pivot o F i) := by
  classical
  have one (j : pivotSites o F) :
      gapRow o (s i) (paired s i) j.val =
        if j = pivot o F i then BoundedMBL.bareGapCoefficient (s i) (paired s i) i else 0 := by
    unfold gapRow
    rw [Finset.sum_eq_single i.val]
    · have eq : o + ((i.val).val : ℤ) = j.val ↔ j = pivot o F i :=
        ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
      simp [eq]
    · intro k _ different
      simp [BoundedMBL.bareGapCoefficient, paired, flip_other (s i) different]
    · simp
  have coeff : (BoundedMBL.bareGapCoefficient (s i) (paired s i) i : ℝ) = spinSign (s i i) := by
    simp only [BoundedMBL.bareGapCoefficient, paired, flip_same]
    generalize s i i = b
    fin_cases b <;> norm_num [spinSign]
  change (∑ j : pivotSites o F, (gapRow o (s i) (paired s i) j.val : ℝ)*a j) = _
  simp_rw [one]
  rw [Finset.sum_eq_single (pivot o F i)]
  · simp [coeff]
  · intro j _ ne
    simp [ne]
  · simp

private theorem signed_rows_surjective (o : ℤ) (F : Finset (Fin L)) (s : F → Config L) :
    Function.Surjective (row (JointWindow.rows o s (paired s) (pivotSites o F))) := by
  intro v
  let e := Equiv.ofBijective (pivot o F) ⟨pivot_injective o F, pivot_surjective o F⟩
  let a (j : pivotSites o F) := let i := e.symm j; v i / spinSign (s i i)
  refine ⟨a, funext fun i => ?_⟩
  rw [signed_row]
  change spinSign (s i i) * (v (e.symm (e i)) / spinSign (s (e.symm (e i)) (e.symm (e i)))) = _
  rw [e.symm_apply_apply]
  exact mul_div_cancel₀ _ (abs_pos.mp (by rw [sign_abs]; norm_num))

/-- Bare gaps of single flips at distinct sites have full rank on every
subfamily, including when the incoming spin labels differ between rows. -/
theorem single_flip_rank (o : ℤ) (F : Finset (Fin L)) (s : F → Config L) :
    BoundedMBL.BareJointGaps.RankFraction
      (fun (i : F) (j : pivotSites o F) => (gapRow o (s i) (flip (s i) i) j.val : ℝ)) 1 := by
  classical
  intro I
  refine ⟨I, Finset.Subset.refl _, ?_, by simp⟩
  intro y
  let full (i : F) := if h : i ∈ I then y ⟨i,h⟩ else 0
  obtain ⟨x,hx⟩ := signed_rows_surjective o F s full
  refine ⟨x, funext fun i => ?_⟩
  simpa only [full, dite_eq_left i.property, row, JointWindow.rows, paired] using congrFun hx i.val

private theorem abs_coord_le (o : ℤ) (F : Finset (Fin L)) (s : F → Config L)
    (a b : pivotSites o F → ℝ) (j : pivotSites o F) :
    |a j - b j| ≤ ‖row (JointWindow.rows o s (paired s) (pivotSites o F)) a -
      row (JointWindow.rows o s (paired s) (pivotSites o F)) b‖ := by
  obtain ⟨i,rfl⟩ := pivot_surjective o F j
  have h := norm_le_pi_norm
    (row (JointWindow.rows o s (paired s) (pivotSites o F)) a -
      row (JointWindow.rows o s (paired s) (pivotSites o F)) b) i
  rwa [Pi.sub_apply, signed_row, signed_row, ← mul_sub, Real.norm_eq_abs, abs_mul, sign_abs, one_mul] at h

/-- Regularity is imposed only on the resampled sites. -/
def regularEvent (ε : ℝ) (o : ℤ) (F : Finset (Fin L)) : Set Disorder :=
  {ω | ∀ i : F, ¬SiteResonant ε ω (address o i.val)}

private theorem regular_measurable (ε : ℝ) (o : ℤ) (F : Finset (Fin L)) :
    MeasurableSet (regularEvent ε o F) := by
  simp only [regularEvent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_site_resonant ε (address o i.val)).compl

private theorem quadratic_measurable (γ ε : ℝ) (o : ℤ) (s : Config L) :
    Measurable fun ω => quadraticEnergy γ ε ω o s := by
  classical
  have me (v : Config L) : Measurable fun ω : Disorder => bareEnergy ω o v := by
    unfold bareEnergy field bond
    fun_prop
  have eq (ω : Disorder) : quadraticEnergy γ ε ω o s = bareEnergy ω o s +
      ∑ j : Fin L, if SiteResonant ε ω (address o j) then 0 else quadraticShift γ ω o s j := by
    simp only [quadraticEnergy, regularSites, address, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : SiteResonant ε ω (address o j) <;> simp [address] at h ⊢ <;> simp [h]
  simp_rw [eq]
  apply (me s).add
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite (measurable_site_resonant ε (address o j)) measurable_const
  unfold quadraticShift transverse
  apply Measurable.div _ ((me s).sub (me (flip s j)))
  fun_prop

private theorem shift_far (γ : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) {i j : Fin L}
    (far : j ∉ ball i 1) :
    quadraticShift γ ω o s j = quadraticShift γ ω o (flip s i) j := by
  have hi : i ∉ ball j 1 := by simpa [ball, and_comm] using far
  have eq : splice (ball j 1) s 0 = splice (ball j 1) (flip s i) 0 := by
    funext k
    by_cases hk : k ∈ ball j 1
    · have ne : k ≠ i := fun h => hi (h ▸ hk)
      simp [splice, hk, flip_other s ne]
    · simp [splice, hk]
  unfold quadraticShift
  rw [← bareEnergy_flip_sub_splice ω o s 0 j,
    ← bareEnergy_flip_sub_splice ω o (flip s i) 0 j, eq]

private theorem shift_fixed (γ : ℝ) (X Y : Disorder) (o : ℤ) (s : Config L) (j : Fin L)
    (spectator : X.2 = Y.2) (field_eq : field X (address o j) = field Y (address o j)) :
    quadraticShift γ X o s j = quadraticShift γ Y o s j := by
  change field X (o + (j.val : ℤ)) = field Y (o + (j.val : ℤ)) at field_eq
  simp only [quadraticShift, bareEnergy_flip_sub, transverse, bond, spectator, field_eq]

private def testEvent (ε : ℝ) (o : ℤ) (F : Finset (Fin L)) : Set Disorder :=
  regularEvent ε o F ∩ {ω | ∀ j : F, |transverse ω (address o j.val)| ≤ 1}

private theorem test_measurable (ε : ℝ) (o : ℤ) (F : Finset (Fin L)) :
    MeasurableSet (testEvent ε o F) := by
  apply (regular_measurable ε o F).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (show Measurable (fun ω : Disorder => |transverse ω (address o j.val)|) by
      unfold transverse
      fun_prop) measurable_const

private theorem regular_sites_match (ε : ℝ) (o : ℤ) (F : Finset (Fin L))
    (X Y : Disorder) (spectator : X.2 = Y.2)
    (fixed : ∀ j : Fin L, j ∉ F → field X (address o j) = field Y (address o j))
    (a : X ∈ regularEvent ε o F) (b : Y ∈ regularEvent ε o F) :
    regularSites L o ε X = regularSites L o ε Y := by
  classical
  ext j
  change j ∈ Finset.univ.filter (fun i : Fin L => ¬SiteResonant ε X (address o i)) ↔
    j ∈ Finset.univ.filter (fun i : Fin L => ¬SiteResonant ε Y (address o i))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : j ∈ F
  · exact iff_of_true (a ⟨j,h⟩) (b ⟨j,h⟩)
  · simp only [SiteResonant, fixed j h, spectator]

/-- Simultaneously varying selected longitudinal fields on regular endpoints
changes a normalized quadratic flip-gap correction by at most three
single-site secant costs, even for adjacent selected sites. -/
theorem correction_secant (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (o : ℤ) (F : Finset (Fin L)) (s : F → Config L)
    (ω : Disorder) (a b : pivotSites o F → ℝ)
    (ha : JointWindow.replacePivots (pivotSites o F) ω a ∈ testEvent ε o F)
    (hb : JointWindow.replacePivots (pivotSites o F) ω b ∈ testEvent ε o F) :
    ‖JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s)
      (JointWindow.replacePivots (pivotSites o F) ω a) -
      JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s)
        (JointWindow.replacePivots (pivotSites o F) ω b)‖ ≤
      (6*(|γ|/ε)^2) * ‖row (JointWindow.rows o s (paired s) (pivotSites o F)) a -
        row (JointWindow.rows o s (paired s) (pivotSites o F)) b‖ := by
  classical
  let X := JointWindow.replacePivots (pivotSites o F) ω a
  let Y := JointWindow.replacePivots (pivotSites o F) ω b
  let M := ‖row (JointWindow.rows o s (paired s) (pivotSites o F)) a -
    row (JointWindow.rows o s (paired s) (pivotSites o F)) b‖
  let q := (|γ|/ε)^2
  have non : 0 ≤ 6*q*M := by positivity
  apply (pi_norm_le_iff_of_nonneg non).mpr
  intro i
  let R := regularSites L o ε X
  let T := R ∩ ball i.val 1
  let D (v : Config L) (j : Fin L) := quadraticShift γ X o v j - quadraticShift γ Y o v j
  let C (j : Fin L) := D (s i) j - D (paired s i) j
  have same : X.2 = Y.2 := rfl
  have fixed (j : Fin L) (hj : j ∉ F) : field X (address o j) = field Y (address o j) := by
    have outside : address o j ∉ pivotSites o F := by
      intro h
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      exact hj (address_injective o eq ▸ hi)
    simp [X, Y, JointWindow.replacePivots, Function.updateFinset, field, outside]
  have regular : regularSites L o ε X = regularSites L o ε Y :=
    regular_sites_match ε o F X Y same fixed ha.1 hb.1
  have each (v : Config L) (j : Fin L) : |D v j| ≤ 2*q*M := by
    by_cases hj : j ∈ F
    · let z : F := ⟨j,hj⟩
      have along : |field X (address o j) - field Y (address o j)| ≤ M := by
        change |field X (address o z.val) - field Y (address o z.val)| ≤ M
        simp only [X, Y, JointWindow.replacePivots, field, Function.updateFinset,
          show address o z.val ∈ pivotSites o F from (pivot o F z).property, dite_true]
        exact abs_coord_le o F s a b (pivot o F z)
      have amplitude : |transverse X (address o j)| ≤ 1 := ha.2 z
      have ratio : |γ*transverse X (address o j)/ε| ≤ |γ|/ε := by
        rw [abs_div, abs_of_pos he, abs_mul]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg γ) amplitude) he.le
      have square : (γ*transverse X (address o j)/ε)^2 ≤ q := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ratio _
      refine (quadraticShift_field_secant γ he X Y o v j (ha.1 z) (hb.1 z) rfl rfl rfl).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left square (by norm_num)) along (abs_nonneg _) (by positivity)
    · have vanish : D v j = 0 := sub_eq_zero.mpr (shift_fixed γ X Y o v j same (fixed j hj))
      rw [vanish, abs_zero]
      positivity
  have diff (j : Fin L) : |C j| ≤ 4*q*M := by
    exact (abs_sub _ _).trans ((add_le_add (each (s i) j) (each (paired s i) j)).trans_eq (by ring))
  have smallSupport (j : Fin L) (hj : j ∈ R) (out : j ∉ T) : C j = 0 := by
    have far : j ∉ ball i.val 1 := fun hit => out (Finset.mem_inter.mpr ⟨hj,hit⟩)
    unfold C D paired
    rw [shift_far γ X o (s i) far, shift_far γ Y o (s i) far, sub_self]
  have sum_eq : (∑ j ∈ T, C j) = ∑ j ∈ R, C j :=
    Finset.sum_subset Finset.inter_subset_left smallSupport
  have card : T.card ≤ 3 := (Finset.card_le_card
    (show T ⊆ ball i.val 1 from Finset.inter_subset_right)).trans (MFI.card_ball_le i.val 1)
  have sum_bound : |∑ j ∈ T, C j| ≤ 12*q*M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ T, 4*q*M := Finset.sum_le_sum fun j _ => diff j
      _ = (T.card : ℝ) * (4*q*M) := by simp [nsmul_eq_mul]
      _ ≤ 3*(4*q*M) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card) (by positivity)
      _ = _ := by ring
  have gap (K : Disorder) :
      (quadraticEnergy γ ε K o (s i) - quadraticEnergy γ ε K o (paired s i)) -
        (bareEnergy K o (s i) - bareEnergy K o (paired s i)) =
      ∑ j ∈ regularSites L o ε K, (quadraticShift γ K o (s i) j - quadraticShift γ K o (paired s i) j) := by
    simp only [quadraticEnergy, Finset.sum_sub_distrib]
    ring
  have identity : (JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s) X -
      JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s) Y) i =
      (∑ j ∈ T, C j)/2 := by
    simp only [Pi.sub_apply, JointWindow.correction, gap, ← regular, ← sub_div, ← Finset.sum_sub_distrib]
    rw [sum_eq]
    apply congrArg (fun y : ℝ => y/2)
    apply Finset.sum_congr rfl
    intro j _
    dsimp [D, C]
    ring
  change ‖(JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s) X -
    JointWindow.correction (fun K => quadraticEnergy γ ε K o) o s (paired s) Y) i‖ ≤ 6*q*M
  rw [identity, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [sum_bound]

/-- The actual finite BCH diagonal has a product-of-widths law on selected
regular pivots, with no separation assumption on the selected sites. -/
theorem law_quadratic_rectangle (P : DisorderLaw) (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (small : 6*(|γ|/ε)^2 < 1) (o : ℤ) (F : Finset (Fin L)) (s : F → Config L)
    (center radius : F → ℝ) (nn : ∀ i, 0 ≤ radius i) :
    law P (regularEvent ε o F ∩ {ω | ∀ i,
      |quadraticEnergy γ ε ω o (s i) - quadraticEnergy γ ε ω o (flip (s i) i) - center i| ≤ radius i}) ≤
    (2*(P.densityBound:ℝ≥0∞)) ^ (pivotSites o F).card *
      ∏ i, ENNReal.ofReal ((radius i/2)/(1-6*(|γ|/ε)^2)) := by
  refine (measure_mono_ae ?_).trans
    (JointWindow.installed_rectangle P (pivotSites o F) o s (paired s) (quadraticEnergy γ ε · o)
      (quadratic_measurable γ ε o) (testEvent ε o F) (test_measurable ε o F)
      center radius nn small (signed_rows_surjective o F s) (correction_secant γ he o F s))
  filter_upwards [ae_transverse_bound P] with ω amp h
  exact ⟨⟨h.1, fun j => amp (address o j.val)⟩, h.2⟩

end ImbrieModel.Multiscale.QuadraticJoint
