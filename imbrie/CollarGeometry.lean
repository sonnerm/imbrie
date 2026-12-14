import imbrie.FirstCollar
import imbrie.ext.bounded_mbl.ScaleClass

/-! # Maximal first-collar components and their anchored size law -/

open MBL MeasureTheory BoundedMBL.Multiscale
open scoped ENNReal

noncomputable section
namespace ImbrieModel

variable {L : ℕ}

/-- Nonempty contiguous subintervals of a finite marked set. -/
def CollarInterval (M I : Finset (Fin L)) : Prop :=
  I.Nonempty ∧ I ⊆ M ∧ ∀ i ∈ I, ∀ j ∈ I, Finset.Icc i j ⊆ I

/-- The maximal covered intervals are the contiguous components of the mask. -/
def contiguousComponents (M : Finset (Fin L)) : Hulls L :=
  open Classical in
  Finset.univ.filter fun I => CollarInterval M I ∧
    ∀ J, CollarInterval M J → I ⊆ J → J = I

theorem mem_contiguousComponents {M I : Finset (Fin L)} :
    I ∈ contiguousComponents M ↔ CollarInterval M I ∧
      ∀ J, CollarInterval M J → I ⊆ J → J = I := by
  classical
  simp [contiguousComponents]

theorem contiguousComponents_cover {M : Finset (Fin L)} {i : Fin L} (hi : i ∈ M) :
    ∃ I ∈ contiguousComponents M, i ∈ I := by
  classical
  let B := (Finset.univ : Finset (Finset (Fin L))).filter
    (fun I => CollarInterval M I ∧ i ∈ I)
  have ne : B.Nonempty := by
    refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩⟩
    refine ⟨by simp, by simpa, ?_⟩
    intro a ha b hb
    obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    simp
  obtain ⟨I, hI, biggest⟩ := Finset.exists_max_image B Finset.card ne
  obtain ⟨covered, mem⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, mem_contiguousComponents.mpr ⟨covered, ?_⟩, mem⟩
  intro J hJ inc
  have hJB : J ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ, inc mem⟩
  exact (Finset.eq_of_subset_of_card_le inc (biggest J hJB)).symm

private theorem collarInterval_union {M I J : Finset (Fin L)}
    (hI : CollarInterval M I) (hJ : CollarInterval M J) (hit : ¬ Disjoint I J) :
    CollarInterval M (I ∪ J) := by
  obtain ⟨v, vi, vj⟩ := Finset.not_disjoint_iff.mp hit
  refine ⟨⟨v, Finset.mem_union_left _ vi⟩, Finset.union_subset hI.2.1 hJ.2.1, ?_⟩
  intro a ha b hb z hz
  obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hz
  by_cases left : z ≤ v
  · rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union_left _ (hI.2.2 a h v vi (Finset.mem_Icc.mpr ⟨lo, left⟩))
    · exact Finset.mem_union_right _ (hJ.2.2 a h v vj (Finset.mem_Icc.mpr ⟨lo, left⟩))
  · have right := le_of_lt (lt_of_not_ge left)
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_left _ (hI.2.2 v vi b h (Finset.mem_Icc.mpr ⟨right, up⟩))
    · exact Finset.mem_union_right _ (hJ.2.2 v vj b h (Finset.mem_Icc.mpr ⟨right, up⟩))

theorem contiguousComponents_geometry (M : Finset (Fin L)) :
    CoreGeometry (contiguousComponents M) 1 := by
  constructor
  · intro I hi
    exact Finset.card_pos.mpr (mem_contiguousComponents.mp hi).1.1
  · intro I hi
    exact (mem_contiguousComponents.mp hi).1.2.2
  · intro I hi J hj distinct
    by_contra hit
    obtain ⟨ci, mi⟩ := mem_contiguousComponents.mp hi
    obtain ⟨cj, mj⟩ := mem_contiguousComponents.mp hj
    have merged := collarInterval_union ci cj hit
    exact distinct ((mi _ merged Finset.subset_union_left).symm.trans
      (mj _ merged Finset.subset_union_right))

/-- Enlarge the marked in-box sites by radius one, clipping to the box. -/
def firstCollarMask (ε : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Finset (Fin L) :=
  open Classical in
  Finset.univ.filter fun i =>
    ∃ j : Fin L, SiteResonant ε ω (o + (j.val : ℤ)) ∧ i ∈ ball j 1

theorem inFirstCollar_of_mem_mask {ε : ℝ} {o : ℤ} {ω : Disorder} {i : Fin L}
    (mem : i ∈ firstCollarMask ε o L ω) : InFirstCollar ε ω (o + (i.val : ℤ)) := by
  classical
  obtain ⟨j, hit, near⟩ := (Finset.mem_filter.mp mem).2
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at near
  let k : Fin 3 := ⟨j.val+1-i.val, by omega⟩
  have eq : o + (i.val : ℤ) - 1 + (k.val : ℤ) = o + (j.val : ℤ) := by
    change o + (i.val : ℤ) - 1 + ((j.val+1-i.val : ℕ) : ℤ) = _
    omega
  exact ⟨k, eq.symm ▸ hit⟩

def firstCollarComponents (ε : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Hulls L :=
  contiguousComponents (firstCollarMask ε o L ω)

theorem firstCollarComponents_cover_resonant {ε : ℝ} {o : ℤ} {ω : Disorder} {i : Fin L}
    (hit : SiteResonant ε ω (o + (i.val : ℤ))) :
    ∃ I ∈ firstCollarComponents ε o L ω, i ∈ I := by
  classical
  apply contiguousComponents_cover
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hit, by simp [ball]⟩

theorem measurable_site_resonant (ε : ℝ) (x : ℤ) :
    MeasurableSet {ω | SiteResonant ε ω x} := by
  simp only [SiteResonant, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  change MeasurableSet {ω : Disorder |
    |2 * (field ω x + neighborShift x q ω.2)| < ε}
  apply measurableSet_lt _ measurable_const
  unfold field neighborShift
  fun_prop

theorem measurable_firstCollarMask_property (ε : ℝ) (o : ℤ) (L : ℕ)
    (P : Finset (Fin L) → Prop) :
    MeasurableSet {ω | P (firstCollarMask ε o L ω)} := by
  classical
  have entry (i : Fin L) : MeasurableSet {ω | i ∈ firstCollarMask ε o L ω} := by
    simp only [firstCollarMask, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun j =>
      (measurable_site_resonant ε _).inter (MeasurableSet.const _)
  have fiber (F : Finset (Fin L)) :
      MeasurableSet {ω | firstCollarMask ε o L ω = F} := by
    have eq : {ω | firstCollarMask ε o L ω = F} =
        ⋂ i : Fin L, {ω | i ∈ firstCollarMask ε o L ω ↔ i ∈ F} := by
      ext ω
      simp [Finset.ext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ F
    · simpa [hi] using entry i
    · simp only [hi, iff_false]
      exact (entry i).compl
  let good := (Finset.univ : Finset (Finset (Fin L))).filter P
  have eq : {ω | P (firstCollarMask ε o L ω)} =
      ⋃ F ∈ good, {ω | firstCollarMask ε o L ω = F} := by
    ext ω
    simp [good]
  rw [eq]
  exact MeasurableSet.biUnion good.countable_toSet fun F _ => fiber F

theorem measurable_firstCollarComponents_property (ε : ℝ) (o : ℤ) (L : ℕ)
    (P : Hulls L → Prop) :
    MeasurableSet {ω | P (firstCollarComponents ε o L ω)} :=
  measurable_firstCollarMask_property ε o L (P ∘ contiguousComponents)

private theorem collarInterval_span {M I : Finset (Fin L)} (h : CollarInterval M I) :
    ∃ a : ℕ, a + I.card ≤ L ∧
      ∀ j : Fin L, j ∈ I ↔ a ≤ j.val ∧ j.val < a + I.card := by
  let a := I.min' h.1
  let b := I.max' h.1
  have shape : I = Finset.Icc a b :=
    Finset.Subset.antisymm
      (fun j hj => Finset.mem_Icc.mpr ⟨I.min'_le j hj, I.le_max' j hj⟩)
      (h.2.2 a (I.min'_mem h.1) b (I.max'_mem h.1))
  have ab : a.val ≤ b.val := I.min'_le_max' h.1
  have size : a.val + I.card = b.val + 1 := by
    have e := congrArg Finset.card shape
    rw [Fin.card_Icc] at e
    omega
  refine ⟨a.val, by have := b.isLt; omega, fun j => ?_⟩
  rw [size, shape, Finset.mem_Icc]
  change a.val ≤ j.val ∧ j.val ≤ b.val ↔ _
  omega

private def collarRate (P : DisorderLaw) (ε : ℝ) : ℝ≥0∞ :=
  3 * (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε))

private theorem law_one_collar_le (P : DisorderLaw) (ε : ℝ) (x : ℤ) :
    law P {ω | InFirstCollar ε ω x} ≤ collarRate P ε := by
  let E (j : Fin 3) := {ω | SiteResonant ε ω (x - 1 + (j.val : ℤ))}
  have eq : {ω | InFirstCollar ε ω x} = ⋃ j, E j := by
    ext ω
    simp [InFirstCollar, E]
  rw [eq]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, 4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε) :=
      Finset.sum_le_sum fun j _ => by
        simpa [E] using law_sites_resonant_le P {x - 1 + (j.val : ℤ)} ε
    _ = _ := by simp [collarRate, nsmul_eq_mul]

private def collarLength (r : ℕ) : ℕ := if r = 1 then 1 else 3*r

private theorem law_collar_test_le (P : DisorderLaw) (ε : ℝ) (x : ℤ)
    (r : ℕ) (hr : 1 ≤ r) :
    law P {ω | ∀ k : Fin (collarLength r), InFirstCollar ε ω (x + (k.val : ℤ))}
      ≤ collarRate P ε ^ r := by
  by_cases one : r = 1
  · subst r
    have inc : {ω | ∀ k : Fin (collarLength 1), InFirstCollar ε ω (x + (k.val : ℤ))} ⊆
        {ω | InFirstCollar ε ω x} := by
      intro ω h
      simpa using h ⟨0, by simp [collarLength]⟩
    exact (measure_mono inc).trans (by simpa using law_one_collar_le P ε x)
  · have len : collarLength r = 3*r := by simp [collarLength, one]
    rw [len]
    exact law_first_collar_crossing_le P ε x r

private def placements (i r : ℕ) := Finset.Icc (i-2*(3*r+2)) (i+2*(3*r+2))

private theorem placement_bound (i r : ℕ) : (placements i r).card ≤ 12*2^r := by
  have exp : r+1 ≤ 2^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  unfold placements
  rw [Nat.card_Icc]
  omega

/-- Size tail for a first-collar component within its own diameter of the anchor.
The cardinality of each nonempty interval is one plus its diameter. -/
theorem law_first_collar_nearHull_le (P : DisorderLaw) (ε : ℝ) (o : ℤ) (i : Fin L) (m : ℕ)
    (small : 2 * (3 * (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε))) ≤ 2⁻¹) :
    law P {ω | ∃ I ∈ firstCollarComponents ε o L ω, NearHull i I ∧ m ≤ I.card}
      ≤ 24 * (2 * (3 * (4 * ((P.densityBound : ℝ≥0∞) * ENNReal.ofReal ε)))) ^ (max 1 (m/3)) := by
  classical
  let q := collarRate P ε
  let R := max 1 (m/3)
  let test (a r : ℕ) := {ω | ∀ k : Fin (collarLength r),
    InFirstCollar ε ω (o + (a : ℤ) + (k.val : ℤ))}
  let E (k : ℕ) := ⋃ a ∈ placements i.val (R+k), test a (R+k)
  have cover : {ω | ∃ I ∈ firstCollarComponents ε o L ω, NearHull i I ∧ m ≤ I.card}
      ⊆ ⋃ k, E k := by
    rintro ω ⟨I, hI, ⟨j, hj, near⟩, big⟩
    have h := (mem_contiguousComponents.mp hI).1
    obtain ⟨a, fits, span⟩ := collarInterval_span h
    let r := max 1 (I.card/3)
    have hn : 1 ≤ I.card := Finset.card_pos.mpr h.1
    have fits_r : collarLength r ≤ I.card := by
      by_cases hr : r = 1
      · simpa [collarLength, hr] using hn
      · have rr : r = I.card/3 := by dsimp [r] at hr ⊢; omega
        have len : collarLength r = 3*r := by simp [collarLength, hr]
        rw [len, rr]
        omega
    have size : I.card ≤ 3*r+2 := by dsimp [r]; omega
    have sub : R ≤ r := by dsimp [R,r]; omega
    have eq : R+(r-R)=r := by omega
    refine Set.mem_iUnion.mpr ⟨r-R, ?_⟩
    change ω ∈ ⋃ a ∈ placements i.val (R+(r-R)), test a (R+(r-R))
    rw [eq]
    obtain ⟨low, high⟩ := (span j).mp hj
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at near
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro k
    have hL : a+k.val < L := by have := k.isLt; omega
    have mem : (⟨a+k.val,hL⟩ : Fin L) ∈ I := by
      apply (span _).mpr
      change a ≤ a+k.val ∧ a+k.val < a+I.card
      have := k.isLt
      omega
    have marked := inFirstCollar_of_mem_mask (h.2.1 mem)
    push_cast at marked
    simpa only [add_assoc] using marked
  have per (k : ℕ) : law P (E k) ≤ 12 * (2*q)^(R+k) := by
    let r := R+k
    have rpos : 1 ≤ r := by dsimp [r,R]; omega
    refine (measure_biUnion_finset_le ..).trans ?_
    calc
      _ ≤ ∑ _a ∈ placements i.val r, q^r := Finset.sum_le_sum fun a _ =>
        law_collar_test_le P ε _ r rpos
      _ = ((placements i.val r).card : ℝ≥0∞) * q^r := by simp [nsmul_eq_mul]
      _ ≤ (12 * 2^r) * q^r := by
        apply mul_le_mul_left
        exact_mod_cast placement_bound i.val r
      _ = _ := by rw [mul_pow, mul_assoc]
  have hp : 2*q ≤ 2⁻¹ := small
  refine (measure_mono cover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum per).trans ?_))
  calc
    _ ≤ ∑' k : ℕ, (12 * (2*q)^R) * (2⁻¹ : ℝ≥0∞)^k := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [pow_add, ← mul_assoc]
      exact mul_le_mul_right (pow_le_pow_left' hp k) _
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      simp only [q, R, collarRate]
      ring

end ImbrieModel
