import imbrie.SMMulti
import imbrie.SMRows
import imbrie.SLTypeII

/-! # The Type II price for an abstract family of rows, unconditionally

`price`: coordinates `κ` of a box, independent with densities at most `ρ₀` on `[-1,1]`.
Rows `F · i`, `i : ι`, in groups `grp : ι → G`. In group `j` every row `i` has a nonempty
block `{k | b j k = some i}` of coordinates (its pivot: the dilation parameter of that block;
an ordinary field pivot is a block with one coordinate); blocks of one group are disjoint by
construction, blocks of different groups may coincide. On a measurable set `D` the rows of each
group satisfy incremental weighted row dominance along joint dilations (`SMRows.RowsExpandOn`)
with slopes `g`. Then for any `Z ≤ A ∏ max(1, |F i|⁻¹)` on the part of `D` where no row
vanishes, the law of `D ∩ {T < Z}` is at most

  `(2ρ₀)^|κ| · (A ∏ max(1, d i / g i) / T)^s · ((1 + cost (2/(1-η)) (|G| s))^(1/|G|))^|ι|`,

`d i` the size of the block of row `i`, for every `s > 0` with `|G| s < 1`.
No hypothesis is left open: `SLRows.MultiPolar` is `SMMulti.multiPolar`.
-/

noncomputable section
open MeasureTheory Set Finset
open BoundedMBL.DressedWindowMoment
open scoped ENNReal

namespace ImbrieModel.SMTypeII
open SMRows

variable {κ ι G : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype G] [DecidableEq G]

/-- Size of the block of row `i` in its own group. -/
def dim (grp : ι → G) (b : G → κ → Option ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun k => b (grp i) k = some i).card

omit [Fintype G] in
/-- **Rectangle bounds for every group**, for the rows normalized by slope over block size. -/
theorem rectangles (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (grp : ι → G)
    (b : G → κ → Option ι) (nonempty : ∀ i, ∃ k, b (grp i) k = some i)
    (D : Set (κ → ℝ)) (mD : MeasurableSet D)
    (F : (κ → ℝ) → ι → ℝ) (mF : ∀ i, Measurable fun x => F x i)
    (g w : ι → ℝ) (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ i, 0 < g i) (hw : ∀ i, 0 < w i)
    (hη : η < 1) (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ (univ.filter (grp · = grp v)).erase v, α v k * w k ≤ η * (g v * w v))
    (rows : ∀ j, RowsExpandOn (b j) (univ.filter (grp · = j)) D F g α) (j : G) :
    RectangleBound (Measure.pi fun i => P.marginal (coord i))
      (fun i x => F x i * (dim grp b i : ℝ) / g i) D
      ((2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ) (ENNReal.ofReal (2 / (1 - η)))
      (univ.filter (grp · = j)) := by
  have base := SMRows.rectangle (fun T => SMMulti.multiPolar) P coord (b j)
    (univ.filter (grp · = j))
    (fun v hv => by
      obtain rfl := (mem_filter.1 hv).2
      exact nonempty v)
    D mD F (fun i _ => mF i) g w α (fun v _ => hg v) (fun v _ => hw v) hη
    (fun v _ k _ => hα v k)
    (fun v hv => by
      obtain rfl := (mem_filter.1 hv).2
      exact dom v)
    (rows j)
  intro T hT r
  have same : {x : κ → ℝ | ∀ i ∈ T, |F x i * (dim grp b i : ℝ) / g i| ≤ r i} =
      {x | ∀ i ∈ T, |F x i * ((Finset.univ.filter fun k => b j k = some i).card : ℝ) / g i|
        ≤ r i} := by
    ext x
    refine forall₂_congr fun i hi => ?_
    obtain rfl := (mem_filter.1 (hT hi)).2
    rfl
  rw [same]
  exact base T hT r

omit [DecidableEq κ] in
theorem max_mul_le (c y : ℝ) (hc : 0 ≤ c) :
    max 1 (ENNReal.ofReal (c * y)) ≤ max 1 (ENNReal.ofReal c) * max 1 (ENNReal.ofReal y) := by
  have one : (1 : ℝ≥0∞) ≤ max 1 (ENNReal.ofReal c) * max 1 (ENNReal.ofReal y) :=
    (one_mul (1 : ℝ≥0∞)).symm.le.trans (mul_le_mul' (le_max_left _ _) (le_max_left _ _))
  refine max_le one ?_
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul' (le_max_right _ _) (le_max_right _ _)

/-- **The Type II price.** -/
theorem price (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (grp : ι → G)
    (hG : 0 < Fintype.card G) (b : G → κ → Option ι)
    (nonempty : ∀ i, ∃ k, b (grp i) k = some i)
    (D : Set (κ → ℝ)) (mD : MeasurableSet D)
    (F : (κ → ℝ) → ι → ℝ) (mF : ∀ i, Measurable fun x => F x i)
    (g w : ι → ℝ) (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ i, 0 < g i) (hw : ∀ i, 0 < w i)
    (hη : η < 1) (hα : ∀ v k, 0 ≤ α v k)
    (dom : ∀ v, ∑ k ∈ (univ.filter (grp · = grp v)).erase v, α v k * w k ≤ η * (g v * w v))
    (rows : ∀ j, RowsExpandOn (b j) (univ.filter (grp · = j)) D F g α)
    {s : ℝ} (hs : 0 < s) (hp : Fintype.card G * s < 1)
    (Z : (κ → ℝ) → ℝ≥0∞) (A T : ℝ≥0∞) (hT : T ≠ 0) (hT' : T ≠ ⊤)
    (env : ∀ x ∈ D, (∀ i, F x i ≠ 0) →
      Z x ≤ A * ∏ i, max 1 (ENNReal.ofReal (|F x i|⁻¹))) :
    Measure.pi (fun i => P.marginal (coord i)) (D ∩ {x | T < Z x}) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ *
        ((A * (∏ i, max 1 (ENNReal.ofReal ((dim grp b i : ℝ) / g i))) / T) ^ s *
          ((1 + cost (ENNReal.ofReal (2 / (1 - η))) (Fintype.card G * s)) ^
            ((Fintype.card G : ℝ)⁻¹)) ^ Fintype.card ι) := by
  set μ := Measure.pi fun i => P.marginal (coord i) with hμ
  set B : ℝ≥0∞ := (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ with hB
  set K : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - η)) with hK
  let gn : ι → (κ → ℝ) → ℝ := fun i x => F x i * (dim grp b i : ℝ) / g i
  have rect (j : G) : RectangleBound μ gn D B K (univ.filter (grp · = j)) :=
    rectangles P coord grp b nonempty D mD F mF g w α hg hw hη hα dom rows j
  have dpos (i : ι) : 0 < (dim grp b i : ℝ) := by
    obtain ⟨k, hk⟩ := nonempty i
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, by simp [hk]⟩)
  obtain ⟨j₀⟩ : Nonempty G := Fintype.card_pos_iff.1 hG
  -- the event itself
  have whole : μ D ≤ B := by
    have h := rect j₀ ∅ (Finset.empty_subset _) 0
    simpa using h
  by_cases hB0 : B = 0
  · refine (measure_mono Set.inter_subset_left).trans ?_
    rw [hB0] at whole
    rw [nonpos_iff_eq_zero.1 whole]
    exact zero_le
  have hBtop : B ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top)
  -- rows vanish on a null part of `D`
  have zero (i : ι) : μ (D ∩ {x | F x i = 0}) = 0 := by
    have h := rect (grp i) {i} (by simp) 0
    have sub : D ∩ {x | F x i = 0} ⊆ D ∩ {x | ∀ i' ∈ ({i} : Finset ι), |gn i' x| ≤ (0:ι → ℝ) i'} := by
      rintro x ⟨hD, hx⟩
      refine ⟨hD, fun i' hi' => ?_⟩
      obtain rfl := Finset.mem_singleton.1 hi'
      have hx' : F x i' = 0 := hx
      simp [gn, hx']
    refine nonpos_iff_eq_zero.1 ((measure_mono sub).trans (h.trans ?_))
    simp
  let D' : Set (κ → ℝ) := D ∩ {x | ∀ i, F x i ≠ 0}
  have rect' (j : G) : RectangleBound μ gn D' B K (univ.filter (grp · = j)) :=
    fun U hU r => (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans
      (rect j U hU r)
  have mg (i : ι) : Measurable (gn i) := ((mF i).mul_const _).div_const _
  set A' : ℝ≥0∞ := A * ∏ i, max 1 (ENNReal.ofReal ((dim grp b i : ℝ) / g i)) with hA'
  have env' : ∀ x ∈ D', Z x ≤ A' * ∏ i, max 1 (ENNReal.ofReal (|gn i x|⁻¹)) := by
    rintro x ⟨hD, hx⟩
    refine (env x hD hx).trans ?_
    rw [hA', mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => ?_)
    have e : |F x i|⁻¹ = (dim grp b i : ℝ) / g i * |gn i x|⁻¹ := by
      have h1 := (hg i).ne'
      have h2 := (dpos i).ne'
      have h3 : |F x i| ≠ 0 := abs_ne_zero.2 (hx i)
      simp only [gn, abs_div, abs_mul, abs_of_pos (hg i), abs_of_pos (dpos i)]
      field_simp
    rw [e]
    exact max_mul_le _ _ (div_nonneg (dpos i).le (hg i).le)
  have main := SLTypeII.typeII_price μ gn mg D' grp hG B K hB0 hBtop rect' hs hp Z A' T hT hT'
    env'
  have split : D ∩ {x | T < Z x} ⊆ (D' ∩ {x | T < Z x}) ∪ ⋃ i, (D ∩ {x | F x i = 0}) := by
    rintro x ⟨hD, hx⟩
    by_cases h : ∀ i, F x i ≠ 0
    · exact Or.inl ⟨⟨hD, h⟩, hx⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have hi : F x i = 0 := not_not.1 hi
      exact Or.inr (mem_iUnion.2 ⟨i, hD, hi⟩)
  have nullU : μ (⋃ i, (D ∩ {x | F x i = 0})) = 0 := measure_iUnion_null zero
  refine ((measure_mono split).trans (measure_union_le _ _)).trans ?_
  rw [nullU, add_zero]
  exact main

end ImbrieModel.SMTypeII
