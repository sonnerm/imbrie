import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPT1Price

/-! # MEAS (B) · window decomposition and Borel sample clauses

`QP_MEAS_log.md` §3.

* Window decomposition: `Win` (the window of `Meas''`), `sampleSet` (the sample clauses, proved
  Borel in `measurableSet_sampleSet` via `measurable_ofBox_field`/`transverse`/`bond`),
  `testsSet` (birth tests), `prinSet` (principal with `|dL| ≤ t`), and `win_eq`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory ImbrieModel QPRun QPT1Def QPRLT1 QPRLK QPT1Price

namespace QPMeasRun

/-- The window of `Meas''`. -/
def Win (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set (coords e → ℝ) :=
  {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n}

/-- The two sample clauses of `Dr` (no run). -/
def sampleSet (F : RuleFam) (γ : ℝ) (e : CD.Key) (r : RowKey) : Set (coords e → ℝ) :=
  {x | (∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y) ∧
    (∀ y ∈ resBox e, (y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|))}

/-- Run readout 1: the birth tests of `Dr`. -/
def testsSet (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) :
    Set (coords e → ℝ) :=
  {x | BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e}

/-- Run readout 2: a principal of the local run with the key's booking and `|dL| ≤ t`. -/
def prinSet (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') (t : ℝ) : Set (coords e → ℝ) :=
  {x | ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i ∧ |dL F par' γ L e r.1 x i| ≤ t}

theorem measurable_ofBox_field (e : CD.Key) (y : ℤ) :
    Measurable fun x : coords e → ℝ => field (ofBox e x) y := by
  by_cases hy : y ∈ CD.box e
  · simp only [field, ofBox, QPT2Cat.ofSample, hy, dite_true]; exact measurable_pi_apply _
  · simp only [field, ofBox, QPT2Cat.ofSample, hy, dite_false]; exact measurable_const

theorem measurable_ofBox_transverse (e : CD.Key) (y : ℤ) :
    Measurable fun x : coords e → ℝ => transverse (ofBox e x) y := by
  by_cases hy : y ∈ CD.box e
  · simp only [transverse, ofBox, QPT2Cat.ofSample, hy, dite_true]; exact measurable_pi_apply _
  · simp only [transverse, ofBox, QPT2Cat.ofSample, hy, dite_false]; exact measurable_const

theorem measurable_ofBox_bond (e : CD.Key) (y : ℤ) :
    Measurable fun x : coords e → ℝ => bond (ofBox e x) y := by
  by_cases hy : y ∈ CD.box e
  · simp only [bond, ofBox, QPT2Cat.ofSample, hy, dite_true]; exact measurable_pi_apply _
  · simp only [bond, ofBox, QPT2Cat.ofSample, hy, dite_false]; exact measurable_const

/-- **The sample clauses are Borel** (proved). -/
theorem measurableSet_sampleSet (F : RuleFam) (γ : ℝ) (e : CD.Key) (r : RowKey) :
    MeasurableSet (sampleSet F γ e r) := by
  have h1 : MeasurableSet {x : coords e → ℝ | ∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y} := by
    have : {x : coords e → ℝ | ∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y} =
        ⋂ y ∈ (CD.box e : Set ℤ), {x | QPCyl.BlockUnit (ofBox e x) y} := by ext x; simp
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun y _ => ?_
    unfold QPCyl.BlockUnit
    exact ((measurableSet_le (measurable_ofBox_field e y).abs measurable_const).inter
      ((measurableSet_le (measurable_ofBox_transverse e y).abs measurable_const).inter
        (measurableSet_le (measurable_ofBox_bond e y).abs measurable_const)))
  have h2 : MeasurableSet {x : coords e → ℝ | ∀ y ∈ resBox e,
      (y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)} := by
    have : {x : coords e → ℝ | ∀ y ∈ resBox e,
        (y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)} =
        ⋂ y ∈ (resBox e : Set ℤ), {x | y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|} := by
      ext x; simp
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun y _ => ?_
    have hm := measurableSet_le (measurable_const (a := (F.n γ).τ0))
      (measurable_ofBox_transverse e y).abs
    by_cases hy : y ∈ r.2.1
    · simpa [hy] using hm
    · convert hm.compl using 1; ext x; simp [hy]
  exact h1.inter h2

/-- **The window is the sample clauses, the birth tests and the principal clause** (for every
family; `Fr''_eq_dL`). -/
theorem win_eq (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') :
    Win F par' γ L e n r =
      sampleSet F γ e r.1 ∩ testsSet F par' γ L e r.1 ∩ prinSet F par' γ L e n r (tI F γ n) := by
  ext x
  constructor
  · rintro ⟨⟨⟨hs1, hs2, ht⟩, i, hi⟩, hF⟩
    refine ⟨⟨⟨hs1, hs2⟩, ht⟩, i, hi, ?_⟩
    rw [Fr''_eq_dL hi, sub_zero] at hF; exact hF
  · rintro ⟨⟨⟨hs1, hs2⟩, ht⟩, i, hi, hd⟩
    refine ⟨⟨⟨hs1, hs2, ht⟩, i, hi⟩, ?_⟩
    rw [Fr''_eq_dL hi, sub_zero]; exact hd

end QPMeasRun
