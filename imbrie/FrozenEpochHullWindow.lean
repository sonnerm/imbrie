import imbrie.DressedQuadraticReferenceState

/-! # Anchored clear spectral windows for a frozen epoch -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.FrozenEpoch
open FiniteOrder
variable {L : ℕ} {o : ℤ}

/-- The window of width at most `W` beginning at the integer box site `a`. -/
def anchor (L W a : ℕ) : Region L :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < a+W)

theorem anchor_interval (W a : ℕ) :
    ∀ x ∈ anchor L W a, ∀ y ∈ anchor L W a, Finset.Icc x y ⊆ anchor L W a := by
  intro x hx y hy i hi
  have lo := (Finset.mem_Icc.mp hi).1
  have up := (Finset.mem_Icc.mp hi).2
  change x.val ≤ i.val at lo
  change i.val ≤ y.val at up
  simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy ⊢
  omega

theorem anchor_card_le (W a : ℕ) : (anchor L W a).card ≤ W := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range W) (fun i : Fin L => i.val-a) ?_ ?_).trans_eq
    (Finset.card_range W)
  · intro i hi
    simp only [anchor,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    exact Finset.mem_range.mpr (by change i.val-a < W; omega)
  · intro i hi j hj eq
    simp only [anchor,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    change i.val-a = j.val-a at eq
    exact Fin.ext (by omega)

theorem anchor_contains_interval {F : Region L} (live : F.Nonempty)
    (int : ∀ a ∈ F, ∀ b ∈ F, Finset.Icc a b ⊆ F) {W : ℕ} (fit : F.card ≤ W) :
    F ⊆ anchor L W (F.min' live).val := by
  let a := F.min' live
  let b := F.max' live
  have eq : F = Finset.Icc a b := Finset.Subset.antisymm
    (fun i hi => Finset.mem_Icc.mpr ⟨F.min'_le i hi,F.le_max' i hi⟩)
    (int a (F.min'_mem live) b (F.max'_mem live))
  have order : a.val ≤ b.val := F.min'_le b (F.max'_mem live)
  have count : F.card = b.val+1-a.val := by rw [eq,Fin.card_Icc]
  intro i hi
  have left : a.val ≤ i.val := F.min'_le i hi
  have right : i.val ≤ b.val := F.le_max' i hi
  simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and]
  change a.val ≤ i.val ∧ i.val < a.val+W
  omega

/-- Test all eligible changed labels in the enclosing interval at once.
Requiring every changed site off the old reserve makes a pivot selectable
from the pair of labels alone. -/
def clearGapEvent (e : Disorder → Config L → ℝ) (old : Disorder → Region L)
    (F : Region L) (g : ℝ) : Set Disorder :=
  {ω | ∃ s u : Config L, s ≠ u ∧ (∀ j ∉ F, s j = u j) ∧
    (∀ j, s j ≠ u j → j ∉ old ω) ∧ |e ω s-e ω u| ≤ g}


/-- The event is measurable when the reference energies and old-mask
membership are measurable. -/
theorem measurable_clearGapEvent (e : Disorder → Config L → ℝ)
    (old : Disorder → Region L) (F : Region L) (g : ℝ)
    (me : ∀ s, Measurable fun ω => e ω s)
    (mo : ∀ i, MeasurableSet {ω | i ∈ old ω}) :
    MeasurableSet (clearGapEvent e old F g) := by
  unfold clearGapEvent
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro u
  by_cases h : s ≠ u ∧ (∀ j ∉ F, s j = u j)
  · have eq : {ω | s ≠ u ∧ (∀ j ∉ F, s j = u j) ∧
        (∀ j, s j ≠ u j → j ∉ old ω) ∧ |e ω s-e ω u| ≤ g} =
        (⋂ i : Fin L, {ω | s i ≠ u i → i ∉ old ω}) ∩ {ω | |e ω s-e ω u| ≤ g} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
      exact ⟨fun ha => ⟨ha.2.2.1,ha.2.2.2⟩,fun ha => ⟨h.1,h.2,ha.1,ha.2⟩⟩
    rw [eq]
    apply MeasurableSet.inter _ (measurableSet_le ((me s).sub (me u)).abs measurable_const)
    apply MeasurableSet.iInter
    intro i
    by_cases ne : s i = u i
    · simp [ne]
    · have eq : {ω | s i ≠ u i → i ∉ old ω} = {ω | i ∈ old ω}ᶜ := by ext ω; simp [ne]
      rw [eq]
      exact (mo i).compl
  · simp only [← and_assoc,h,false_and,Set.ofPred_false]
    exact MeasurableSet.empty

/-- The union count is exactly four to the padded spin-window cardinality.
No factor for the number of possible pivots enters the price. -/
theorem law_clearGapEvent (P : DisorderLaw) (ref : InstalledReference o L)
    (slope : ref.slope ≤ 1) (clear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (old : Disorder → Region L) (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ old ω → Clear (ref.paid ω) i)
    (F : Region L) (g : ℝ) : law P (clearGapEvent ref.energy old F g) ≤
      (4:ℝ≥0∞)^(pad ref.collar F).card * ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal g) := by
  let H := pad ref.collar F
  have sub : F ⊆ H := fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩
  let Bits := H → Fin 2
  let extend (s : Bits) (i : Fin L) : Fin 2 := if h : i ∈ H then s ⟨i,h⟩ else 0
  let Event (q : Bits × Bits) := {ω | extend q.1 ≠ extend q.2 ∧
    (∀ i ∉ F, extend q.1 i = extend q.2 i) ∧
    (∀ i, extend q.1 i ≠ extend q.2 i → i ∉ old ω) ∧
    |ref.energy ω (extend q.1)-ref.energy ω (extend q.2)| ≤ g}
  have cover : clearGapEvent ref.energy old F g ⊆ ⋃ q, Event q := by
    rintro ω ⟨s,u,ne,agree,free,gap⟩
    let q : Bits × Bits := (fun i => s i,fun i => u i)
    have hs (i : Fin L) (h : i ∈ H) : extend q.1 i = s i := by simp [extend,q,h]
    have hu (i : Fin L) (h : i ∈ H) : extend q.2 i = u i := by simp [extend,q,h]
    refine Set.mem_iUnion.mpr ⟨q,?_,?_,?_,?_⟩
    · intro same
      apply ne
      funext i
      by_cases h : i ∈ F
      · simpa only [hs i (sub h),hu i (sub h)] using congrFun same i
      · exact agree i h
    · intro i out
      by_cases h : i ∈ H <;> simp [extend,q,h,agree i out]
    · intro i hit
      by_cases h : i ∈ H
      · exact free i (by simpa only [hs i h,hu i h] using hit)
      · exact (hit (by simp [extend,h])).elim
    · have sp (v : Config L) : extend (fun i => v i) = splice H v 0 := by
        funext i
        by_cases hi : i ∈ H <;> simp [extend,splice,hi]
      change |ref.energy ω (extend (fun i => s i))-ref.energy ω (extend (fun i => u i))| ≤ g
      rw [sp,sp,← ref.local_gaps ω F s u agree 0]
      exact gap
  let p := (2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal g
  have each (q : Bits × Bits) : law P (Event q) ≤ p := by
    by_cases ne : extend q.1 = extend q.2
    · simp [Event,ne]
    · obtain ⟨i,hit⟩ := Function.ne_iff.mp ne
      refine (measure_mono_ae (t := {ω | Clear (ref.paid ω) i ∧
        |ref.energy ω (extend q.1) - ref.energy ω (extend q.2)| ≤ g}) ?_).trans ?_
      · filter_upwards [offOld] with ω h mem
        exact ⟨h i (mem.2.2.1 i hit),mem.2.2.2⟩
      · simpa only [sub_zero] using ref.response.law_clear_window slope P ref.measurable_energy
          (extend q.1) (extend q.2) i hit (clear i) 0 g
  refine ((measure_mono cover).trans (measure_iUnion_fintype_le ..)).trans
    ((Finset.sum_le_sum fun q _ => each q).trans_eq ?_)
  have count : Fintype.card (Bits × Bits) = 4^H.card := by simp [Bits,← mul_pow]
  rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end ImbrieModel.Multiscale.FrozenEpoch
