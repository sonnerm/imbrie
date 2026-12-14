import imbrie.FrozenEpochHullWindow
import imbrie.LogCubedEpochRates
import imbrie.LogCubedEpochFootprint

/-! # Local certificates and a uniform hull bound for the union of epoch marks -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.FrozenEpoch
open FiniteScaleHull FiniteOrder
variable {L : ℕ} {o : ℤ}

private def extendChunk (o : ℤ) (a r : ℕ) (v : Fin 3 × Fin (2*r+1) → ℝ) : Disorder :=
  let f (c : Fin 3) (j : ℤ) := if h : o+a-r ≤ j ∧ j ≤ o+a+r then
    v (c,⟨(j-(o+a-r)).toNat,by omega⟩) else 0
  (f 0,f 1,f 2)

private theorem extendChunk_measurable (o : ℤ) (a r : ℕ) : Measurable (extendChunk o a r) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    by_cases h : o+(a:ℤ)-r ≤ j ∧ j ≤ o+(a:ℤ)+r <;> simp [h] <;> fun_prop
  · apply Measurable.prodMk
    all_goals
      apply Measurable.of_eval
      intro j
      by_cases h : o+(a:ℤ)-r ≤ j ∧ j ≤ o+(a:ℤ)+r <;> simp [h] <;> fun_prop

private theorem chunk_extendChunk (o : ℤ) (a r : ℕ) (v : Fin 3 × Fin (2*r+1) → ℝ) :
    chunk o a r (extendChunk o a r v) = v := by
  funext ⟨c,j⟩
  have hj := j.isLt
  have lo : o+(a:ℤ) ≤ o+a-r+j.val+r := by omega
  have hi : ¬ o+(a:ℤ)+r < o+a-r+j.val := by omega
  fin_cases c <;> simp [chunk,extendChunk,field,transverse,bond,lo,hi]

theorem chunk_eq_coord {a r : ℕ} {ω ω' : Disorder}
    (eq : chunk o a r ω = chunk o a r ω') {z : ℤ}
    (lo : o+a-r ≤ z) (hi : z ≤ o+a+r) :
    field ω z = field ω' z ∧ transverse ω z = transverse ω' z ∧ bond ω z = bond ω' z := by
  let j : Fin (2*r+1) := ⟨(z-(o+(a:ℤ)-r)).toNat,by omega⟩
  have address : o+(a:ℤ)-r+j.val = z := by dsimp [j]; omega
  exact ⟨by simpa [chunk,address] using congrFun eq (0,j),
    by simpa [chunk,address] using congrFun eq (1,j),
    by simpa [chunk,address] using congrFun eq (2,j)⟩

theorem measurable_chunk (o : ℤ) (a r : ℕ) : Measurable (chunk o a r) := by
  apply Measurable.of_eval
  rintro ⟨c,j⟩
  fin_cases c <;> simpa [chunk,field,transverse,bond] using (by fun_prop : Measurable (fun ω : Disorder => _))

theorem meas_pad (d : ℕ) (M : Disorder → Region L)
    (meas : ∀ j : Fin L, MeasurableSet {ω | j ∈ M ω}) (i : Fin L) :
    MeasurableSet {ω | i ∈ pad d (M ω)} := by
  have eq : {ω | i ∈ pad d (M ω)} = ⋃ j : Fin L, {ω | j ∈ M ω ∧ i ∈ ball j d} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,pad,Finset.mem_biUnion]
  rw [eq]
  apply MeasurableSet.iUnion
  intro j
  by_cases h : i ∈ ball j d
  · simpa only [h,and_true] using meas j
  · simp [h]

theorem law_pad_site (P : DisorderLaw) (d : ℕ) (M : Disorder → Region L)
    (p : ℝ≥0∞) (price : ∀ j : Fin L, law P {ω | j ∈ M ω} ≤ p) (i : Fin L) :
    law P {ω | i ∈ pad d (M ω)} ≤ (2*d+1:ℕ)*p := by
  have eq : {ω | i ∈ pad d (M ω)} = ⋃ j ∈ ball i d, {ω | j ∈ M ω} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,pad,Finset.mem_biUnion]
    constructor
    · rintro ⟨j,hit,near⟩
      exact ⟨j,by simpa [ball,and_comm] using near,hit⟩
    · rintro ⟨j,near,hit⟩
      exact ⟨j,hit,by simpa [ball,and_comm] using near⟩
  rw [eq]
  refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun j _ => price j).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast MFI.card_ball_le i d) _

/-- Given a deterministic radius for the padded mask, reconstruct its local
certificate from the chunk. The actual price is that of the original
padded event, so disjoint chunks can be used for the hull law. -/
theorem law_padded_mask_of_coords (P : DisorderLaw) (o : ℤ) (M : Disorder → Region L)
    (d r : ℕ) (meas : ∀ j, MeasurableSet {ω | j ∈ M ω}) {z : ℝ}
    (cold : LogCubedHullRates.footprintCost r ≤ z) (p : ℝ≥0∞)
    (price : ∀ j : Fin L, law P {ω | j ∈ M ω} ≤ p)
    (padPrice : (2*d+1:ℕ)*p ≤ ENNReal.ofReal (Real.exp (-z)))
    (reads : ∀ (i : Fin L) (ω ω' : Disorder), chunk o i.val r ω = chunk o i.val r ω' →
      (i ∈ pad d (M ω) ↔ i ∈ pad d (M ω')))
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (pad d (M ω)), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  let test (a : ℕ) : Set (Fin 3 × Fin (2*r+1) → ℝ) := if fit : a < L then
    extendChunk o a r ⁻¹' {ω | (⟨a,fit⟩:Fin L) ∈ pad d (M ω)} else ∅
  have mTest (a : ℕ) : MeasurableSet (test a) := by
    unfold test
    split
    · exact (meas_pad d M meas _).preimage (extendChunk_measurable o a r)
    · exact MeasurableSet.empty
  have same (j : Fin L) (ω : Disorder) :
      chunk o j.val r ω ∈ test j.val ↔ j ∈ pad d (M ω) := by
    rw [show test j.val = extendChunk o j.val r ⁻¹' {v | j ∈ pad d (M v)} by
      simp only [test,dite_eq_left j.isLt]]
    exact (reads j ω _ (chunk_extendChunk o j.val r _).symm).symm
  apply LogCubedHullRates.law_local P o _ r test mTest cold _ (fun ω j h => (same j ω).mpr h) i m
  intro a
  by_cases fits : a < L
  · let j : Fin L := ⟨a,fits⟩
    have eq : chunk o a r ⁻¹' test a = {ω | j ∈ pad d (M ω)} := Set.ext (same j)
    rw [eq]
    exact (law_pad_site P d M p price j).trans padPrice
  · simp [test,fits]

/-- The old occupied mask from the bare epoch. -/
def oldMask (w d : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Region L :=
  pad d (FiniteOrderHull.marks w t o L ω)

/-- Fresh marks certify small gaps for all support intervals assigned to
one left endpoint. Old-region intersections are covered by old marks. -/
def newMarks (ref : InstalledReference o L) (old : Disorder → Region L) (W : ℕ) (g : ℝ)
    (ω : Disorder) : Region L :=
  Finset.univ.filter fun j => ω ∈ clearGapEvent ref.energy old (anchor L W j.val) g


def rawMarks (ref : InstalledReference o L) (w d W : ℕ) (t g : ℝ) (ω : Disorder) : Region L :=
  FiniteOrderHull.marks w t o L ω ∪ newMarks ref (oldMask w d t o L) W g ω

/-- One padded mask contains both types of deferred support. -/
def rawPaid (ref : InstalledReference o L) (w d W D : ℕ) (t g : ℝ) (ω : Disorder) : Hulls L :=
  contiguousComponents (pad D (rawMarks ref w d W t g ω))

private theorem meas_old_mark (w : ℕ) (t : ℝ) (o : ℤ) (i : Fin L) :
    MeasurableSet {ω | i ∈ FiniteOrderHull.marks w t o L ω} := by
  have eq : {ω | i ∈ FiniteOrderHull.marks w t o L ω} =
      ⋃ k : Fin (w+1), chunk o i.val (k.val+2) ⁻¹' gapTest (k.val+2) (Real.exp (-t/8)) := by
    ext ω
    simp only [FiniteOrderHull.marks,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,
      Set.mem_iUnion,Set.mem_preimage]
    exact ⟨fun ⟨r,h,hit⟩ => ⟨⟨r,by omega⟩,hit⟩,fun ⟨k,hit⟩ => ⟨k.val,by have := k.isLt; omega,hit⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ => (measurable_gapTest ..).preimage (measurable_chunk ..)

theorem measurable_rawMarks (ref : InstalledReference o L) (w d W : ℕ) (t g : ℝ) (i : Fin L) :
    MeasurableSet {ω | i ∈ rawMarks ref w d W t g ω} := by
  simp only [rawMarks,Finset.mem_union,newMarks,Finset.mem_filter,Finset.mem_univ,true_and,Set.ofPred_or]
  exact (meas_old_mark w t o i).union (measurable_clearGapEvent ref.energy (oldMask w d t o L)
    (anchor L W i.val) g ref.measurable_energy (meas_pad d _ (meas_old_mark w t o)))

/-- The deterministic radius of the complete padded certificate. It includes
old tests used to certify that a changed spin is outside the previous reserve. -/
def certificateRadius (w d W D R : ℕ) : ℕ := D+W+max R (d+w+2)

/-- Coordinate agreement on the one enclosing chunk preserves every old or
new mark that can contribute to the padded mask at its center. -/
theorem rawMarks_chunk (ref : InstalledReference o L) (w d W D R : ℕ) (t g : ℝ)
    (reads : ∀ {S : Region L} {ω ω' : Disorder}, LogCubedEpochFootprint.Agree o R S ω ω' →
      ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
      ref.energy ω s-ref.energy ω u = ref.energy ω' s-ref.energy ω' u)
    (i : Fin L) (ω ω' : Disorder)
    (eq : chunk o i.val (certificateRadius w d W D R) ω =
      chunk o i.val (certificateRadius w d W D R) ω') :
    i ∈ pad D (rawMarks ref w d W t g ω) ↔ i ∈ pad D (rawMarks ref w d W t g ω') := by
  have oldSize : d+w+2 ≤ max R (d+w+2) := le_max_right ..
  have refSize : R ≤ max R (d+w+2) := le_max_left ..
  have oldEq (a : Fin L) (lo : i.val ≤ a.val+D+W+d) (hi : a.val ≤ i.val+D+W+d) :
      a ∈ FiniteOrderHull.marks w t o L ω ↔ a ∈ FiniteOrderHull.marks w t o L ω' := by
    have same (k : ℕ) (hk : k ≤ w) : chunk o a.val (k+2) ω = chunk o a.val (k+2) ω' := by
      funext ⟨c,u⟩
      have ub := u.isLt
      let z : ℤ := o+a.val-(k+2:ℕ)+u.val
      have coords := chunk_eq_coord eq (z := z)
        (by dsimp [certificateRadius,z]; omega) (by dsimp [certificateRadius,z]; omega)
      fin_cases c
      · exact coords.1
      · exact coords.2.1
      · exact coords.2.2
    simp only [FiniteOrderHull.marks,Finset.mem_filter,Finset.mem_univ,true_and]
    exact exists_congr fun k => and_congr_right fun hk => by rw [same k hk]
  have both (j : Fin L) (near : i ∈ ball j D) :
      j ∈ rawMarks ref w d W t g ω ↔ j ∈ rawMarks ref w d W t g ω' := by
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
    have oldJ := oldEq j (by omega) (by omega)
    have gapRead : LogCubedEpochFootprint.Agree o R (anchor L W j.val) ω ω' := by
      intro a ha z zl zu
      simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at ha
      exact chunk_eq_coord eq (by dsimp [certificateRadius]; omega) (by dsimp [certificateRadius]; omega)
    have oldA (a : Fin L) (ha : a ∈ anchor L W j.val) :
        a ∈ oldMask w d t o L ω ↔ a ∈ oldMask w d t o L ω' := by
      simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at ha
      simp only [oldMask,pad,Finset.mem_biUnion]
      apply exists_congr
      intro b
      by_cases close : a ∈ ball b d
      · have dist := close
        simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at dist
        simp only [close,and_true,oldEq b (by omega) (by omega)]
      · simp [close]
    simp only [rawMarks,Finset.mem_union,newMarks,Finset.mem_filter,Finset.mem_univ,true_and,oldJ]
    apply or_congr_right
    unfold clearGapEvent
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro s
    apply exists_congr
    intro u
    by_cases support : ∀ a ∉ anchor L W j.val, s a = u a
    · rw [reads gapRead s u support]
      have free : (∀ a, s a ≠ u a → a ∉ oldMask w d t o L ω) ↔
          (∀ a, s a ≠ u a → a ∉ oldMask w d t o L ω') := by
        have mem (a : Fin L) (h : s a ≠ u a) : a ∈ anchor L W j.val :=
          Classical.byContradiction (fun out => h (support a out))
        exact ⟨fun h a diff => (oldA a (mem a diff)).not.mp (h a diff),
          fun h a diff => (oldA a (mem a diff)).not.mpr (h a diff)⟩
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr free Iff.rfl
    · simp [support]
  simp only [pad,Finset.mem_biUnion]
  apply exists_congr
  intro j
  by_cases near : i ∈ ball j D
  · simp only [near,and_true,both j near]
  · simp [near]


/-- The padded union of inherited and newly priced spectral marks has
uniform hull tails. The preceding hull enters only through a local raw
mark budget and its clear-pivot condition. -/
theorem law_rawPaid (P : DisorderLaw) (ref : InstalledReference o L) (w d W D R : ℕ) (t g : ℝ)
    (slope : ref.slope ≤ 1) (clear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ oldMask w d t o L ω → Clear (ref.paid ω) i)
    (reads : ∀ {S : Region L} {ω ω' : Disorder}, LogCubedEpochFootprint.Agree o R S ω ω' →
      ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
        ref.energy ω s-ref.energy ω u = ref.energy ω' s-ref.energy ω' u)
    {p : ℝ≥0∞} (oldPrice : ∀ j : Fin L, law P {ω | j ∈ FiniteOrderHull.marks w t o L ω} ≤ p)
    {z : ℝ} (cold : LogCubedHullRates.footprintCost (certificateRadius w d W D R) ≤ z)
    (budget : (2*D+1:ℕ)*(p+(4:ℝ≥0∞)^(W+2*ref.collar)*
      ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal g)) ≤ ENNReal.ofReal (Real.exp (-z)))
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ rawPaid ref w d W D t g ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  apply law_padded_mask_of_coords P o (rawMarks ref w d W t g) D (certificateRadius w d W D R)
    (measurable_rawMarks ref w d W t g) cold _ _ budget (rawMarks_chunk ref w d W D R t g reads) i m
  intro j
  let F := anchor L W j.val
  have count : (pad ref.collar F).card ≤ W+2*ref.collar :=
    (pad_card (anchor_interval W j.val) ref.collar).trans (Nat.add_le_add_right (anchor_card_le W j.val) _)
  have fresh := (law_clearGapEvent P ref slope clear (oldMask w d t o L) offOld F g).trans
    (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 4) count) _)
  have eq : {ω | j ∈ rawMarks ref w d W t g ω} =
      {ω | j ∈ FiniteOrderHull.marks w t o L ω} ∪ clearGapEvent ref.energy (oldMask w d t o L) F g := by
    ext ω
    simp [rawMarks,newMarks,F]
  rw [eq]
  exact (measure_union_le ..).trans (add_le_add (oldPrice j) fresh)


/-- Add left endpoints near the old reserve to the deferred marks. All old
anchors are retained since every ball contains its center. -/
def joinedMarks (ref : InstalledReference o L) (w d W : ℕ) (t g : ℝ) (ω : Disorder) : Region L :=
  pad (d+ref.collar+W) (FiniteOrderHull.marks w t o L ω) ∪
    newMarks ref (oldMask w d t o L) W g ω

def epochPaid (ref : InstalledReference o L) (w d W D : ℕ) (t g : ℝ) (ω : Disorder) : Hulls L :=
  contiguousComponents (pad D (joinedMarks ref w d W t g ω))

/-- Every rejected support of width at most `W` has its left endpoint in
the merged mark set. This supplies `FrozenEpoch.Covers` for the run. -/
theorem covers_mask (ref : InstalledReference o L) (M : Disorder → Region L) (d W : ℕ) (g : ℝ) (ω : Disorder)
    (F : Region L) (short : F.card ≤ W) (int : ∀ a ∈ F, ∀ b ∈ F, Finset.Icc a b ⊆ F)
    (failed : ¬(Disjoint (pad ref.collar F) (pad d (M ω)) ∧
      ∀ s u : Config L, s ≠ u → (∀ i ∉ F, s i = u i) → g ≤ |ref.energy ω s-ref.energy ω u|)) :
    ∃ i ∈ pad (d+ref.collar+W) (M ω) ∪ newMarks ref (fun v => pad d (M v)) W g ω, F ⊆ ball i W := by
  have live : F.Nonempty := by
    by_contra h
    have emp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst F
    apply failed
    refine ⟨by simp [pad],?_⟩
    intro s u ne agree
    exact (ne (funext fun i => agree i (by simp))).elim
  let a := F.min' live
  have sub : F ⊆ anchor L W a.val := anchor_contains_interval live int short
  refine ⟨a,?_,?_⟩
  · by_cases apart : Disjoint (pad ref.collar F) (pad d (M ω))
    · have hit : ∃ s u : Config L, s ≠ u ∧ (∀ i ∉ F, s i = u i) ∧
          |ref.energy ω s-ref.energy ω u| ≤ g := by
        by_contra none
        apply failed ⟨apart,?_⟩
        intro s u ne agree
        exact le_of_lt (lt_of_not_ge (fun small => none ⟨s,u,ne,agree,small⟩))
      obtain ⟨s,u,ne,agree,small⟩ := hit
      have free (i : Fin L) (diff : s i ≠ u i) : i ∉ pad d (M ω) := by
        have mem : i ∈ F := Classical.byContradiction (fun out => diff (agree i out))
        exact Finset.disjoint_left.mp apart (Finset.mem_biUnion.mpr ⟨i,mem,by simp [ball]⟩)
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,u,ne,?_,free,small⟩
      exact fun i hi => agree i (fun mem => hi (sub mem))
    · obtain ⟨j,hj,kj⟩ := Finset.not_disjoint_iff.mp apart
      obtain ⟨b,hb,near⟩ := Finset.mem_biUnion.mp kj
      obtain ⟨z,hz,fit⟩ := Finset.mem_biUnion.mp hj
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨b,hb,?_⟩
      have zz := sub hz
      simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at zz
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near fit ⊢
      omega
  · intro i hi
    have nearby := sub hi
    simp only [anchor,Finset.mem_filter,Finset.mem_univ,true_and] at nearby
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
    omega

/-- The first physical epoch uses the original bare mask as its inherited anchors. -/
theorem covers_failed (ref : InstalledReference o L) (w d W : ℕ) (t g : ℝ) (ω : Disorder)
    (F : Region L) (short : F.card ≤ W) (int : ∀ a ∈ F, ∀ b ∈ F, Finset.Icc a b ⊆ F)
    (failed : ¬(Disjoint (pad ref.collar F) (oldMask w d t o L ω) ∧
      ∀ s u : Config L, s ≠ u → (∀ i ∉ F, s i = u i) → g ≤ |ref.energy ω s-ref.energy ω u|)) :
    ∃ i ∈ joinedMarks ref w d W t g ω, F ⊆ ball i W :=
  covers_mask ref (FiniteOrderHull.marks w t o L) d W g ω F short int failed

/-- The old reserve has a nearby original anchor in the joined mask. -/
theorem oldMarks_subset_joined (ref : InstalledReference o L) (w d W : ℕ) (t g : ℝ) (ω : Disorder) :
    FiniteOrderHull.marks w t o L ω ⊆ joinedMarks ref w d W t g ω := by
  intro i hi
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩)

theorem expanded_mask_subset (ref : InstalledReference o L) (w d W D : ℕ) (t g : ℝ) (ω : Disorder) :
    pad D (joinedMarks ref w d W t g ω) ⊆ pad (D+(d+ref.collar+W)) (rawMarks ref w d W t g ω) := by
  intro i hi
  obtain ⟨j,mark,near⟩ := Finset.mem_biUnion.mp hi
  rcases Finset.mem_union.mp mark with old | fresh
  · obtain ⟨k,hk,close⟩ := Finset.mem_biUnion.mp old
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_union_left _ hk,?_⟩
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near close ⊢
    omega
  · refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_right _ fresh,?_⟩
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near ⊢
    omega

/-- The physically padded union has the same uniform hull bound after paying
for the extra padding that covers old-region intersections. -/
theorem law_epochPaid (P : DisorderLaw) (ref : InstalledReference o L) (w d W D R : ℕ) (t g : ℝ)
    (slope : ref.slope ≤ 1) (clear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ oldMask w d t o L ω → Clear (ref.paid ω) i)
    (reads : ∀ {S : Region L} {ω ω' : Disorder}, LogCubedEpochFootprint.Agree o R S ω ω' →
      ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
        ref.energy ω s-ref.energy ω u = ref.energy ω' s-ref.energy ω' u)
    {p : ℝ≥0∞} (oldPrice : ∀ j : Fin L, law P {ω | j ∈ FiniteOrderHull.marks w t o L ω} ≤ p)
    {z : ℝ} (cold : LogCubedHullRates.footprintCost (certificateRadius w d W (D+(d+ref.collar+W)) R) ≤ z)
    (budget : (2*(D+(d+ref.collar+W))+1:ℕ)*(p+(4:ℝ≥0∞)^(W+2*ref.collar)*
      ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal g)) ≤ ENNReal.ofReal (Real.exp (-z)))
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ epochPaid ref w d W D t g ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  refine (measure_mono (t := {ω | ∃ I ∈ rawPaid ref w d W (D+(d+ref.collar+W)) t g ω,
    NearHull i I ∧ m ≤ I.card}) ?_).trans ?_
  · rintro ω ⟨I,hI,near,size⟩
    have int := (mem_contiguousComponents.mp hI).1
    obtain ⟨J,hJ,sub⟩ := collarInterval_contained
      ⟨int.1,int.2.1.trans (expanded_mask_subset ref w d W D t g ω),int.2.2⟩
    exact ⟨J,hJ,nearHull_mono_region sub near,size.trans (Finset.card_le_card sub)⟩
  · exact law_rawPaid P ref w d W _ R t g slope clear offOld reads oldPrice cold budget i m

end ImbrieModel.Multiscale.FrozenEpoch
