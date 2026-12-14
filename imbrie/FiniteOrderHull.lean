import imbrie.UniformHullCutoff

/-! # A uniform hull law for a finite union of bare tests -/

noncomputable section
open MBL MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.FiniteOrderHull
open FiniteScaleHull FrozenSector

/-- Extend the two configurations by common plus spins. The smaller box's
two fixed exterior signs are reproduced exactly in the larger box. -/
theorem gapTest_embed {r R : ℕ} (le : r ≤ R) (o : ℤ) (i : ℕ) (ω : Disorder) {δ : ℝ}
    (hit : chunk o i r ω ∈ gapTest r δ) : chunk o i R ω ∈ gapTest R δ := by
  obtain ⟨s,u,ne,gap⟩ := hit
  let I : Interval (2*R) (2*r) := ⟨R-r,by omega⟩
  have left : I.leftBit (0 : Config (2*R)) = 0 := by
    simp [Interval.leftBit]
  have right : I.rightBit (0 : Config (2*R)) = 0 := by
    simp [Interval.rightBit]
  have same : I.signedDisorder (o+i-R+1) ω 0 = ω := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext z
    simp [Interval.signedDisorder,left,right,spinSign,bond]
  have address : o+(i:ℤ)-R+1+I.start = o+(i:ℤ)-r+1 := by
    dsimp only [I]
    omega
  refine ⟨I.fill 0 s,I.fill 0 u,fun eq => ne (funext fun j => ?_),?_⟩
  · simpa only [I.fill_site] using congrFun eq (I.site j)
  · rw [windowEnergy_chunk,windowEnergy_chunk,I.bare_split,I.bare_split,
      same,address,add_sub_add_right_eq_sub]
    simpa only [windowEnergy_chunk] using gap

def marks (W : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Region L :=
  Finset.univ.filter (fun i => ∃ w ≤ W,
    chunk o i.val (w+2) ω ∈ gapTest (w+2) (Real.exp (-t/8)))

def paid (W d : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Hulls L :=
  contiguousComponents (pad d (marks W t o L ω))

theorem mem_of_fail {L : ℕ} (W : ℕ) (t : ℝ) (o : ℤ) (ω : Disorder)
    (i : Fin L) {w : ℕ} (le : w ≤ W)
    (hit : chunk o i.val (w+2) ω ∈ gapTest (w+2) (Real.exp (-t/8))) :
    i ∈ marks W t o L ω :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,le,hit⟩

theorem marks_mono {W W' : ℕ} (le : W ≤ W') (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) :
    marks W t o L ω ⊆ marks W' t o L ω := by
  intro i hit
  obtain ⟨w,hw,fail⟩ := (Finset.mem_filter.mp hit).2
  exact mem_of_fail W' t o ω i (hw.trans le) fail

theorem paid_contains_ball {L : ℕ} (W d : ℕ) (t : ℝ) (o : ℤ) (ω : Disorder)
    (i : Fin L) (marked : i ∈ marks W t o L ω) :
    ∃ I ∈ paid W d t o L ω, ball i d ⊆ I :=
  collarInterval_contained (M := pad d (marks W t o L ω))
    ⟨⟨i,by simp [ball]⟩,fun _ hj => Finset.mem_biUnion.mpr ⟨i,marked,hj⟩,ball_interval i d⟩

theorem paid_geometry (W d : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) :
    CoreGeometry (paid W d t o L ω) 1 :=
  contiguousComponents_geometry _

def threshold (P : DisorderLaw) (W d : ℕ) : ℝ :=
  max 0 (UniformHullCutoff.hullThreshold P 1 (W+1) d)

/-- The law uses a single enclosing box of radius `W+3`, so the constants
are independent of the number of tests, the box length, and `t`
above the threshold for `W,d`. -/
theorem law_paid (P : DisorderLaw) (W d : ℕ) (t : ℝ) (cold : threshold P W d ≤ t)
    (o : ℤ) {L : ℕ} (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ paid W d t o L ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1+Real.log (1+(m:ℝ))^2))) := by
  have ht : 0 ≤ t := (le_max_left ..).trans cold
  have cover (ω : Disorder) (k : Fin L) (hk : k ∈ marks W t o L ω) :
      chunk o k.val ((W+1)+2) ω ∈ FirstPaddedHull.test t (W+1) := by
    obtain ⟨w,hw,hit⟩ := (Finset.mem_filter.mp hk).2
    have small : w+2 ≤ (W+1)+2 := by omega
    obtain ⟨s,u,ne,gap⟩ := gapTest_embed small o k.val ω hit
    exact Or.inr ⟨s,u,ne,gap.trans ((Real.exp_le_exp.mpr (by linarith : -t/8 ≤ -t/100)).trans
      (le_add_of_nonneg_right (by positivity)))⟩
  have est := UniformHullCutoff.law_padded P t 1 (by norm_num) (W+1) d
    ((le_max_right ..).trans cold) o (marks W t o L) cover i m
  apply est.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [UniformHullCutoff.hullFactor, mul_one, neg_one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)

theorem eventually_law_paid (P : DisorderLaw) (W d : ℕ) :
    ∀ᶠ t in atTop, ∀ (o : ℤ) (L : ℕ) (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ paid W d t o L ω, NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1+Real.log (1+(m:ℝ))^2))) := by
  filter_upwards [eventually_ge_atTop (threshold P W d)] with t cold
  exact fun o _ i m => law_paid P W d t cold o i m

end ImbrieModel.Multiscale.FiniteOrderHull
