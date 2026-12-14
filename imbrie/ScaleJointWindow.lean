import imbrie.ScaleClass
import imbrie.BareRank
import imbrie.ext.bounded_mbl.PerturbedRankWindow
import Mathlib.Probability.Independence.InfinitePi

/-! # Joint windows on a physical fiber of resampled longitudinal fields -/

open MBL MeasureTheory ProbabilityTheory
open BoundedMBL.PerturbedRankWindow
open scoped ENNReal
noncomputable section
namespace ImbrieModel.Multiscale.JointWindow

def replacePivots (S : Finset ℤ) (ω : Disorder) (v : S → ℝ) : Disorder :=
  (Function.updateFinset ω.1 S v, ω.2)

private abbrev Outside (S : Finset ℤ) := {j : ℤ // j ∉ S} → ℝ

private def frozen (S : Finset ℤ) (w : Outside S) (y : Stream × Stream) : Disorder :=
  (fun j => if h : j ∈ S then 0 else w ⟨j,h⟩, y)

/-- Integrate a finite resampling estimate without conditioning on any event
of measure zero. The other two streams and all untested fields stay fixed. -/
theorem law_le_of_fibers (P : DisorderLaw) (S : Finset ℤ) (F : Set Disorder)
    (meas : MeasurableSet F) (b : ℝ≥0∞)
    (fib : ∀ ω : Disorder, (Measure.pi fun j : S => P.marginal (j.val,0))
      ((replacePivots S ω) ⁻¹' F) ≤ b) : law P F ≤ b := by
  let ν := streamLaw P 0
  let μ := Measure.pi fun j : S => P.marginal (j.val,0)
  let extF (h : Stream) (j : {z : ℤ // z ∉ S}) := h j
  let intF (h : Stream) := S.restrict h
  let ν' := Measure.infinitePi fun j : {z : ℤ // z ∉ S} => P.marginal (j.val,0)
  have split : MeasurePreserving (fun h : Stream => (extF h,intF h)) ν (ν'.prod μ) := by
    have ind : IndepFun extF intF ν := iIndepFun.indepFun_set
      ((S : Set ℤ)ᶜ) (S : Set ℤ) disjoint_compl_left
      (iIndepFun_infinitePi (P := fun j : ℤ => P.marginal (j,0)) (X := fun _ x => x) (by fun_prop))
      (by intro i; exact measurable_pi_apply i)
    have eo : Measurable extF := by dsimp [extF]; fun_prop
    have ei : Measurable intF := Measurable.of_eval fun j => measurable_pi_apply j.val
    refine ⟨eo.prodMk ei, ?_⟩
    rw [ind.map_prod_eq_prod_map_map eo.aemeasurable ei.aemeasurable]
    have extMap : ν.map extF = ν' :=
      Measure.infinitePi_map_restrict' (fun j : ℤ => P.marginal (j,0)) (I := (S : Set ℤ)ᶜ)
    have intMap : ν.map intF = μ :=
      Measure.infinitePi_map_restrict (fun j : ℤ => P.marginal (j,0)) (I := S)
    rw [extMap,intMap]
  rw [law, Measure.prod_apply_symm meas]
  apply (lintegral_mono (g := fun _ => b) _).trans_eq (by simp)
  intro y
  let join (p : Outside S × (S → ℝ)) := replacePivots S (frozen S p.1 y) p.2
  have mjoin : Measurable join := by
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval; intro j
    by_cases h : j ∈ S
    · simp only [Function.updateFinset, h, dite_true]; fun_prop
    · simp only [frozen, Function.updateFinset, h, dite_false]; fun_prop
  have back (h : Stream) : join (extF h,intF h) = (h,y) := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases mem : j ∈ S <;> simp [join, replacePivots, Function.updateFinset, frozen,
      extF, intF, Finset.restrict, mem]
  have eq : ((fun h => (h,y)) ⁻¹' F) = (fun h => (extF h,intF h)) ⁻¹' (join ⁻¹' F) := by
    ext h
    change (h,y) ∈ F ↔ join (extF h,intF h) ∈ F
    rw [back]
  change ν _ ≤ b
  rw [eq, split.measure_preimage (mjoin meas).nullMeasurableSet, Measure.prod_apply (mjoin meas)]
  exact (lintegral_mono (fun w => fib (frozen S w y))).trans_eq (by simp [ν'])

variable {L : ℕ} {ι : Type*} [Fintype ι]

def rows (o : ℤ) (s u : ι → Config L) (S : Finset ℤ) : Matrix ι S ℤ :=
  fun i j => gapRow o (s i) (u i) j

/-- Half of the difference of installed and bare gaps, in the normalization
of the integer spin-flip row map. -/
def correction (E : Disorder → Config L → ℝ) (o : ℤ) (s u : ι → Config L)
    (ω : Disorder) (i : ι) :=
  ((E ω (s i) - E ω (u i)) - (bareEnergy ω o (s i) - bareEnergy ω o (u i))) / 2

/-- An arbitrary pivot set suffices, even when the spin labels differ outside
it. Exterior longitudinal fields contribute only to the frozen intercept. -/
theorem bare_fiber_difference (o : ℤ) (s u : Config L) (S : Finset ℤ)
    (ω : Disorder) (a b : S → ℝ) :
    let gap v := bareEnergy (replacePivots S ω v) o s - bareEnergy (replacePivots S ω v) o u
    gap a - gap b = 2 * ((∑ j : S, (gapRow o s u j : ℝ)*a j) -
      (∑ j : S, (gapRow o s u j : ℝ)*b j)) := by
  classical
  intro gap
  let T := S ∪ Finset.univ.image (fun j : Fin L => o + (j.val : ℤ))
  have cover (j : Fin L) (_ : s j ≠ u j) : o + (j.val : ℤ) ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let h v := Function.updateFinset ω.1 S v
  have form (v) := bare_gap_on o T s u cover (h v) ω.2
  let d (j : ℤ) := (gapRow o s u j : ℝ) * h a j - (gapRow o s u j : ℝ) * h b j
  have cut : ∑ j ∈ T, d j = ∑ j ∈ S, d j := by
    symm
    apply Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image (fun j : Fin L => o + (j.val : ℤ))))
    intro j _ hj
    simp [d, h, Function.updateFinset, hj]
  have reduce : (∑ j : T, (gapRow o s u j : ℝ)*h a j) - (∑ j : T, (gapRow o s u j : ℝ)*h b j) =
      (∑ j : S, (gapRow o s u j : ℝ)*a j) - (∑ j : S, (gapRow o s u j : ℝ)*b j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    change ∑ j : T, d j = _
    rw [Finset.sum_coe_sort, cut, ← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    simp [d, h, Function.updateFinset, j.property]
  change (bareEnergy (h a,ω.2) o s - bareEnergy (h a,ω.2) o u) -
    (bareEnergy (h b,ω.2) o s - bareEnergy (h b,ω.2) o u) = _
  linear_combination (form a) - (form b) + 2 * reduce

/-- The rank and secant hypotheses on a common spectator fiber turn a physical
multi-gap rectangle into a product of its widths. -/
theorem installed_rectangle
    (P : DisorderLaw) (S : Finset ℤ) (o : ℤ) (s u : ι → Config L)
    (E : Disorder → Config L → ℝ) (me : ∀ q, Measurable (fun ω => E ω q))
    (tested : Set Disorder) (mtested : MeasurableSet tested)
    (center radius : ι → ℝ) (hr : ∀ i, 0 ≤ radius i) {ε : ℝ} (small : ε < 1)
    (rank : Function.Surjective (row (rows o s u S)))
    (secant : ∀ (ω : Disorder) (a b : S → ℝ),
      replacePivots S ω a ∈ tested → replacePivots S ω b ∈ tested →
       ‖correction E o s u (replacePivots S ω a) - correction E o s u (replacePivots S ω b)‖ ≤
        ε * ‖row (rows o s u S) a - row (rows o s u S) b‖) :
  law P (tested ∩ {ω | ∀ i, |(E ω (s i)-E ω (u i))-center i| ≤ radius i}) ≤
    (2*(P.densityBound:ℝ≥0∞)) ^ S.card *
      ∏ i, ENNReal.ofReal ((radius i/2)/(1-ε)) := by
  classical
  let G := tested ∩ {ω | ∀ i, |(E ω (s i)-E ω (u i))-center i| ≤ radius i}
  have mg : MeasurableSet G := by
    apply mtested.inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((((me (s i)).sub (me (u i))).sub measurable_const).abs) measurable_const
  apply law_le_of_fibers P S G mg
  intro ω
  let A := rows o s u S
  let F := (replacePivots S ω) ⁻¹' G
  let c (i : ι) := ((bareEnergy (replacePivots S ω 0) o (s i) -
    bareEnergy (replacePivots S ω 0) o (u i)) - center i)/2
  let R (v : S → ℝ) := correction E o s u (replacePivots S ω v)
  have window (a : S → ℝ) (ha : a ∈ F) (i : ι) : |c i + row A a i + R a i| ≤ radius i/2 := by
    have d := bare_fiber_difference o (s i) (u i) S ω a 0
    dsimp only at d
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at d
    have form : c i + row A a i + R a i =
        ((E (replacePivots S ω a) (s i)-E (replacePivots S ω a) (u i)) - center i)/2 := by
      dsimp only [c, row, A, rows, R, correction]
      linarith only [d]
    rw [form, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (ha.2 i) (by norm_num)
  have rect := isotropic_rectangle A rank R c (fun i => radius i/2)
    (fun i => div_nonneg (hr i) (by norm_num)) small F window
    (fun a ha b hb => secant ω a b ha.1 hb.1)
  have cmp := finite_marginals_le_uniform P (fun j : S => (j.val,0))
  rw [Fintype.card_coe] at cmp
  refine (cmp F).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right rect _

/-- At any attained scale, a secant between pairs of points of the actual
testing event suffices. The scale supplies measurability of the physical gaps. -/
theorem scale_rectangle {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    (x : ScaleClass P γ t p o L k) (S : Finset ℤ) (s u : ι → Config L)
    (G : Set Disorder) (mg : MeasurableSet G) (center radius : ι → ℝ)
    (hr : ∀ i, 0 ≤ radius i) {ε : ℝ} (small : ε < 1)
    (rank : Function.Surjective (row (rows o s u S)))
    (window : ∀ ω ∈ G, ∀ i, |(x.energy ω (s i)-x.energy ω (u i))-center i| ≤ radius i)
    (secant : ∀ (ω : Disorder) (a b : S → ℝ),
      replacePivots S ω a ∈ G → replacePivots S ω b ∈ G →
       ‖correction x.energy o s u (replacePivots S ω a) -
         correction x.energy o s u (replacePivots S ω b)‖ ≤
        ε * ‖row (rows o s u S) a - row (rows o s u S) b‖) :
    law P G ≤ (2*(P.densityBound:ℝ≥0∞)) ^ S.card *
      ∏ i, ENNReal.ofReal ((radius i/2)/(1-ε)) := by
  have h := installed_rectangle P S o s u x.energy x.measurable_energy G mg
    center radius hr small rank secant
  refine le_trans (measure_mono ?_) h
  intro ω hω
  exact ⟨hω, window ω hω⟩

end ImbrieModel.Multiscale.JointWindow
