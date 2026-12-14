import imbrie.Model
import imbrie.ext.weak_link.Eigen
import Mathlib.Probability.Independence.InfinitePi

/-! # Independent physical comparison boxes with both boundary bonds

The random coordinate at a site consists of three independent channels.
Use the full coordinate footprint from the left exterior bond to the last
site of the box when multiplying LLA prices.
-/

noncomputable section
open MBL Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ImbrieModel

abbrev FlatDisorder := Fin 3 × ℤ → ℝ

def unfoldChannels (w : FlatDisorder) : Disorder :=
  (fun j => w (0,j), fun j => w (1,j), fun j => w (2,j))

theorem measurePreserving_unfoldChannels (P : DisorderLaw) :
    MeasurePreserving unfoldChannels (Measure.infinitePi fun q => P.marginal (q.2,q.1)) (law P) := by
  let μ := fun a : Fin 3 => streamLaw P a
  have curry : MeasurePreserving (MeasurableEquiv.curry (Fin 3) ℤ ℝ)
      (Measure.infinitePi fun q => P.marginal (q.2,q.1)) (Measure.pi μ) := by
    refine ⟨(MeasurableEquiv.curry ..).measurable,?_⟩
    rw [Measure.infinitePi_map_curry (fun a j => P.marginal (j,a)),Measure.infinitePi_eq_pi]
    rfl
  have first := measurePreserving_piFinSuccAbove μ (0 : Fin 3)
  have last := measurePreserving_piFinTwo (fun i : Fin 2 => μ ((0 : Fin 3).succAbove i))
  exact ((MeasurePreserving.id (μ 0)).prod last).comp (first.comp curry)

theorem independent_chunks (P : DisorderLaw) {ι : Type*} (m : ι → ℕ)
    (atCoord : (i : ι) → Fin 3 × Fin (m i+1) → Fin 3 × ℤ)
    (inj : Function.Injective (fun q : (i : ι) × (Fin 3 × Fin (m i+1)) => atCoord q.1 q.2)) :
    iIndepFun (fun (i : ι) (w : FlatDisorder) j => w (atCoord i j))
      (Measure.infinitePi fun q => P.marginal (q.2,q.1)) := by
  let μ := fun q : Fin 3 × ℤ => P.marginal (q.2,q.1)
  let flat := fun (w : FlatDisorder) (q : (i : ι) × (Fin 3 × Fin (m i+1))) => w (atCoord q.1 q.2)
  have meas : Measurable flat := Measurable.of_eval fun _ => measurable_pi_apply _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)]
  have single (i : ι) : (Measure.infinitePi μ).map (fun w j => w (atCoord i j)) =
      Measure.infinitePi (fun j => μ (atCoord i j)) := Measure.map_infinitePi_infinitePi_of_inj
    (fun u v e => by
      have same : (⟨i,u⟩ : (i : ι) × (Fin 3 × Fin (m i+1))) = ⟨i,v⟩ := inj e
      cases same
      rfl)
  change (Measure.infinitePi μ).map ((MeasurableEquiv.piCurry (fun i (_ : Fin 3 × Fin (m i+1)) => ℝ)) ∘ flat) =
    Measure.infinitePi (fun i => (Measure.infinitePi μ).map (fun w j => w (atCoord i j)))
  simp_rw [single]
  rw [← Measure.map_map (MeasurableEquiv.piCurry ..).measurable meas,
    show (Measure.infinitePi μ).map flat = _ from Measure.map_infinitePi_infinitePi_of_inj inj]
  exact Measure.infinitePi_map_piCurry (fun i j => μ (atCoord i j))

theorem measurable_box_gap_failure (γ δ : ℝ) (o : ℤ) (n : ℕ) :
    MeasurableSet {ω : Disorder | ¬ HeavyTail.HasGap (boxHam γ ω o n) δ} := by
  have entry (s u : Config n) : Measurable fun ω => boxHam γ ω o n s u := by
    unfold boxHam bareDiagonal bareEnergy flipTerm field transverse bond
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split <;> fun_prop
  have eig := WeakLink.measurable_eigenvalues (fun ω => boxHam γ ω o n)
    (fun ω => boxHam_isHermitian γ ω o n) entry
  apply MeasurableSet.compl (s := {ω : Disorder | HeavyTail.HasGap (boxHam γ ω o n) δ})
  have eq : {ω : Disorder | HeavyTail.HasGap (boxHam γ ω o n) δ} =
      {ω | ∀ i j : Config n, i ≠ j → δ ≤ |(boxHam_isHermitian γ ω o n).eigenvalues i -
        (boxHam_isHermitian γ ω o n).eigenvalues j|} := by
    ext ω
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨_,h⟩⟩
  rw [eq]
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const ((eig i).sub (eig j)).abs

private def padChunk {n : ℕ} (v : Fin 3 × Fin (n+1) → ℝ) : FlatDisorder :=
  fun (a,x) => if h : 0 ≤ x+1 ∧ x+1 ≤ n then v (a,⟨(x+1).toNat,by omega⟩) else 0

private theorem padChunk_eval {n : ℕ} (v : Fin 3 × Fin (n+1) → ℝ)
    (a : Fin 3) (j : Fin (n+1)) : padChunk v (a,(j.val:ℤ)-1) = v (a,j) := by
  simp [padChunk, Nat.le_of_lt_succ j.isLt]

private theorem measurable_padChunk (n : ℕ) : Measurable (@padChunk n) := by
  apply Measurable.of_eval
  rintro ⟨a,x⟩
  by_cases h : 0 ≤ x+1 ∧ x+1 ≤ n <;> simp only [padChunk, h, ↓reduceDIte] <;> fun_prop

private def boxChunk (o : ℤ) (n : ℕ) (w : FlatDisorder) (q : Fin 3 × Fin (n+1)) :=
  w (q.1,o+q.2.val-1)

private theorem boxHam_chunk (γ : ℝ) (o : ℤ) (n : ℕ) (w : FlatDisorder) :
    boxHam γ (unfoldChannels (padChunk (boxChunk o n w))) 0 n =
      boxHam γ (unfoldChannels w) o n := by
  have site (a : Fin 3) (i : Fin n) :
      padChunk (boxChunk o n w) (a,(i.val:ℤ)) = w (a,o+i.val) := by
    simpa [boxChunk,← add_assoc] using padChunk_eval (boxChunk o n w) a i.succ
  simp [boxHam, bareDiagonal, bareEnergy, flipTerm, field, bond, transverse, unfoldChannels,
    site, padChunk_eval, boxChunk]

/-- The footprints include the exterior bond at origin minus one. Hence
adjacent boxes that share this bond are excluded by the injectivity premise. -/
theorem law_disjoint_box_failures (P : DisorderLaw) (γ : ℝ) {ι : Type*}
    (o : ι → ℤ) (n : ι → ℕ)
    (disj : Function.Injective (fun q : (i : ι) × Fin (n i+1) => o q.1 + q.2.val - 1))
    (δ : ι → ℝ) (S : Finset ι) :
    law P {ω | ∀ i ∈ S, ¬HeavyTail.HasGap (boxHam γ ω (o i) (n i)) (δ i)} =
      ∏ i ∈ S, law P {ω | ¬HeavyTail.HasGap (boxHam γ ω (o i) (n i)) (δ i)} := by
  classical
  let μ := Measure.infinitePi (fun q : Fin 3 × ℤ => P.marginal (q.2,q.1))
  let B (i : ι) := {ω : Disorder | ¬HeavyTail.HasGap (boxHam γ ω (o i) (n i)) (δ i)}
  have bm (i : ι) : MeasurableSet (B i) := measurable_box_gap_failure ..
  change law P {ω | ∀ i ∈ S, ω ∈ B i} = ∏ i ∈ S, law P (B i)
  rw [show {ω | ∀ i ∈ S, ω ∈ B i} = ⋂ i ∈ S, B i by ext; simp]
  have pres := measurePreserving_unfoldChannels P
  rw [← pres.measure_preimage ((Finset.measurableSet_biInter S (fun i _ => bm i))).nullMeasurableSet]
  simp_rw [← pres.measure_preimage (bm _).nullMeasurableSet]
  simp only [Set.preimage_iInter]
  let coord (i : ι) (q : Fin 3 × Fin (n i+1)) : Fin 3 × ℤ := (q.1,o i + q.2.val - 1)
  have inj : Function.Injective (fun q : (i : ι) × (Fin 3 × Fin (n i+1)) => coord q.1 q.2) := by
    rintro ⟨i,a,j⟩ ⟨u,b,k⟩ eq
    have e : (⟨i,j⟩ : (i : ι) × Fin (n i+1)) = ⟨u,k⟩ := disj (congrArg Prod.snd eq)
    cases e
    have : a = b := congrArg Prod.fst eq
    subst b
    rfl
  apply (independent_chunks P n coord inj).meas_biInter
  intro i _
  refine ⟨(fun v => unfoldChannels (padChunk v)) ⁻¹'
    {ω | ¬HeavyTail.HasGap (boxHam γ ω 0 (n i)) (δ i)}, ?_, ?_⟩
  · exact (measurable_box_gap_failure ..).preimage (pres.measurable.comp (measurable_padChunk _))
  · ext w
    change (¬HeavyTail.HasGap (boxHam γ (unfoldChannels (padChunk (boxChunk (o i) (n i) w))) 0 (n i)) _) ↔ _
    rw [boxHam_chunk]
    rfl

theorem LLA.law_disjoint_box_failures_le {P γ ν C} (lla : LLA P γ ν C) {ι : Type*}
    (o : ι → ℤ) (n : ι → ℕ)
    (disj : Function.Injective (fun q : (i : ι) × Fin (n i+1) => o q.1 + q.2.val - 1))
    (δ : ι → ℝ) (S : Finset ι) (pos : ∀ i ∈ S, 0 < δ i) :
    law P {ω | ∀ i ∈ S, ¬HeavyTail.HasGap (boxHam γ ω (o i) (n i)) (δ i)} ≤
      ∏ i ∈ S, ENNReal.ofReal ((δ i)^ν * C^(n i)) := by
  rw [law_disjoint_box_failures P γ o n disj]
  exact Finset.prod_le_prod fun i hi => lla _ _ _ (pos i hi)

end ImbrieModel
