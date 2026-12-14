import imbrie.QuadraticDiagonal
import imbrie.BareRank
import imbrie.ext.bounded_mbl.EndpointResampling

/-! # A small-window law after installing the first quadratic diagonal

The pivot acceptance mask can jump. On each of its two values the corrected
gap has a lower secant bound. Resample the pivot field and sum the two prices.
-/

noncomputable section
open MBL MeasureTheory
open scoped ENNReal
namespace ImbrieModel
variable {L : ℕ}

/-- The diagonal through quadratic order, with the actual accepted-site mask. -/
def quadraticEnergy (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) : ℝ :=
  bareEnergy ω o s + ∑ j ∈ regularSites L o ε ω, quadraticShift γ ω o s j

private noncomputable def cut (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) (j : Fin L) : ℝ := by
  classical
  exact if SiteResonant ε ω (o + (j.val : ℤ)) then 0 else quadraticShift γ ω o s j

private theorem energy_eq (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) :
    quadraticEnergy γ ε ω o s = bareEnergy ω o s + ∑ j, cut γ ε ω o s j := by
  classical
  simp [quadraticEnergy, regularSites, cut, Finset.sum_filter]

private def replaceField (ω : Disorder) (n : ℤ) (x : ℝ) : Disorder :=
  (Function.update ω.1 n x, ω.2)

private theorem cut_other (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L)
    {i j : Fin L} (h : j ≠ i) (x y : ℝ) :
    cut γ ε (replaceField ω (o + (i.val : ℤ)) x) o s j =
      cut γ ε (replaceField ω (o + (i.val : ℤ)) y) o s j := by
  have ne : o + (j.val : ℤ) ≠ o + (i.val : ℤ) := by
    intro hh
    apply h
    apply Fin.ext
    omega
  have mask : SiteResonant ε (replaceField ω (o + (i.val : ℤ)) x) (o + (j.val : ℤ)) ↔
      SiteResonant ε (replaceField ω (o + (i.val : ℤ)) y) (o + (j.val : ℤ)) := by
    simp only [SiteResonant, field, replaceField, Function.update_of_ne ne]
  unfold cut
  split_ifs with hx hy hy
  · rfl
  · exact (hy (mask.mp hx)).elim
  · exact (hx (mask.mpr hy)).elim
  · simp [quadraticShift, bareEnergy_flip_sub, field, transverse, bond, replaceField,
      Function.update_of_ne ne]

private theorem cut_secant (γ : ℝ) {ε : ℝ} (he : 0 < ε) (hg : |γ| ≤ ε/2)
    (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) (x y : ℝ)
    (amp : |transverse ω (o + (i.val : ℤ))| ≤ 1)
    (mask : SiteResonant ε (replaceField ω (o + (i.val : ℤ)) x) (o + (i.val : ℤ)) ↔
      SiteResonant ε (replaceField ω (o + (i.val : ℤ)) y) (o + (i.val : ℤ))) :
    |cut γ ε (replaceField ω (o + (i.val : ℤ)) x) o s i -
      cut γ ε (replaceField ω (o + (i.val : ℤ)) y) o s i| ≤ (1/2) * |x-y| := by
  classical
  let n := o + (i.val : ℤ)
  by_cases hr : SiteResonant ε (replaceField ω n x) n
  · have hr' := mask.mp hr
    rw [show cut γ ε (replaceField ω n x) o s i = 0 from ite_eq_left hr,
      show cut γ ε (replaceField ω n y) o s i = 0 from ite_eq_left hr', sub_self, abs_zero]
    positivity
  · have hr' := mt mask.mpr hr
    have bound := quadraticShift_field_secant γ he (replaceField ω n x) (replaceField ω n y)
      o s i hr hr' rfl rfl rfl
    rw [show cut γ ε (replaceField ω n x) o s i = quadraticShift γ (replaceField ω n x) o s i
        from ite_eq_right hr,
      show cut γ ε (replaceField ω n y) o s i = quadraticShift γ (replaceField ω n y) o s i
        from ite_eq_right hr']
    refine bound.trans ?_
    change 2 * (γ * transverse ω n / ε)^2 *
      |Function.update ω.1 n x n - Function.update ω.1 n y n| ≤ _
    rw [Function.update_self, Function.update_self]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have ratio : |γ * transverse ω n / ε| ≤ 1/2 := by
      rw [abs_div, abs_of_pos he, abs_mul, div_le_iff₀ he]
      linarith [(mul_le_of_le_one_right (abs_nonneg γ) amp)]
    nlinarith [sq_abs (γ * transverse ω n / ε),
      mul_self_le_mul_self (abs_nonneg (γ * transverse ω n / ε)) ratio]

/-- Relative to the bare energy, each label changes by at most the
single-pivot secant on regular endpoints, even when the common field
exterior contains arbitrarily many other accepted sites. -/
theorem quadraticEnergy_field_increment (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (ω : Disorder) (o : ℤ) (v : Config L) (i : Fin L) (x y : ℝ) :
    let n := o + (i.val : ℤ)
    let X : Disorder := (Function.update ω.1 n x, ω.2)
    let Y : Disorder := (Function.update ω.1 n y, ω.2)
    ¬ SiteResonant ε X n → ¬ SiteResonant ε Y n →
      |(quadraticEnergy γ ε X o v - bareEnergy X o v) -
        (quadraticEnergy γ ε Y o v - bareEnergy Y o v)| ≤
        2 * (γ * transverse ω n / ε)^2 * |x-y| := by
  intro n X Y hx hy
  simp only [energy_eq, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [show cut γ ε X o v i = quadraticShift γ X o v i from ite_eq_right hx,
      show cut γ ε Y o v i = quadraticShift γ Y o v i from ite_eq_right hy]
    have bd := quadraticShift_field_secant γ he X Y o v i hx hy rfl rfl rfl
    simpa only [X,Y,n,field,transverse,Function.update_self] using bd
  · intro j _ h
    exact sub_eq_zero.mpr (cut_other γ ε ω o v h x y)
  · simp

private def qgap (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s u : Config L) :=
  quadraticEnergy γ ε ω o s - quadraticEnergy γ ε ω o u

/-- Endpoints with the same pivot mask can lie in disconnected components.
Every other site's contribution is fixed on the resampling fibre. -/
private theorem gap_secant (γ : ℝ) {ε : ℝ} (he : 0 < ε) (hg : |γ| ≤ ε/2)
    (ω : Disorder) (o : ℤ) (s u : Config L) (i : Fin L) (hit : s i ≠ u i) (x y : ℝ)
    (amp : |transverse ω (o + (i.val : ℤ))| ≤ 1)
    (mask : SiteResonant ε (replaceField ω (o + (i.val : ℤ)) x) (o + (i.val : ℤ)) ↔
      SiteResonant ε (replaceField ω (o + (i.val : ℤ)) y) (o + (i.val : ℤ))) :
    |x-y| ≤ |qgap γ ε (replaceField ω (o + (i.val : ℤ)) x) o s u -
      qgap γ ε (replaceField ω (o + (i.val : ℤ)) y) o s u| := by
  let n := o + (i.val : ℤ)
  let X := replaceField ω n x
  let Y := replaceField ω n y
  let C (v : Config L) := cut γ ε X o v i - cut γ ε Y o v i
  have hC (v : Config L) : |C v| ≤ (1/2) * |x-y| := cut_secant γ he hg ω o v i x y amp mask
  have energy (v : Config L) : quadraticEnergy γ ε X o v - quadraticEnergy γ ε Y o v =
      (bareEnergy X o v - bareEnergy Y o v) + C v := by
    rw [energy_eq, energy_eq, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_eq_single i
    · intro j _ h
      exact sub_eq_zero.mpr (cut_other γ ε ω o v h x y)
    · simp
  let d := (bareEnergy X o s - bareEnergy X o u) -
    (bareEnergy Y o s - bareEnergy Y o u)
  have bare (v : Config L) : bareEnergy X o v - bareEnergy Y o v = (x-y)*spinSign (v i) := by
    simp only [bareEnergy, X, Y, replaceField, bond, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, field]
    rw [Finset.sum_eq_single i]
    · simp [n, sub_mul]
    · intro j _ h
      have ne : o + (j.val : ℤ) ≠ n := by
        intro hh
        apply h
        apply Fin.ext
        dsimp only [n] at hh
        omega
      simp [Function.update_of_ne ne]
    · simp
  have sd (a b : Fin 2) (ne : a ≠ b) : |spinSign a - spinSign b| = 2 := by
    fin_cases a <;> fin_cases b <;> norm_num [spinSign] at *
  have hd : |d| = 2 * |x-y| := by
    have eqd : d = (x-y)*(spinSign (s i) - spinSign (u i)) := by
      dsimp only [d]
      rw [mul_sub]
      linarith only [bare s, bare u]
    rw [eqd, abs_mul, sd _ _ hit, mul_comm]
  let Q := qgap γ ε X o s u - qgap γ ε Y o s u
  have eq : d = Q - C s + C u := by
    dsimp only [d,Q,qgap]
    linarith only [energy s, energy u]
  have tri : |d| ≤ |Q| + |C s| + |C u| := by
    rw [eq]
    exact (abs_add_le ..).trans (add_le_add (abs_sub _ _) le_rfl)
  change |x-y| ≤ |Q|
  linarith only [hd, tri, hC s, hC u]

/-- The coordinate resampling identity of Anderson.Resample for the
integer-indexed, possibly nonstationary field stream. -/
theorem map_update_field (ν : ℤ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (n : ℤ) :
    ((Measure.infinitePi ν).prod (ν n)).map (fun p : Stream × ℝ => Function.update p.1 n p.2) =
      Measure.infinitePi ν := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hn : n ∈ s
  · have hpre : (fun p : Stream × ℝ => Function.update p.1 n p.2) ⁻¹' Set.pi (↑s) t =
        Set.pi (↑(s.erase n)) t ×ˢ t n := by
      ext ⟨ω, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i (Finset.mem_of_mem_erase hi)
          rwa [Function.update_of_ne (Finset.ne_of_mem_erase hi)] at this
        · simpa using h n hn
      · rintro ⟨h1, h2⟩ i hi
        by_cases e : i = n
        · subst e
          simpa using h2
        · rw [Function.update_of_ne e]
          exact h1 i (Finset.mem_erase.2 ⟨e, hi⟩)
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm,
      Finset.mul_prod_erase s (fun i => ν i (t i)) hn]
  · have hpre : (fun p : Stream × ℝ => Function.update p.1 n p.2) ⁻¹' Set.pi (↑s) t =
        Set.pi (↑s) t ×ˢ Set.univ := by
      ext ⟨ω, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      refine forall₂_congr fun i hi => ?_
      have e : i ≠ n := fun e => hn (e ▸ hi)
      rw [Function.update_of_ne e]
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ,
      mul_one]


private theorem mask_meas (ε : ℝ) (n : ℤ) :
    MeasurableSet {ω : Disorder | SiteResonant ε ω n} := by
  simp only [SiteResonant, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  change MeasurableSet {ω : Disorder | |2 * (field ω n + neighborShift n q ω.2)| < ε}
  unfold field neighborShift
  apply measurableSet_lt _ measurable_const
  fun_prop

theorem measurable_quadraticEnergy (γ ε : ℝ) (o : ℤ) (s : Config L) :
    Measurable fun ω => quadraticEnergy γ ε ω o s := by
  classical
  have me (v : Config L) : Measurable fun ω : Disorder => bareEnergy ω o v := by
    unfold bareEnergy field bond
    fun_prop
  simp_rw [energy_eq]
  apply (me s).add
  apply Finset.measurable_sum
  intro j _
  unfold cut
  apply Measurable.ite (mask_meas _ _) measurable_const
  unfold quadraticShift transverse
  apply Measurable.div _ ((me s).sub (me (flip s j)))
  fun_prop

/-- On a fixed environment, each acceptance class of the pivot costs
at most the width given by the endpoint-diameter lemma. -/
private theorem fibre_bound (P : DisorderLaw) (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (hg : |γ| ≤ ε/2) (ω : Disorder) (o : ℤ) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (amp : |transverse ω (o + (i.val : ℤ))| ≤ 1) (c δ : ℝ) :
    P.marginal (o + (i.val : ℤ), 0)
      {x | |qgap γ ε (replaceField ω (o + (i.val : ℤ)) x) o s u - c| ≤ δ} ≤
      2 * ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ) := by
  classical
  let n := o + (i.val : ℤ)
  let F := {x : ℝ | |qgap γ ε (replaceField ω n x) o s u - c| ≤ δ}
  let R := {x : ℝ | SiteResonant ε (replaceField ω n x) n}
  have cheap (A : Set ℝ) (sub : A ⊆ F)
      (mask : ∀ x ∈ A, ∀ y ∈ A, x ∈ R ↔ y ∈ R) :
      P.marginal (n,0) A ≤ (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ := by
    refine ((marginal_le_uniform P (n,0)) A).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    apply mul_le_mul_right
    apply BoundedMBL.unif_le_of_diameter
    intro x hx y hy
    have sec := gap_secant γ he hg ω o s u i hit x y amp (mask x hx y hy)
    change |x-y| ≤ |qgap γ ε (replaceField ω n x) o s u - qgap γ ε (replaceField ω n y) o s u| at sec
    have h1 := abs_le.mp (show |qgap γ ε (replaceField ω n x) o s u - c| ≤ δ from sub hx)
    have h2 := abs_le.mp (show |qgap γ ε (replaceField ω n y) o s u - c| ≤ δ from sub hy)
    refine sec.trans (abs_le.mpr ⟨?_,?_⟩) <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have a := cheap (F ∩ R) Set.inter_subset_left (fun _ hx _ hy => iff_of_true hx.2 hy.2)
  have b := cheap (F ∩ Rᶜ) Set.inter_subset_left (fun _ hx _ hy => iff_of_false hx.2 hy.2)
  change P.marginal (n,0) F ≤ _
  rw [← Set.inter_union_compl F R]
  exact (measure_union_le ..).trans ((add_le_add a b).trans_eq (two_mul _).symm)

/-- A fixed physical transition of the full accepted quadratic diagonal in any
finite volume has a linear small-window probability, uniformly in the
center, length and background spin labels. -/
theorem law_quadratic_pair_window (P : DisorderLaw) (γ : ℝ) {ε : ℝ}
    (he : 0 < ε) (hg : |γ| ≤ ε/2) (o : ℤ) (s u : Config L) (i : Fin L) (hit : s i ≠ u i) (c δ : ℝ) :
    law P {ω | |quadraticEnergy γ ε ω o s - quadraticEnergy γ ε ω o u - c| ≤ δ} ≤
      2 * ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ) := by
  let n := o + (i.val : ℤ)
  let A := {ω : Disorder | |qgap γ ε ω o s u - c| ≤ δ}
  have mA : MeasurableSet A :=
    measurableSet_le (((measurable_quadraticEnergy γ ε o s).sub (measurable_quadraticEnergy γ ε o u)).sub_const c).abs
      measurable_const
  let η := (streamLaw P 1).prod (streamLaw P 2)
  have amp : ∀ᵐ z : Stream × Stream ∂η, |z.1 n| ≤ 1 := by
    have mp := (measurePreserving_eval_infinitePi (fun j => P.marginal (j,1)) n).comp
      (measurePreserving_fst (μ := streamLaw P 1) (ν := streamLaw P 2))
    exact mp.quasiMeasurePreserving.ae (P.supported (n,1))
  change ((streamLaw P 0).prod η) A ≤ _
  rw [Measure.prod_apply_symm mA]
  refine (lintegral_mono_ae (g := fun _ => 2*((2*(P.densityBound : ℝ≥0∞))*ENNReal.ofReal δ)) ?_).trans_eq
    (by simp [η])
  filter_upwards [amp] with z hz
  let B := (fun h : Stream => (h,z)) ⁻¹' A
  have mB : MeasurableSet B := mA.preimage (measurable_id.prodMk measurable_const)
  let update := fun p : Stream × ℝ => Function.update p.1 n p.2
  have hm : ((streamLaw P 0).prod (P.marginal (n,0))).map update = streamLaw P 0 :=
    map_update_field (fun j => P.marginal (j,0)) n
  change streamLaw P 0 B ≤ _
  rw [← hm, Measure.map_apply measurable_update' mB, Measure.prod_apply (mB.preimage measurable_update')]
  exact (lintegral_mono (fun h => fibre_bound P γ he hg (h,z) o s u i hit hz c δ)).trans_eq (by simp)

/-- Single-site specialization at the spin that flips. -/
theorem law_quadratic_flip_window (P : DisorderLaw) (γ : ℝ) {ε : ℝ}
    (he : 0 < ε) (hg : |γ| ≤ ε/2) (o : ℤ) (s : Config L) (i : Fin L) (c δ : ℝ) :
    law P {ω | |quadraticEnergy γ ε ω o s - quadraticEnergy γ ε ω o (flip s i) - c| ≤ δ} ≤
      2 * ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ) := by
  apply law_quadratic_pair_window P γ he hg o s (flip s i) i _ c δ
  rw [flip_same]
  generalize s i = b
  fin_cases b <;> decide

end ImbrieModel
