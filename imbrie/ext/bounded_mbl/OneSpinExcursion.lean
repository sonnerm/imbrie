import imbrie.ext.bounded_mbl.Free
import imbrie.ext.bounded_mbl.OneSpinMatrix

/-! # Spatial estimates in the interacting one-down-spin sector -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

private theorem shift_law (o : ℕ) : MeasurePreserving (fun ω : Disorder => fun n : ℕ => ω (o+n)) law law := by
  refine ⟨by fun_prop,?_⟩
  unfold law
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let emb : ℕ ↪ ℕ := ⟨(o+·),fun _ _ eq => Nat.add_left_cancel eq⟩
  have val (n : ℕ) : emb n=o+n := rfl
  have pre : (fun ω : Disorder => fun n : ℕ => ω (o+n)) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑(s.map emb)) (fun n => t (n-o)) := by
    ext ω
    constructor
    · intro h k hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hk
      simpa [val] using h n hn
    · intro h n hn
      simpa [val] using h (emb n) (Finset.mem_map_of_mem emb hn)
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.pi s.countable_toSet fun i _ => ht i),pre,
    Measure.infinitePi_pi _ (fun n _ => ht (n-o)),Finset.prod_map]
  simp [val]

theorem shifted_box_smallDensity {W : ℝ} (hw : 0<W) (u R : ℝ) (bd : W+|u| ≤ R) :
    Anderson.SmallDensity ((Anderson.boxLaw W).map (·+u)) (fun x => Anderson.boxDensity W (x-u))
      (1/(2*W)) R := by
  have h := Anderson.smallDensity_boxLaw hw
  refine ⟨h.meas.comp (by fun_prop),?_,fun _ => h.bound _,?_⟩
  · ext S mS
    rw [Measure.map_apply (by fun_prop) mS,h.law,withDensity_apply _ (by exact (measurable_id.add_const u) mS),
      withDensity_apply _ mS]
    have eq := (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage mS
      (f := fun x : ℝ => (Anderson.boxDensity W (x-u):ℝ≥0∞)) (h.meas.coe_nnreal_ennreal.comp (by fun_prop))
    simpa using eq
  · intro x hx
    apply h.support
    have triangle := abs_sub_le x u 0
    simp only [sub_zero] at triangle
    linarith

/-- The field rescaling in a Dirichlet one-particle channel allows
different deterministic onsite shifts, including those at the two ends. -/
theorem shifted_orbital_overlap (a : ℝ) (ha : a≠0) (f : ℕ → ℝ) (R : ℝ)
    (bd : ∀ i, |a|+|f i| ≤ R) (o : ℕ) (x y : Fin L) :
    let M := 1/(2*|a|)
    (∫ ω, (Anderson.weightsOfBasis (Anderson.eigenbasis (fun i : Fin L => a*ω (o+i.val)+f i.val))).overlap x y ∂law)
      ≤ M*(2*(R+2))*(4*Real.sqrt M)^Nat.dist x.val y.val := by
  intro M
  let ν (i : ℕ) := (Anderson.boxLaw |a|).map (·+f i)
  let := Anderson.isProbabilityMeasure_boxLaw (abs_pos.mpr ha)
  let inst (i : ℕ) : IsProbabilityMeasure (ν i) := ⟨by dsimp only [ν]; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩
  let F (ω : Disorder) := fun i => a*ω i+f i
  have mp : MeasurePreserving F law (Measure.infinitePi ν) := by
    refine ⟨by unfold F; fun_prop,?_⟩
    unfold F law
    rw [Measure.infinitePi_map_pi (f := fun i x => a*x+f i) _ (fun _ => by fun_prop)]
    congr 1
    funext i
    unfold ν
    rw [← map_unif_mul ha,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let Obs (ω : Disorder) := (Anderson.weightsOfBasis (Anderson.eigenbasis (fun i : Fin L => ω i.val))).overlap x y
  have mObs : Measurable Obs := by
    apply Finset.measurable_fun_sum
    intro j _
    exact ((Anderson.measurable_eigenbasis_weight j x).mul (Anderson.measurable_eigenbasis_weight j y)).comp (by fun_prop)
  have law' := mp.comp (shift_law o)
  have meas := mObs.aestronglyMeasurable (μ := Measure.infinitePi ν)
  rw [← law'.map_eq] at meas
  have eq := (integral_map law'.measurable.aemeasurable meas).symm
  rw [law'.map_eq] at eq
  have hR : 0 ≤ R := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (bd 0)
  exact eq.le.trans (Anderson.SmallDensity.overlap_decay_sites ν
    (fun i => shifted_box_smallDensity (abs_pos.mpr ha) (f i) R (bd i)) hR L x y)

/-- Squared physical orbital overlaps, averaged over the box fields. -/
def spinMass (J Δ : ℝ) (ω : Disorder) (o L : ℕ) :=
  Anderson.weightsOfBasis (Anderson.eigenbasis (fun x : Fin L => spinPotential J Δ ω o L x.val))

def spinRate (J : ℝ) := 4*Real.sqrt (|J|/2)
def spinPrefactor (J Δ : ℝ) := 1+2*|Δ|+2*|J|

/-- A child interval inherits the Ising coordination numbers of its parent
when only the hopping at the cut is removed. -/
def pieceMass (J Δ : ℝ) (ω : Disorder) (o parent start N : ℕ) :=
  Anderson.weightsOfBasis (Anderson.eigenbasis (fun x : Fin N => spinPotential J Δ ω o parent (start+x.val)))

theorem piece_overlap_decay (J Δ : ℝ) (hJ : J≠0) (o parent start : ℕ) (x y : Fin L) :
    (∫ ω,(pieceMass J Δ ω o parent start L).overlap x y ∂law) ≤
      spinPrefactor J Δ*(spinRate J)^Nat.dist x.val y.val := by
  let a := -J⁻¹
  have ha : a≠0 := neg_ne_zero.mpr (inv_ne_zero hJ)
  let f n := (a*Δ)*spinDegree parent (start+n)
  let R := |a| *(1+2*|Δ|)
  have bd (n : ℕ) : |a|+|f n| ≤ R := by
    simp only [f,abs_mul,R]
    nlinarith only [mul_le_mul_of_nonneg_left (spinDegree_abs_le parent (start+n)) (mul_nonneg (abs_nonneg a) (abs_nonneg Δ))]
  have est := shifted_orbital_overlap a ha f R bd (o+start) x y
  have M : 1/(2*|a|)=|J|/2 := by simp only [a,abs_neg,abs_inv]; field_simp [(abs_pos.mpr hJ).ne']
  dsimp only at est
  rw [M] at est
  have pref : |J|/2*(2*(R+2))=spinPrefactor J Δ := by
    simp only [R,a,abs_neg,abs_inv,spinPrefactor]; field_simp [(abs_pos.mpr hJ).ne']
  rw [pref] at est
  simpa only [pieceMass,spinPotential,spinRate,Nat.add_assoc,a,f] using est

theorem spin_overlap_decay (J Δ : ℝ) (hJ : J≠0) (o : ℕ) (x y : Fin L) :
    (∫ ω,(spinMass J Δ ω o L).overlap x y ∂law) ≤ spinPrefactor J Δ*(spinRate J)^Nat.dist x.val y.val := by
  simpa only [pieceMass,spinMass,Nat.zero_add] using piece_overlap_decay J Δ hJ o L 0 x y

private def far (i : Fin L) (r : ℕ) := Finset.univ.filter fun y : Fin L => r ≤ Nat.dist i.val y.val

theorem geometric_far {q : ℝ} (hq : 0≤q) (small : q<1) (i : Fin L) (r : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin L => r ≤ Nat.dist i.val y.val),q^Nat.dist i.val y.val ≤ 2*q^r*(1-q)⁻¹ := by
  classical
  let F := far i r
  let d (y : Fin L) := Nat.dist i.val y.val
  have bd y (hy : y∈F) : r ≤ d y := (Finset.mem_filter.mp hy).2
  have left := Anderson.geometric_tail hq small (F.filter fun y => y < i) d r
  have right := Anderson.geometric_tail hq small (F.filter fun y => ¬ y < i) d r
  have il : Set.InjOn d (↑(F.filter fun y => y < i)) := by
    intro x hx y hy eq
    have lx : x < i := (Finset.mem_filter.mp hx).2
    have ly : y < i := (Finset.mem_filter.mp hy).2
    simp only [d,Nat.dist_eq_sub_of_le_right lx.le,Nat.dist_eq_sub_of_le_right ly.le] at eq
    apply Fin.ext; change x.val < i.val at lx; change y.val < i.val at ly; omega
  have ir : Set.InjOn d (↑(F.filter fun y => ¬ y < i)) := by
    intro x hx y hy eq
    have lx : i≤x := le_of_not_gt (Finset.mem_filter.mp hx).2
    have ly : i≤y := le_of_not_gt (Finset.mem_filter.mp hy).2
    simp only [d,Nat.dist_eq_sub_of_le lx,Nat.dist_eq_sub_of_le ly] at eq
    apply Fin.ext; change i.val ≤ x.val at lx; change i.val ≤ y.val at ly; omega
  have l := left il (fun y hy => bd y (Finset.mem_filter.mp hy).1)
  have h := right ir (fun y hy => bd y (Finset.mem_filter.mp hy).1)
  have eq := Finset.sum_filter_add_sum_filter_not F (fun y => y < i) (fun y => q^d y)
  change ∑ y ∈ F,q^d y ≤ _
  linarith

theorem orbital_overlap_integrable (v : Disorder → Fin L → ℝ) (mv : Measurable v) (i y : Fin L) :
    Integrable (fun ω => (Anderson.weightsOfBasis (Anderson.eigenbasis (v ω))).overlap i y) law := by
  let p ω := Anderson.weightsOfBasis (Anderson.eigenbasis (v ω))
  have mw (k z : Fin L) : Measurable fun ω => (p ω).weight k z := (Anderson.measurable_eigenbasis_weight k z).comp mv
  apply integrable_finsetSum
  intro k _
  apply (integrable_const (1:ℝ)).mono' ((mw k i).mul (mw k y)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  have nn := mul_nonneg ((p ω).nonneg k i) ((p ω).nonneg k y)
  simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg nn,one_mul] using
    (mul_le_mul_of_nonneg_right ((p ω).weight_le_one k i) ((p ω).nonneg k y)).trans (by simpa using (p ω).weight_le_one k y)

theorem overlap_integrable (J Δ : ℝ) (o : ℕ) (i y : Fin L) :
    Integrable (fun ω => (spinMass J Δ ω o L).overlap i y) law :=
  orbital_overlap_integrable _ (by unfold spinPotential; fun_prop) i y

private theorem far_mean (J Δ : ℝ) (hJ : J≠0) (small : spinRate J<1) (o : ℕ) (i : Fin L) (r : ℕ) :
    (∫ ω,∑ y ∈ far i r,(spinMass J Δ ω o L).overlap i y ∂law) ≤
      spinPrefactor J Δ*(2*(spinRate J)^r*(1-spinRate J)⁻¹) := by
  rw [integral_finsetSum _ (fun y _ => overlap_integrable ..)]
  calc
    _ ≤ ∑ y ∈ far i r,spinPrefactor J Δ*(spinRate J)^Nat.dist i.val y.val :=
      Finset.sum_le_sum fun y _ => spin_overlap_decay J Δ hJ o i y
    _ ≤ _ := by rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left (geometric_far (by unfold spinRate; positivity) small i r); unfold spinPrefactor; positivity

/-- Strong matching of a fixed one-down source in the full box with a
failure probability uniform in the site and length. -/
theorem law_one_down_match_uniform (J Δ : ℝ) (hJ : J≠0) (small : spinRate J<1) (o : ℕ) (i : Fin L) :
    law.real {ω | ¬ HasMatchedState (boxHam J Δ ω o L) {i} (oneDown i) (64/65) (1/16)} ≤
      130*spinPrefactor J Δ*spinRate J*(1-spinRate J)⁻¹ := by
  classical
  let F (ω : Disorder) := ∑ y ∈ far i 1,(spinMass J Δ ω o L).overlap i y
  have mono : {ω | ¬ HasMatchedState (boxHam J Δ ω o L) {i} (oneDown i) (64/65) (1/16)} ⊆ {ω | 1/65 ≤ F ω} := by
    intro ω fail
    let p := spinMass J Δ ω o L
    have low k : p.weight k i ≤ 64/65 := by
      by_contra! high
      obtain ⟨E,ψ,eq,sec,norm,weight,moment⟩ := oneDown_orbital J Δ hJ ω o i k
      apply fail
      exact ⟨E,ψ,eq,sec,norm,high.le.trans weight,moment.trans (by change 4*(1-p.weight k i) ≤ 1/16; linarith)⟩
    have same : far i 1=Finset.univ.erase i := by
      ext y; simp only [far,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
      simp only [Nat.dist]; omega
    have total : ∑ y,p.overlap i y=1 := by
      simp only [Anderson.OrbitalMass.overlap,Finset.sum_comm (f := fun y k => p.weight k i*p.weight k y),
        ← Finset.mul_sum,p.row,mul_one,p.col]
    have self : p.overlap i i ≤ 64/65 := by
      calc
        _ ≤ ∑ k,p.weight k i*(64/65) := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (low k) (p.nonneg k i)
        _ = _ := by rw [← Finset.sum_mul,p.col,one_mul]
    have add := Finset.sum_erase_add (s := Finset.univ) (p.overlap i) (Finset.mem_univ i)
    rw [total] at add
    change 1/65 ≤ ∑ y ∈ far i 1,p.overlap i y
    rw [same]; linarith
  have nonneg (ω) : 0 ≤ F ω := Finset.sum_nonneg fun y _ => (spinMass J Δ ω o L).overlap_nonneg i y
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := law) (f := F) (Filter.Eventually.of_forall nonneg)
    (integrable_finsetSum _ (fun y _ => overlap_integrable J Δ o i y)) (1/65)
  apply (measureReal_mono mono).trans
  have bd := far_mean J Δ hJ small o i 1
  rw [pow_one] at bd
  change (∫ ω,F ω ∂law) ≤ _ at bd
  linarith only [mark.trans bd]

/-- Absolute spectral-projector sum of the one-down XXZ matrix. The
physical energies are an affine image of the simple Jacobi spectrum. -/
def spinCorrelator (J Δ : ℝ) (ω : Disorder) (o : ℕ) (x y : Fin L) :=
  let U := Anderson.eigenbasis (fun i : Fin L => spinPotential J Δ ω o L i.val)
  ∑ k,|U.val x k*U.val y k|

private theorem split_correlator (U : unitaryGroup (Fin L) ℝ) (x y : Fin L) (r : ℕ)
    (dist : 2*r ≤ Nat.dist x.val y.val) :
    (∑ k,|U.val x k*U.val y k|)^2 ≤
      2*((∑ z ∈ far x r,(Anderson.weightsOfBasis U).overlap x z) +
         (∑ z ∈ far y r,(Anderson.weightsOfBasis U).overlap y z)) := by
  classical
  let p := Anderson.weightsOfBasis U
  let A (a b : Fin L) (S : Finset (Fin L)) := ∑ k, |U.val a k*U.val b k| *p.mass k S
  have proj (a b) (S : Finset (Fin L)) : (A a b S)^2 ≤ ∑ z ∈ S,p.overlap a z := by
    let f (i k : Fin L) := |U.val i k| *Real.sqrt (p.mass k S)
    have prod k : f a k*f b k=|U.val a k*U.val b k| *p.mass k S := by
      dsimp only [f]; rw [abs_mul]
      linear_combination |U.val a k| * |U.val b k| * Real.sq_sqrt (p.mass_nonneg k S)
    have sq (i k : Fin L) : (f i k)^2=p.weight k i*p.mass k S := by
      simp only [f,mul_pow,sq_abs,Real.sq_sqrt (p.mass_nonneg k S)]; rfl
    have wsum : ∑ k,p.weight k b*p.mass k S ≤ 1 := by
      rw [← p.col b]
      apply Finset.sum_le_sum; intro k _
      apply mul_le_of_le_one_right (p.nonneg k b)
      rw [← p.mass_add_compl k S]; linarith [p.mass_nonneg k Sᶜ]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f a) (f b)
    simp only [prod,sq] at cs
    apply cs.trans
    apply (mul_le_of_le_one_right (Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k a) (p.mass_nonneg k S)) wsum).trans_eq
    simp only [Anderson.OrbitalMass.mass,Finset.mul_sum,Anderson.OrbitalMass.overlap]
    rw [Finset.sum_comm]
  let S := far x r
  have other : Sᶜ ⊆ far y r := by
    intro z hz
    have n : ¬ r ≤ Nat.dist x.val z.val := fun e => (Finset.mem_compl.mp hz) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    unfold Nat.dist at *; omega
  have eq : (∑ k,|U.val x k*U.val y k|)=A x y S+A y x Sᶜ := by
    dsimp only [A]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [mul_comm (U.val y k),← mul_add,p.mass_add_compl,mul_one]
  have right := (proj y x Sᶜ).trans (Finset.sum_le_sum_of_subset_of_nonneg other (fun z _ _ => p.overlap_nonneg y z))
  rw [eq]
  nlinarith only [proj x y S,right,sq_nonneg (A x y S-A y x Sᶜ)]

/-- Converting mean orbital-overlap decay to squared correlator decay
uses only the one-dimensional geometry and orthonormality. -/
theorem mean_orbitalCorrelator_sq (v : Disorder → Fin L → ℝ) (mv : Measurable v)
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (small : q < 1)
    (decay : ∀ i y, (∫ ω,(Anderson.weightsOfBasis (Anderson.eigenbasis (v ω))).overlap i y ∂law) ≤
      A*q^Nat.dist i.val y.val) (x y : Fin L) :
    let U ω := Anderson.eigenbasis (v ω)
    (∫ ω,(∑ k, |(U ω).val x k * (U ω).val y k|)^2 ∂law) ≤
      8*A*q^(Nat.dist x.val y.val/2)*(1-q)⁻¹ := by
  intro U
  let C ω := ∑ k, |(U ω).val x k * (U ω).val y k|
  let r := Nat.dist x.val y.val/2
  have meas : Measurable C :=
    Finset.measurable_fun_sum _ fun k _ => ((Anderson.measurable_eigenbasis_product k x y).comp mv).abs
  have integr : Integrable (fun ω => (C ω)^2) law := by
    apply (integrable_const (1:ℝ)).mono' (meas.pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |(U ω).val x k|) (fun k => |(U ω).val y k|)
    simp only [sq_abs,← abs_mul] at cs
    have col z : ∑ k,((U ω).val z k)^2=1 := (Anderson.weightsOfBasis (U ω)).col z
    change (∑ k, |(U ω).val x k*(U ω).val y k|)^2 ≤ 1
    simpa only [col,one_mul] using cs
  let D (i : Fin L) (ω : Disorder) := ∑ z ∈ far i r,(Anderson.weightsOfBasis (U ω)).overlap i z
  have di i : Integrable (D i) law := integrable_finsetSum _ fun z _ => orbital_overlap_integrable v mv i z
  have pt ω : (C ω)^2 ≤ 2*(D x ω+D y ω) :=
    split_correlator (U ω) x y r (by dsimp [r]; omega)
  have data := integral_mono integr (((di x).add (di y)).const_mul 2) pt
  simp only [Pi.add_apply] at data
  change (∫ ω,(C ω)^2 ∂law) ≤ ∫ ω,2*(D x ω+D y ω) ∂law at data
  rw [integral_const_mul,integral_add (di x) (di y)] at data
  have farBound (j : Fin L) : (∫ ω,D j ω ∂law) ≤ A * (2*q^r*(1-q)⁻¹) := by
    dsimp only [D]
    rw [integral_finsetSum _ (fun z _ => orbital_overlap_integrable v mv j z)]
    calc
      _ ≤ ∑ z ∈ far j r,A*q^Nat.dist j.val z.val := Finset.sum_le_sum fun z _ => decay j z
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geometric_far hq small j r) hA
  linarith only [data,farBound x,farBound y]

/-- Mean squared total variation of the physical one-down spectral
projector entries. The exponent in the distance and the prefactor are
uniform in the volume and allow arbitrary fixed ZZ coupling. -/
theorem mean_spinCorrelator_sq (J Δ : ℝ) (hJ : J≠0) (small : spinRate J<1)
    (o : ℕ) (x y : Fin L) :
    (∫ ω,(spinCorrelator J Δ ω o x y)^2 ∂law) ≤
      8*spinPrefactor J Δ*(spinRate J)^(Nat.dist x.val y.val/2)*(1-spinRate J)⁻¹ :=
  mean_orbitalCorrelator_sq _ (by unfold spinPotential; fun_prop)
    (by unfold spinPrefactor; positivity) (by unfold spinRate; positivity) small
    (spin_overlap_decay J Δ hJ o) x y

end BoundedMBL
