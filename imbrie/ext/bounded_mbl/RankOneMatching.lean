import imbrie.ext.bounded_mbl.FinitePoleLaw
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Cauchy

/-! # Matching a single source to an entire charge channel under a relative shift -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace BoundedMBL.RankOne
variable {ι : Type*} [Fintype ι]

/-- Squared tail of the eigenvector with source component fixed to one. -/
def leakage (p a : ι → ℝ) (E : ℝ) := ∑ j,(a j/(E-p j))^2

/-- Source energy for which E is an exact eigenvalue. -/
def sourceField (p a : ι → ℝ) (E : ℝ) := E-∑ j,(a j)^2/(E-p j)

def goodEnergy (p a : ι → ℝ) (τ : ℝ) := {E | (∀ j,E ≠ p j) ∧ leakage p a E ≤ τ^2}

private theorem measurable_good (p a : ι → ℝ) (τ : ℝ) : MeasurableSet (goodEnergy p a τ) := by
  simp only [goodEnergy,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => (measurableSet_eq_fun measurable_id (measurable_const (a := p j))).compl).inter
    (measurableSet_le (by unfold leakage; fun_prop) measurable_const)

/-- The bad energy set costs the sum of the coupling magnitudes. This
remains true with coincident poles and arbitrarily small individual gaps. -/
theorem volume_energy_failure (p a : ι → ℝ) (ha : ∀ j,0 ≤ a j) {τ : ℝ} (pos : 0<τ) :
    volume (goodEnergy p a τ)ᶜ ≤ ENNReal.ofReal (2*Real.pi*(∑ j,a j)/τ) := by
  let γ (j : ι) : ℝ≥0 := ⟨a j/τ,div_nonneg (ha j) pos.le⟩
  let f (j : ι) (x : ℝ) := ENNReal.ofReal (2*Real.pi*(γ j:ℝ))*cauchyPDF (p j) (γ j) x
  have mf (j : ι) : Measurable (f j) := measurable_const.mul (measurable_cauchyPDF ..)
  have int (j : ι) : (∫⁻ x,f j x) = ENNReal.ofReal (2*Real.pi*(γ j:ℝ)) := by
    rw [show (∫⁻ x,f j x)=_ from lintegral_const_mul _ (by fun_prop : Measurable (cauchyPDF (p j) (γ j)))]
    by_cases z : γ j=0 <;> simp [z]
  let B := {x : ℝ | τ^2 < leakage p a x ∧ ∀ j,x≠p j}
  have large (x : ℝ) (bad : x∈B) : 1 ≤ ∑ j,f j x := by
    let r j := (a j/(x-p j)/τ)^2
    let m := ∑ j,r j
    have hm : 1 < m := by
      have eq : m=leakage p a x/τ^2 := by simp only [m,r,leakage,div_pow,Finset.sum_div]
      exact eq ▸ (one_lt_div (by positivity)).mpr bad.1
    have value (j : ι) : f j x=ENNReal.ofReal (2*r j/(1+r j)) := by
      have ne : x-p j≠0 := sub_ne_zero.mpr (bad.2 j)
      dsimp only [f,cauchyPDF]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change 2*Real.pi*(a j/τ)*(Real.pi⁻¹*(a j/τ)*((x-p j)^2+(a j/τ)^2)⁻¹)=
        2*(a j/(x-p j)/τ)^2/(1+(a j/(x-p j)/τ)^2)
      have den : (x-p j)^2+(a j/τ)^2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero,ne,pos.ne',den]
    simp_rw [value]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by dsimp [r]; positivity),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc (1:ℝ) ≤ 2*m/(1+m) := (le_div_iff₀ (by linarith)).mpr (by linarith)
         _ = ∑ j,2*r j/(1+m) := by rw [← Finset.sum_div,← Finset.mul_sum]
         _ ≤ _ := Finset.sum_le_sum fun j _ => by
            have rj : r j ≤ m := Finset.single_le_sum (fun k _ => sq_nonneg (a k/(x-p k)/τ)) (Finset.mem_univ j)
            exact div_le_div_of_nonneg_left (by dsimp [r]; positivity) (by dsimp [r]; positivity) (by linarith)
  have est : volume B ≤ ∫⁻ x,∑ j,f j x := by
    calc volume B = ∫⁻ x in B,(1:ℝ≥0∞) := by simp
         _ ≤ ∫⁻ x in B,∑ j,f j x := by
           apply setLIntegral_mono' _ large
           simp only [B,Set.ofPred_and,Set.ofPred_forall]
           exact (measurableSet_lt measurable_const (show Measurable (leakage p a) by unfold leakage; fun_prop)).inter
             (MeasurableSet.iInter fun j => (measurableSet_eq_fun measurable_id (measurable_const (a := p j))).compl)
         _ ≤ _ := setLIntegral_le_lintegral _ _
  have cover : (goodEnergy p a τ)ᶜ ⊆ Set.range p ∪ B := by
    intro x hx; by_cases eq : x∈Set.range p
    · exact Or.inl eq
    · have nz j : x≠p j := fun h => eq ⟨j,h.symm⟩
      exact Or.inr ⟨lt_of_not_ge (fun h => hx ⟨nz,h⟩),nz⟩
  apply (measure_mono cover).trans ((measure_union_le ..).trans ?_)
  rw [(Set.finite_range p).measure_zero volume,zero_add]
  apply est.trans
  rw [lintegral_finsetSum _ (fun j _ => mf j)]
  simp_rw [int]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply le_of_eq
  congr 1
  change (∑ j,2*Real.pi*(a j/τ))=_
  rw [← Finset.mul_sum,← Finset.sum_div]; ring

private theorem source_deriv (p a : ι → ℝ) (E : ℝ) (nz : ∀ j,E≠p j) :
    HasDerivAt (sourceField p a) (1+leakage p a E) E := by
  have term (j) : HasDerivAt (fun x : ℝ => (a j)^2/(x-p j)) (-(a j/(E-p j))^2) E := by
    convert (hasDerivAt_const E ((a j)^2)).div ((hasDerivAt_id E).sub_const (p j)) (sub_ne_zero.mpr (nz j)) using 1
    · rfl
    · simp [div_pow,neg_div]
  change HasDerivAt (id - fun x => ∑ j,(a j)^2/(x-p j)) _ E
  simpa only [leakage,Finset.sum_neg_distrib,sub_neg_eq_add] using
    (hasDerivAt_id E).sub (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => term j))

private theorem secant_factor (p a : ι → ℝ) {τ x y : ℝ}
    (hx : x ∈ goodEnergy p a τ) (hy : y ∈ goodEnergy p a τ) :
    ∃ c : ℝ, |c| ≤ τ^2 ∧ sourceField p a x-sourceField p a y=(x-y)*(1+c) := by
  let k j := a j/(x-p j)*(a j/(y-p j))
  have iden : sourceField p a x-sourceField p a y=(x-y)*(1+∑ j,k j) := by
    dsimp only [sourceField]; rw [mul_add,mul_one,Finset.mul_sum]
    have sums : ∑ j,(x-y)*k j=∑ j,(a j)^2/(y-p j)-∑ j,(a j)^2/(x-p j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp [k]; field_simp [sub_ne_zero.mpr (hx.1 j),sub_ne_zero.mpr (hy.1 j)]; ring
    rw [sums]; ring
  have cross := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => a j/(x-p j)) (fun j => a j/(y-p j))
  change (∑ j,k j)^2 ≤ leakage p a x * leakage p a y at cross
  have b := mul_le_mul hx.2 hy.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg τ)
  refine ⟨∑ j,k j,?_,iden⟩
  exact (sq_le_sq.mp (cross.trans (b.trans_eq (pow_two _).symm))).trans_eq (abs_of_nonneg (sq_nonneg τ))

private theorem source_injective (p a : ι → ℝ) {τ : ℝ} (small : τ^2<1) :
    Set.InjOn (sourceField p a) (goodEnergy p a τ) := by
  intro x hx y hy eq
  obtain ⟨c,hc,iden⟩ := secant_factor p a hx hy
  have nz : 0 < 1+c := by linarith only [(abs_le.mp hc).1,small]
  rw [eq,sub_self] at iden
  exact sub_eq_zero.mp ((mul_eq_zero.mp iden.symm).resolve_right nz.ne')

/-- On the energies producing a matched source, pulling a spectral
window back to the source field costs at most one plus the leakage. -/
theorem volume_matched_image (p a : ι → ℝ) (τ : ℝ) (B : Set ℝ) :
    volume (sourceField p a '' (goodEnergy p a τ ∩ B)) ≤ ENNReal.ofReal (1+τ^2)*volume B := by
  let K : ℝ≥0 := ⟨1+τ^2,by positivity⟩
  have lip : LipschitzOnWith K (sourceField p a) (goodEnergy p a τ ∩ B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨c,hc,eq⟩ := secant_factor p a hx.1 hy.1
    simp only [Real.dist_eq,eq,abs_mul]
    calc |x-y| * |1+c| ≤ |x-y| * (1+τ^2) := mul_le_mul_of_nonneg_left
            ((abs_add_le 1 c).trans (by rw [abs_one]; linarith only [hc])) (abs_nonneg _)
         _ = _ := mul_comm ..
  have est := lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at est
  have factor : ENNReal.ofReal (1+τ^2)=(K:ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal _
  rw [factor]
  exact est.trans (mul_le_mul_right (measure_mono Set.inter_subset_right) _)

/-- Outside this exceptional set, some exact secular root has small
total leakage. The estimate is uniform in the centre and length of the
field interval and has no minimum spacing hypothesis. -/
theorem volume_missing_root (p a : ι → ℝ) (ha : ∀ j,0 ≤ a j)
    {τ : ℝ} (pos : 0<τ) (small : τ^2<1) (l r : ℝ) :
    volume (Set.Icc l r \ sourceField p a '' goodEnergy p a τ) ≤
      ENNReal.ofReal ((2*Real.pi/τ+2*τ)*(∑ j,a j)) := by
  let G := goodEnergy p a τ
  let F := sourceField p a
  let A := ∑ j,a j
  let d := τ*A
  let I := Set.Icc l r
  let K := Set.Icc (l+d) (r-d)
  let S := K ∩ G
  have an : 0 ≤ A := Finset.sum_nonneg fun j _ => ha j
  have dn : 0 ≤ d := mul_nonneg pos.le an
  have mG : MeasurableSet G := measurable_good ..
  have ms : MeasurableSet S := measurableSet_Icc.inter mG
  have displ (x : ℝ) (hx : x∈G) : |F x-x| ≤ d := by
    have term (j) : |(a j)^2/(x-p j)| ≤ a j*τ := by
      have one : (a j/(x-p j))^2 ≤ τ^2 := (Finset.single_le_sum
        (fun k _ => sq_nonneg (a k/(x-p k))) (Finset.mem_univ j)).trans hx.2
      have lim : |a j/(x-p j)| ≤ τ := (sq_le_sq.mp one).trans_eq (abs_of_pos pos)
      rw [show (a j)^2/(x-p j)=a j*(a j/(x-p j)) by ring,abs_mul,abs_of_nonneg (ha j)]
      exact mul_le_mul_of_nonneg_left lim (ha j)
    change |x-(∑ j,(a j)^2/(x-p j))-x| ≤ _
    rw [sub_sub_cancel_left,abs_neg]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => term j).trans_eq (by
      dsimp [d,A]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring))
  have inside : F '' S ⊆ I := by
    rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
    exact ⟨by linarith [(abs_le.mp (displ x hg)).1,hx.1],by linarith [(abs_le.mp (displ x hg)).2,hx.2]⟩
  have inj : Set.InjOn F S := (source_injective p a small).mono Set.inter_subset_right
  have der x (hx : x∈S) := (source_deriv p a x hx.2.1).hasDerivWithinAt (s := S)
  have mi := ms.image_of_continuousOn_injOn (fun x hx => (der x hx).continuousWithinAt) inj
  have finiteI : volume I ≠ ⊤ := by simp [I,Real.volume_Icc]
  have expan : volume S ≤ volume (F '' S) := by
    have jac := lintegral_image_eq_lintegral_abs_deriv_mul ms der inj (fun _ => (1:ℝ≥0∞))
    simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at jac
    rw [jac]
    calc volume S = ∫⁻ x in S, (1:ℝ≥0∞) := by simp
         _ ≤ _ := setLIntegral_mono' ms fun x _ => by
           rw [← ENNReal.ofReal_one]
           apply ENNReal.ofReal_le_ofReal
           have nn : 0 ≤ leakage p a x := Finset.sum_nonneg fun _ _ => sq_nonneg _
           rw [abs_of_nonneg (by linarith)]; linarith
  have ebd := volume_energy_failure p a ha pos
  have ef : volume Gᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ebd
  have er : volume.real Gᶜ ≤ 2*Real.pi*A/τ := by
    change volume Gᶜ ≤ ENNReal.ofReal (2*Real.pi*A/τ) at ebd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ebd).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have discard : volume.real K ≤ volume.real S + volume.real Gᶜ := by
    have part := measureReal_sdiff_add_inter (μ := volume) (s := K) mG (by simp [K,Real.volume_Icc])
    have bd := measureReal_mono (show K \ G ⊆ Gᶜ from fun _ h => h.2) ef
    change _ + volume.real S=volume.real K at part
    linarith
  have expandReal : volume.real S ≤ volume.real (F '' S) :=
    ENNReal.toReal_mono (measure_ne_top_of_subset inside finiteI) expan
  have trim : volume.real I ≤ volume.real K+2*d := by
    dsimp only [I,K]; rw [Real.volume_real_Icc,Real.volume_real_Icc]
    exact max_le (by linarith only [le_max_left (r-d-(l+d)) 0]) (by linarith only [le_max_right (r-d-(l+d)) 0,dn])
  apply (measure_mono (show I \ F '' G ⊆ I \ F '' S from
    fun _ h => ⟨h.1,fun he => h.2 (Set.image_mono Set.inter_subset_right he)⟩)).trans
  rw [← ofReal_measureReal (measure_ne_top_of_subset Set.sdiff_subset finiteI)]
  apply ENNReal.ofReal_le_ofReal
  rw [measureReal_sdiff inside mi finiteI]
  change _ ≤ (2*Real.pi/τ+2*τ)*A
  dsimp only [d] at trim
  rw [show (2*Real.pi/τ+2*τ)*A=2*Real.pi*A/τ+2*(τ*A) by ring]
  linarith only [trim,discard,expandReal,er]

theorem unif_missing_root (p a : ι → ℝ) (ha : ∀ j,0 ≤ a j) {τ : ℝ}
    (pos : 0<τ) (small : τ^2<1) (h q : ℝ) (hq : q≠0) :
    WeakLink.unif {x | h+q*x ∉ sourceField p a '' goodEnergy p a τ} ≤
      ENNReal.ofReal ((Real.pi/τ+τ)*(∑ j,a j)/|q|) := by
  let B := (sourceField p a '' goodEnergy p a τ)ᶜ
  let S (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ) ∩ B
  have allB : ⋃ n,S n=B := by
    ext x; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_,_,hb⟩; exact hb
    · intro hb; obtain ⟨n,hn⟩ := exists_nat_ge |x|
      exact ⟨n,abs_le.mp hn,hb⟩
  have mon : Monotone S := fun _ _ le => Set.inter_subset_inter_left _ (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr le)) (by exact_mod_cast le))
  have vol : volume B ≤ ENNReal.ofReal ((2*Real.pi/τ+2*τ)*(∑ j,a j)) := by
    rw [← allB,mon.measure_iUnion]
    exact iSup_le fun n => volume_missing_root p a ha pos small (-(n:ℝ)) n
  apply (PoleLaw.unif_le_halfVolume _).trans
  change (2:ℝ≥0∞)⁻¹*volume ((q*·) ⁻¹' ((h+·) ⁻¹' B)) ≤ _
  rw [Real.volume_preimage_mul_left hq,measure_preimage_add]
  apply (mul_le_mul_right (mul_le_mul_right vol _) _).trans_eq
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_inv_of_pos (by norm_num : 0<(2:ℝ)),← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),abs_inv]
  congr 1; ring

/-- Probability of a large signed probe evaluated at any matched secular
root. It costs the absolute residues of that probe alone. -/
theorem unif_matched_pole (p a : ι → ℝ) (w : ι → ℂ) (τ h q : ℝ) (hq : q≠0)
    {t : ℝ} (ht : 0<t) :
    WeakLink.unif {x | ∃ E ∈ goodEnergy p a τ, sourceField p a E=h+q*x ∧
      t ≤ ‖∑ j,w j/((E-p j:ℝ):ℂ)‖} ≤
      ENNReal.ofReal ((1+τ^2)*8*(∑ j,‖w j‖)/(t*|q|)) := by
  let B := {E : ℝ | t ≤ ‖∑ j,w j/((E-p j:ℝ):ℂ)‖}
  let M := sourceField p a '' (goodEnergy p a τ ∩ B)
  have sub : {x | ∃ E ∈ goodEnergy p a τ, sourceField p a E=h+q*x ∧ E∈B} ⊆
      (q*·) ⁻¹' ((h+·) ⁻¹' M) := fun _ ⟨E,hE,eq,hb⟩ => ⟨E,⟨hE,hb⟩,eq⟩
  have half : (2:ℝ≥0∞)⁻¹*volume B ≤ ENNReal.ofReal (8*(∑ j,‖w j‖)/t) := PoleLaw.halfVolume_norm p w ht
  apply ((measure_mono sub).trans (PoleLaw.unif_le_halfVolume _)).trans
  change (2:ℝ≥0∞)⁻¹*volume ((q*·) ⁻¹' ((h+·) ⁻¹' M)) ≤ _
  rw [Real.volume_preimage_mul_left hq,measure_preimage_add]
  calc _ ≤ (2:ℝ≥0∞)⁻¹*(ENNReal.ofReal |q⁻¹| * (ENNReal.ofReal (1+τ^2)*volume B)) :=
           mul_le_mul_right (mul_le_mul_right (volume_matched_image p a τ B) _) _
       _ = (ENNReal.ofReal |q⁻¹| * ENNReal.ofReal (1+τ^2))*((2:ℝ≥0∞)⁻¹*volume B) := by ac_rfl
       _ ≤ _ := (mul_le_mul_right half _).trans_eq (by
         rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (by positivity),abs_inv]
         congr 1; ring)

end BoundedMBL.RankOne
