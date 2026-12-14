import imbrie.ext.bounded_mbl.OneSpinExcursion

/-! # Matching prescribed sites in the spatially labeled free orbital frame -/

open Matrix Anderson MeasureTheory
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

/-- Rows are orbital labels and columns are physical sites. -/
def freeRows (J : ℝ) (ω : Disorder) (L : ℕ) :=
  (labeledBasis (fun x : Fin L => -J⁻¹*ω x.val))ᵀ

def siteLeak (J : ℝ) (ω : Disorder) (i : Fin L) := 1-(freeRows J ω L i i)^2

private theorem mass_eq (J : ℝ) (ω : Disorder) (i k : Fin L) :
    (spinMass J 0 ω 0 L).weight ((spinMass J 0 ω 0 L).labeling i) k = (freeRows J ω L i k)^2 := by
  simp [spinMass,spinPotential,freeRows,labeledBasis,weightsOfBasis]

theorem freeRows_sq_measurable (J : ℝ) (i k : Fin L) :
    Measurable (fun ω => (freeRows J ω L i k)^2) := by
  let v (ω : Disorder) (k : ℕ) := -J⁻¹*ω k
  have mv : Measurable v := by unfold v; fun_prop
  change Measurable (fun ω => (labeledBasis (fun j : Fin L => v ω j.val) k i)^2)
  simpa only [Function.comp_apply,sq_abs] using (((measurable_abs_labeledBasis k i).comp mv).pow_const (2:ℕ))

theorem freeRows_sq_integrable (J : ℝ) (i k : Fin L) :
    Integrable (fun ω => (freeRows J ω L i k)^2) law := by
  refine (integrable_const (μ := law) (1:ℝ)).mono' (freeRows_sq_measurable J i k).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mass_eq]
  apply OrbitalMass.weight_le_one

theorem freeRows_norm (J : ℝ) (ω : Disorder) (i : Fin L) :
    ∑ k, (freeRows J ω L i k)^2 = 1 := by
  simp_rw [← mass_eq]
  apply OrbitalMass.row

theorem freeRows_columns (J : ℝ) (ω : Disorder) (i j : Fin L) :
    ∑ k,freeRows J ω L k i*freeRows J ω L k j=if i=j then 1 else 0 :=
  labeledBasis_row_orthogonal _ i j

theorem siteLeak_nonneg (J : ℝ) (ω : Disorder) (i : Fin L) : 0 ≤ siteLeak J ω i := by
  unfold siteLeak
  rw [← mass_eq]
  exact sub_nonneg.mpr (OrbitalMass.weight_le_one ..)

theorem siteLeak_integrable (J : ℝ) (i : Fin L) : Integrable (fun ω => siteLeak J ω i) law :=
  (integrable_const (μ := law) (1:ℝ)).sub (freeRows_sq_integrable J i i)

/-- The labeled orbital retains the hopping-dependent rate across half
the distance to a site, rounded up. -/
theorem mean_freeRows_sq_rate (J : ℝ) (hJ : J≠0) (small : spinRate J<1) (i k : Fin L) :
    (∫ ω,(freeRows J ω L i k)^2 ∂law) ≤ 4*(spinPrefactor J 0*
      (spinRate J)^((Nat.dist i.val k.val+1)/2)*((1-spinRate J)⁻¹)^2) := by
  let q := spinRate J
  let A := spinPrefactor J 0
  have hq : 0≤q := by dsimp [q,spinRate]; positivity
  have hA : 0≤A := by dsimp [A,spinPrefactor]; positivity
  have hsmall : q<1 := small
  let p (ω : Disorder) := spinMass J 0 ω 0 L
  have dec := sum_across_gap _ hA hq hsmall (spin_overlap_decay J 0 hJ 0 (L := L))
  have hw (j k : Fin L) : Integrable (fun ω => (p ω).weight ((p ω).labeling j) k) law := by
    simpa only [p,mass_eq] using freeRows_sq_integrable J j k
  let d := Nat.dist i.val k.val
  let m := (d+1)/2
  have hh := ranked_weight_at_gap law p (fun t => A*q^t*((1-q)⁻¹)^2)
    (overlap_integrable J 0 0) hw dec i k m (by dsimp [m,d]; omega)
  simpa only [p,mass_eq] using hh

/-- The off-site squared weight carries a small hopping factor even for
neighboring labels in the median ordering. -/
theorem mean_freeRows_sq_off (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (i k : Fin L) (ne : k≠i) :
    (∫ ω,(freeRows J ω L i k)^2 ∂law) ≤
      (16*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(1/2:ℝ)^Nat.dist i.val k.val := by
  let q := spinRate J
  let A := spinPrefactor J 0
  let d := Nat.dist i.val k.val
  let m := (d+1)/2
  have dp : 0<d := by
    have neq := Fin.val_ne_of_ne ne
    dsimp [d,Nat.dist]; omega
  have hq : 0≤q := by dsimp [q,spinRate]; positivity
  have hA : 0≤A := by dsimp [A,spinPrefactor]; positivity
  have hh := mean_freeRows_sq_rate J hJ (by linarith : spinRate J<1) i k
  change _ ≤ 4*(A*q^m*((1-q)⁻¹)^2) at hh
  have mn : 1 ≤ m := by dsimp [m]; omega
  have powB : q^m ≤ 4*q*(1/2:ℝ)^d := by
    calc
      q^m = q*q^(m-1) := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ,mul_comm]
      _ ≤ q*((1/2:ℝ)^2)^(m-1) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (by norm_num; exact small) _) hq
      _ = 4*q*((1/2:ℝ)^(2*m)) := by
        rw [← pow_mul,show 2*m=2*(m-1)+2 by omega,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [m]; omega)) (by positivity)
  refine hh.trans ?_
  calc
    4*(A*q^m*((1-q)⁻¹)^2) ≤ 4*(A*(4*q*(1/2:ℝ)^d)*((1-q)⁻¹)^2) := by gcongr
    _ = _ := by ring

/-- Mean loss of the orbital assigned to its own site by the global median
ordering. The estimate tends to zero at small hopping uniformly in volume. -/
theorem mean_siteLeak (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (i : Fin L) :
    (∫ ω, siteLeak J ω i ∂law) ≤ 32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J := by
  let q := spinRate J
  let A := spinPrefactor J 0
  have hq : 0≤q := by dsimp [q,spinRate]; positivity
  have hA : 0≤A := by dsimp [A,spinPrefactor]; positivity
  let S := Finset.univ.erase i
  have eq (ω : Disorder) : siteLeak J ω i = ∑ k ∈ S, (freeRows J ω L i k)^2 := by
    have add := Finset.sum_erase_add (s := Finset.univ) (fun k => (freeRows J ω L i k)^2) (Finset.mem_univ i)
    rw [freeRows_norm] at add
    dsimp only [S,siteLeak]; linarith only [add]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun k _ => freeRows_sq_integrable J i k)]
  have distSum : ∑ k ∈ S, (1/2:ℝ)^Nat.dist i.val k.val ≤ 2 := by
    have same : S=Finset.univ.filter (fun k : Fin L => 1≤Nat.dist i.val k.val) := by
      ext k; simp only [S,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_filter,true_and]
      simp [Fin.ext_iff,Nat.dist]; omega
    rw [same]
    convert geometric_far (by norm_num : (0:ℝ)≤1/2) (by norm_num) i 1 using 1
    norm_num
  refine (Finset.sum_le_sum fun k hk => mean_freeRows_sq_off J hJ small i k (Finset.mem_erase.mp hk).1).trans ?_
  rw [← Finset.mul_sum]
  have nn : 0≤16*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J := by change 0≤16*A*(1-q)⁻¹^2*q; positivity
  exact (mul_le_mul_of_nonneg_left distSum nn).trans_eq (by ring)

end BoundedMBL.FreeRotation
