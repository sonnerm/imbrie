import imbrie.ext.bounded_mbl.OrbitalFlipLaw
import imbrie.ext.bounded_mbl.OrbitalMatchingLaw

/-! # Weak-hopping norm estimate for all entries flipping one orbital -/

open MBL Matrix Anderson MeasureTheory MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

/-- Square root of the local leakage on the center and absolute orbital
amplitude off the center. Both dominate the on-site commutator spread. -/
private def spreadBound {L : ℕ} (J : ℝ) (x k : Fin L) (ω : Disorder) :=
  if x=k then Real.sqrt (siteLeak J ω x) else |freeRows J ω L x k|

private theorem spreadBound_le {L : ℕ} (J : ℝ) (x k : Fin L) (ω : Disorder) : spreadBound J x k ω ≤ 1 := by
  have ub : |freeRows J ω L x k| ≤ 1 := abs_labeledBasis_le_one _ k x
  unfold spreadBound
  split
  · exact Real.sqrt_le_one.mpr (by unfold siteLeak; linarith only [sq_nonneg (freeRows J ω L x x)])
  · exact ub

private theorem spreadBound_nonneg {L : ℕ} (J : ℝ) (x k : Fin L) (ω : Disorder) : 0 ≤ spreadBound J x k ω := by
  unfold spreadBound; split <;> positivity

private theorem spreadBound_meas {L : ℕ} (J : ℝ) (x k : Fin L) : Measurable (spreadBound J x k) := by
  let v (ω : Disorder) (j : ℕ) := -J⁻¹*ω j
  have mv : Measurable v := by unfold v; fun_prop
  have a (i : Fin L) : Measurable (fun ω => |freeRows J ω L x i|) := by
    change Measurable (fun ω => |labeledBasis (fun j : Fin L => v ω j.val) i x|)
    exact (measurable_abs_labeledBasis i x).comp mv
  unfold spreadBound
  split
  · apply Measurable.sqrt
    apply measurable_const.sub
    simpa only [sq_abs] using (a x).pow_const (2:ℕ)
  · exact a k

def flipScale (J Δ : ℝ) :=
  32*|Δ| * Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)

private theorem mean_spreadBound {n : ℕ} (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x k : Fin (n+1)) :
    (∫ ω,spreadBound J x k ω ∂law) ≤
      Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^Nat.dist x.val k.val := by
  let K := 32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J
  have nn : 0≤K := by dsimp [K,spinPrefactor,spinRate]; positivity
  let f (k : Fin (n+1)) := spreadBound J x k
  have lp (k : Fin (n+1)) : MemLp (f k) 2 law := by
    apply MemLp.of_bound (spreadBound_meas J x k).aestronglyMeasurable 1
    exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (spreadBound_nonneg ..)] using spreadBound_le J x k ω
  let d := Nat.dist x.val k.val
  have bound : (∫ ω,(f k ω)^2 ∂law) ≤ K*(1/2:ℝ)^d := by
    by_cases eq : x=k
    · subst k
      simpa only [d,Nat.dist_self,pow_zero,mul_one,f,spreadBound,ite_true,Real.sq_sqrt (siteLeak_nonneg ..)] using
        (mean_siteLeak J hJ small x)
    · simp only [f,spreadBound,ite_eq_right eq,sq_abs]
      refine (mean_freeRows_sq_off J hJ small x k (Ne.symm eq)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp only [K]
      have p : 0 ≤ spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J := by unfold spinRate spinPrefactor; positivity
      linarith only [p]
  have var := ProbabilityTheory.variance_nonneg (μ := law) (f k)
  rw [ProbabilityTheory.variance_eq_sub (lp k)] at var
  have decay : (1/2:ℝ)^d ≤ ((3/4:ℝ)^d)^2 := by
    rw [← pow_mul,Nat.mul_comm d 2,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply le_of_abs_le
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt K*(3/4:ℝ)^d)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt nn]
  exact (sub_nonneg.mp var).trans (bound.trans (mul_le_mul_of_nonneg_left decay nn))

theorem mean_orbital_amplitude_off {n : ℕ} (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x k : Fin (n+1)) (ne : x≠k) :
    (∫ ω,|freeRows J ω (n+1) x k| ∂law) ≤
      Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^Nat.dist x.val k.val := by
  simpa only [spreadBound,ite_eq_right ne] using mean_spreadBound J hJ small x k

/-- A dimension-independent norm bound that tends to zero with J even for a
nearest-neighbor visit. The observable in the norm contains every spectator. -/
theorem free_frame_single_flip_law {n : ℕ} (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x : Fin (n+1)) :
    let U (ω : Disorder) := spinDressing (n+1) (fun k => -J⁻¹*ω k)
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω, ‖flipPart x (inEigenbasis (U ω) (BoundedMBL.hamiltonian J Δ (n+1) ω))‖ ≤ M ω) ∧
      (∫ ω,M ω ∂law) ≤ flipScale J Δ := by
  intro U
  let K := 32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J
  let f (k : Fin (n+1)) := spreadBound J x k
  have lp (k : Fin (n+1)) : MemLp (f k) 2 law := by
    apply MemLp.of_bound (spreadBound_meas J x k).aestronglyMeasurable 1
    exact ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (spreadBound_nonneg ..)] using spreadBound_le J x k ω
  have fi (k : Fin (n+1)) : Integrable (f k) law := (lp k).integrable (by norm_num)
  refine ⟨fun ω => 4*|Δ| * ∑ k,f k ω,measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => spreadBound_meas J x k),
    (integrable_finsetSum _ fun k _ => fi k).const_mul _,?_,?_⟩
  · intro ω
    let V := freeRows J ω (n+1)
    have unit (i : Fin (n+1)) : ∑ k,(V k i)^2=1 := by
      simpa only [← sq,ite_true] using freeRows_columns J ω i i
    have bound := single_flip_spread J Δ ω (U ω) V (rotation_dressing _) unit (free_diagonal J hJ ω) x
    refine bound.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity))
    have ub : |V x k|≤1 := abs_labeledBasis_le_one _ k x
    by_cases eq : x=k
    · subst k
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ub).trans_eq (by simp [f,spreadBound,siteLeak,V,Matrix.col])
    · have root : Real.sqrt (1-(V x k)^2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (V x k)])
      exact (mul_le_of_le_one_right (abs_nonneg _) root).trans_eq (by simp [f,spreadBound,eq,V])
  · have point (k : Fin (n+1)) := mean_spreadBound J hJ small x k
    rw [integral_const_mul,integral_finsetSum _ fun k _ => fi k]
    have geom := geometric_far (by norm_num : (0:ℝ)≤3/4) (by norm_num) x 0
    have sum : ∑ k : Fin (n+1), (3/4:ℝ)^Nat.dist x.val k.val ≤ 8 := by norm_num at geom; exact geom
    have avg := Finset.sum_le_sum (s := Finset.univ) fun k _ => point k
    rw [← Finset.mul_sum] at avg
    refine (mul_le_mul_of_nonneg_left (avg.trans (mul_le_mul_of_nonneg_left sum (Real.sqrt_nonneg K))) (by positivity)).trans_eq ?_
    unfold flipScale; ring

end BoundedMBL.FreeRotation
