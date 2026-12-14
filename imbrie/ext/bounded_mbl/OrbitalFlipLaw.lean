import imbrie.ext.bounded_mbl.OrbitalFlipTail
import imbrie.ext.bounded_mbl.OneSpinExcursion

/-! # Disorder-averaged long transitions of XXZ in its free eigenbasis -/

open MBL Matrix Anderson MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

private def fields (J : ℝ) (ω : Disorder) (k : ℕ) := -J⁻¹*ω k

def amplitude (J : ℝ) (i k : Fin L) (ω : Disorder) :=
  |labeledBasis (fun j : Fin L => fields J ω j.val) k i|

def orbitalTail (J : ℝ) (i : Fin L) (r : ℕ) (ω : Disorder) :=
  ∑ k ∈ outside i r, amplitude J i k ω

theorem measurable_amplitude (J : ℝ) (i k : Fin L) : Measurable (amplitude J i k) := by
  have mf : Measurable (fields J) := by unfold fields; fun_prop
  exact (measurable_abs_labeledBasis k i).comp mf

theorem integrable_amplitude (J : ℝ) (i k : Fin L) : Integrable (amplitude J i k) law := by
  apply (integrable_const (μ := law) (1:ℝ)).mono' (measurable_amplitude J i k).aestronglyMeasurable
  filter_upwards with ω
  simpa only [amplitude,Real.norm_eq_abs,abs_abs] using
    abs_labeledBasis_le_one (fun j : Fin L => fields J ω j.val) k i

private theorem orbitalTail_mean (J : ℝ) (hJ : J≠0) {ρ : ℝ} (lo : 1/2 ≤ ρ) (hi : ρ<1)
    (disorder : spinRate J ≤ ρ^4) (i : Fin L) (r : ℕ) :
    (∫ ω, orbitalTail J i r ω ∂law) ≤ (4*Real.sqrt (spinPrefactor J 0)*(1-ρ^4)⁻¹)*(2*ρ^r*(1-ρ)⁻¹) := by
  let v (ω : Disorder) (k : Fin L) := fields J ω k.val
  have mv : Measurable v := by unfold v fields; fun_prop
  let A := spinPrefactor J 0
  have ha : 0≤A := by dsimp [A,spinPrefactor]; positivity
  have hρ : 0≤ρ := by linarith
  have hfour : ρ^4<1 := pow_lt_one₀ hρ hi (by decide)
  let B := 4*Real.sqrt A*(1-ρ^4)⁻¹
  have hb : 0≤B := mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hfour.le))
  have decay (i k : Fin L) :
      (∫ ω, (weightsOfBasis (eigenbasis (v ω))).overlap i k ∂law) ≤ A*(ρ^4)^Nat.dist i.val k.val := by
    have h := spin_overlap_decay J 0 hJ 0 i k
    simp only [spinMass,spinPotential,zero_add,mul_zero,zero_mul,add_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ disorder _) ha)
    unfold spinRate; positivity
  unfold orbitalTail
  rw [integral_finsetSum _ fun k _ => integrable_amplitude J i k]
  have sub : outside i r ⊆ Finset.univ.filter (fun k : Fin L => r ≤ Nat.dist i.val k.val) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.le⟩
  calc
    _ ≤ ∑ k ∈ outside i r, B*ρ^Nat.dist i.val k.val := Finset.sum_le_sum fun k _ => by
      change (∫ ω, |labeledBasis (v ω) k i| ∂law) ≤ (4*Real.sqrt A*(1-ρ^4)⁻¹)*ρ^Nat.dist i.val k.val
      simpa only [Nat.dist_comm k.val i.val] using mean_abs_geometric law v mv ha lo hi decay k i
    _ ≤ B*(2*ρ^r*(1-ρ)⁻¹) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun k _ _ => pow_nonneg hρ _)).trans (geometric_far hρ hi i r)) hb

theorem free_diagonal (J : ℝ) (hJ : J≠0) (ω : Disorder) :
    (inEigenbasis (spinDressing L (fun k => -J⁻¹*ω k)) (BoundedMBL.hamiltonian J 0 L ω)).IsDiag := by
  change (inEigenbasis (spinDressing L (fields J ω)) _).IsDiag
  unfold inEigenbasis
  rw [free_ham hJ ω,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,mul_one,(spinDressing L (fields J ω)).property.2]
  change (_ • ((spinDressing L (fields J ω):Op L)*spinFamily L (fields J ω)*star (spinDressing L (fields J ω):Op L))+
    _ • (1:Op L)).IsDiag
  rw [spin_diagonalization]
  exact ((Matrix.isDiag_diagonal _).smul _).add (Matrix.isDiag_one.smul _)

theorem exact_frame_bound (J Δ : ℝ) (hJ : J≠0) (ω : Disorder) {n : ℕ} (x y : Fin (n+1))
    (r : ℕ) (far : 2*r+1 < Nat.dist x.val y.val) :
    let U := spinDressing (n+1) (fields J ω)
    ‖flipPart x (flipPart y (inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω)))‖ ≤
      4*|Δ| * (orbitalTail J x r ω+orbitalTail J y r ω) := by
  intro U
  let v (j : Fin (n+1)) := fields J ω j.val
  let V := (labeledBasis v)ᵀ
  have normCol (i : Fin (n+1)) : ∑ k,(V k i)^2=1 := by
    simpa [V,sq] using labeledBasis_row_orthogonal v i i
  have bound := interaction_two_flip_tail J Δ ω U V (rotation_dressing v) normCol x y r far
  let H₀ := inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)
  have diag : H₀.IsDiag := free_diagonal J hJ ω
  have same (A : Op (n+1)) : flipPart y (A-H₀)=flipPart y A := by
    ext s t
    by_cases h : s y=t y
    · simp [flipPart_apply,h]
    · have ne : s≠t := fun e => h (congrFun e y)
      simp [flipPart_apply,h,diag ne]
  change ‖flipPart x (flipPart y (_-H₀))‖ ≤ _ at bound
  rwa [same] at bound

/-- A measurable exponentially small majorant for the norm of the entire
part of the XXZ Hamiltonian that flips x and y in its exact free eigenbasis.
The same majorant covers all spectators and every particle sector. -/
theorem free_frame_two_flip_law (J Δ : ℝ) (hJ : J≠0) {ρ : ℝ} (lo : 1/2 ≤ ρ) (hi : ρ<1)
    (disorder : spinRate J ≤ ρ^4) {n : ℕ} (x y : Fin (n+1)) (r : ℕ)
    (far : 2*r+1 < Nat.dist x.val y.val) :
    let U (ω : Disorder) := spinDressing (n+1) (fun k => -J⁻¹*ω k)
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω, ‖flipPart x (flipPart y (inEigenbasis (U ω) (BoundedMBL.hamiltonian J Δ (n+1) ω)))‖ ≤ M ω) ∧
      (∫ ω, M ω ∂law) ≤ 64*|Δ| * Real.sqrt (spinPrefactor J 0)*(1-ρ^4)⁻¹*(1-ρ)⁻¹*ρ^r := by
  intro U
  have tm (i : Fin (n+1)) : Measurable (orbitalTail J i r) :=
    Finset.measurable_fun_sum _ fun k _ => measurable_amplitude J i k
  have ti (i : Fin (n+1)) : Integrable (orbitalTail J i r) law :=
    integrable_finsetSum _ fun k _ => integrable_amplitude J i k
  refine ⟨fun ω => 4*|Δ| * (orbitalTail J x r ω+orbitalTail J y r ω),
    measurable_const.mul ((tm x).add (tm y)),((ti x).add (ti y)).const_mul _,
    fun ω => exact_frame_bound J Δ hJ ω x y r far,?_⟩
  rw [integral_const_mul,integral_add (ti x) (ti y)]
  have bound (i : Fin (n+1)) := orbitalTail_mean J hJ lo hi disorder i r
  refine (mul_le_mul_of_nonneg_left (add_le_add (bound x) (bound y)) (by positivity)).trans_eq ?_
  ring

end BoundedMBL.FreeRotation
