import imbrie.ext.bounded_mbl.ActiveGapMultiplier
import imbrie.ext.bounded_mbl.ExactCutRepair

/-! # Ratio control of the generator in operator norm -/

open MBL MBL.Imbrie Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

/-- The weighted Schur test for a matrix with symmetric entry magnitudes. -/
theorem norm_of_weighted_ratio_rows {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (p : n → ℝ) (hp : ∀ i, 0<p i) {c : ℝ} (hc : 0≤c)
    (symm : ∀ i j, ‖M i j‖=‖M j i‖)
    (rows : ∀ i, (∑ j, ‖M i j‖*p j) ≤ c*p i) : ‖M‖≤c := by
  have row (i) : (∑ j, ‖M i j‖*p j/p i)≤c := by
    rw [← Finset.sum_div]; exact (div_le_iff₀ (hp i)).mpr (rows i)
  rw [Matrix.cstar_norm_def M]
  apply ContinuousLinearMap.opNorm_le_bound _ hc; intro x
  have point (i) : ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i‖^2 ≤
      c*∑ j, (‖M i j‖*p i/p j)*‖x j‖^2 := by
    have eq : (toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i = ∑ j, M i j*x j := by
      rw [ofLp_toEuclideanCLM]; rfl
    rw [eq]
    calc
      _ ≤ (∑ j, ‖M i j*x j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
      _ ≤ (∑ j, ‖M i j‖*p j/p i)*(∑ j, (‖M i j‖*p i/p j)*‖x j‖^2) := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        · intro j _; positivity [hp i,hp j]
        · intro j _; positivity [hp i,hp j]
        · intro j _; rw [norm_mul]; apply le_of_eq; field_simp [(hp i).ne',(hp j).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (row i) (Finset.sum_nonneg fun j _ => by positivity [hp i,hp j])
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ i, c*∑ j, (‖M i j‖*p i/p j)*‖x j‖^2 := Finset.sum_le_sum fun i _ => point i
    _ = c*∑ j, (∑ i, ‖M j i‖*p i/p j)*‖x j‖^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]; congr 1
      apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [symm i j]
    _ ≤ c*∑ j, c*‖x j‖^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (row j) (sq_nonneg _)) hc
    _ = _ := by rw [← Finset.mul_sum,EuclideanSpace.norm_eq x,mul_pow,Real.sq_sqrt (by positivity)]; ring

/-- The test pays the sum of actual ratios in a row, with freely chosen positive
label weights. Hermiticity supplies the corresponding column estimate. -/
theorem swGenerator_ratio_rows {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (V : Matrix n n ℂ) (herm : V.IsHermitian)
    (p : n → ℝ) (hp : ∀ i, 0<p i) {c : ℝ} (hc : 0≤c)
    (rows : ∀ i, (∑ j, (‖V i j‖/|e i-e j|)*p j) ≤ c*p i) :
    ‖swGenerator e V‖≤c := by
  have amp (i j) : ‖swGenerator e V i j‖=‖V i j‖/|e i-e j| := by
    simp only [swGenerator,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,div_eq_mul_inv,mul_comm]
  apply norm_of_weighted_ratio_rows _ p hp hc
  · intro i j; rw [amp,amp,abs_sub_comm]
    have he := congrArg norm (herm.apply i j)
    simpa only [norm_star] using congrArg (fun z : ℝ => z/|e j-e i|) he.symm
  · simpa only [amp] using rows

/-- A ratio bound with at most k nonzero transitions per row costs at most k
in operator norm, independent of the dimension of the spectator space. -/
theorem swGenerator_ratio_menu {n : Type*} [Fintype n] [DecidableEq n]
    (e : n → ℝ) (V : Matrix n n ℂ) (herm : V.IsHermitian) (menu : n → Finset n)
    (off : ∀ i j, j∉menu i → V i j=0) (k : ℕ) (size : ∀ i, (menu i).card≤k)
    {r : ℝ} (hr : 0≤r) (pass : ∀ i j, j∈menu i → ‖V i j‖≤r*|e i-e j|) :
    ‖swGenerator e V‖≤k*r := by
  apply swGenerator_ratio_rows e V herm (fun _ => 1) (by simp) (by positivity)
  intro i
  simp only [mul_one]
  calc
    _ = ∑ j∈menu i, ‖V i j‖/|e i-e j| := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ out; simp [off i j out]
    _ ≤ ∑ _j∈menu i, r := by
      apply Finset.sum_le_sum; intro j hj
      by_cases z : e i-e j=0
      · simp [z,hr]
      · exact (div_le_iff₀ (abs_pos.mpr z)).mpr (pass i j hj)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast size i

/-- Local spin support alone costs at most an exponential in the degree.
If a degree-d term touches at most u*d sites, accepting ratios ρ^d
bounds its operator norm by (2^u ρ)^d, uniformly in chain length. -/
theorem supported_degree_ratio_norm {L : ℕ} (S : Finset (Fin L)) (e : Config L → ℝ)
    (V : Op L) (herm : V.IsHermitian) (loc : MFI.SupportedOn S V)
    (u d : ℕ) (size : S.card≤u*d) {ρ : ℝ} (hr : 0≤ρ)
    (pass : ∀ s t, ‖V s t‖≤ρ^d*|e s-e t|) :
    ‖swGenerator e V‖≤((2:ℝ)^u*ρ)^d := by
  classical
  let m (s : Config L) := Finset.univ.filter fun t : Config L => ∀ j∉S, s j=t j
  have off (s t : Config L) (out : t∉m s) : V s t=0 := by
    have miss : ¬∀ j∉S, s j=t j := fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push Not at miss
    obtain ⟨j,hj,ne⟩ := miss
    exact HeavyTail.apply_eq_zero_of_commute_z _ j ((loc j hj (pauli 2)).symm) s t ne
  have card (s) : (m s).card≤2^(u*d) := (card_agree_outside S s _ fun _ ht => (Finset.mem_filter.mp ht).2).trans
    (Nat.pow_le_pow_right (by decide) size)
  have bound := swGenerator_ratio_menu e V herm m off _ card (pow_nonneg hr d) (fun s t _ => pass s t)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_pow] using bound

/-- The physical XX+YY bond reaches only the label obtained by swapping its
two spins. Hence its actual ratio controls its full operator norm exactly
at the same threshold, including all spectator configurations. -/
theorem bare_bond_ratio_norm {L : ℕ} (J : ℝ) (j : Fin L) (e : Config L → ℝ) {r : ℝ} (hr : 0≤r)
    (pass : ∀ s t, ‖cutBond J 0 j s t‖≤r*|e s-e t|) : ‖swGenerator e (cutBond J 0 j)‖≤r := by
  classical
  by_cases valid : j.val+1<L
  · let d : Fin L := ⟨j.val+1,valid⟩
    have ne : j≠d := by intro eq; have := congrArg Fin.val eq; dsimp [d] at this; omega
    let m (s : Config L) : Finset (Config L) := {s ∘ Equiv.swap j d}
    have off (s t : Config L) (out : t∉m s) : cutBond J 0 j s t=0 := by
      have zero : hop j d s t=0 := by
        by_contra nz
        exact out (Finset.mem_singleton.mpr (hop_labels j d ne s t nz).2)
      simp only [cutBond,valid,↓reduceDIte,Complex.ofReal_zero,zero_smul,add_zero,Matrix.smul_apply,smul_eq_mul]
      change (J:ℂ)*hop j d s t=0
      rw [zero,mul_zero]
    simpa using swGenerator_ratio_menu e _ (cutBond_isHermitian J 0 j) m off 1
      (fun s => by simp [m]) hr (fun s t _ => pass s t)
  · have zero : cutBond J 0 j=0 := by simp [cutBond,valid]
    have van : swGenerator e (cutBond J 0 j)=0 := by ext s t; simp [zero,swGenerator]
    simpa only [van,norm_zero] using hr

namespace RatioStar

def energy {N : ℕ} : Option (Fin N) → ℝ
  | none => 1
  | some _ => 0

def source (N : ℕ) : Matrix (Option (Fin N)) (Option (Fin N)) ℂ := Matrix.of fun i j =>
  match i,j with
  | none,some _ | some _,none => 1
  | _,_ => 0

theorem hermitian (N : ℕ) : (source N).IsHermitian := by
  ext i j; cases i <;> cases j <;> simp [source,conjTranspose_apply]

theorem pass (N : ℕ) (i j : Option (Fin N)) : ‖source N i j‖≤1*|energy i-energy j| := by
  cases i <;> cases j <;> norm_num [source,energy]

/-- The center column has N entries of magnitude one. This holds despite a
unit gap at every active source entry and a Hermitian source. -/
theorem lower (N : ℕ) : Real.sqrt N ≤ ‖swGenerator energy (source N)‖ := by
  have col := column_sq_le (swGenerator energy (source N)) none
  have size : (∑ i, ‖swGenerator energy (source N) i none‖^2)=(N:ℝ) := by
    simp [Fintype.sum_option,swGenerator,source,energy]
  rw [size] at col
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,col⟩

/-- The weighted row bound is attained, with center weight √N and leaf
weights one. -/
theorem exact_norm (N : ℕ) : ‖swGenerator energy (source N)‖=Real.sqrt N := by
  apply le_antisymm _ (lower N)
  cases N with
  | zero =>
    have van : swGenerator energy (source 0)=0 := by
      ext i j; cases i with
      | some u => exact Fin.elim0 u
      | none =>
        cases j with
        | some u => exact Fin.elim0 u
        | none => simp [swGenerator,energy,source]
    rw [van,norm_zero,Nat.cast_zero,Real.sqrt_zero]
  | succ k =>
    let p : Option (Fin (k+1)) → ℝ := fun i => match i with
      | none => Real.sqrt (k+1:ℕ)
      | some _ => 1
    have pos : (0:ℝ)<(k+1:ℕ) := by positivity
    apply swGenerator_ratio_rows energy _ (hermitian _) p (fun i => by cases i <;> simp [p]; positivity)
      (Real.sqrt_nonneg _)
    intro i; cases i with
    | none =>
      rw [Fintype.sum_option]; simp [source,energy,p,← sq,Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1)]
    | some j => simp [Fintype.sum_option,source,energy,p]

/-- No universal constant takes a unit threshold on each passing ratio to a
uniform operator-norm bound, even for Hermitian sources. -/
theorem unbounded (C : ℝ) : ∃ N : ℕ, (source N).IsHermitian ∧
    (∀ i j, ‖source N i j‖≤|energy i-energy j|) ∧ C<‖swGenerator energy (source N)‖ := by
  obtain ⟨N,h⟩ := exists_nat_gt (C^2)
  refine ⟨N,hermitian N,fun i j => by simpa using pass N i j,?_⟩
  rw [exact_norm]
  by_cases sign : 0≤C
  · exact (Real.lt_sqrt sign).mpr h
  · exact (lt_of_not_ge sign).trans_le (Real.sqrt_nonneg _)

end RatioStar
end BoundedMBL
