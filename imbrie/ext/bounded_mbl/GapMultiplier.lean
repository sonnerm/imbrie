import imbrie.ext.bounded_mbl.SpectralComparison

/-! # Inverting the off-diagonal commutator of separated real levels -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

private theorem sum_one_side {n : Type*} [DecidableEq n] (s : Finset n) (v : n → ℝ)
    (hv : ∀ a ∈ s, 1 ≤ v a) (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ |v a-v b|) :
    ∑ a ∈ s, ((v a)^2)⁻¹ ≤ 2 := by
  let f (a : n) := ⌊v a⌋₊
  have hf (a : n) (ha : a ∈ s) : 0 < f a := Nat.floor_pos.mpr (hv a ha)
  have hinj : Set.InjOn f s := by
    intro a ha b hb he
    by_contra hne
    have h1 := Nat.floor_le (show 0 ≤ v a by linarith [hv a ha])
    have h2 := Nat.floor_le (show 0 ≤ v b by linarith [hv b hb])
    have h3 := Nat.lt_floor_add_one (v a)
    have h4 := Nat.lt_floor_add_one (v b)
    change ⌊v a⌋₊ = ⌊v b⌋₊ at he
    rw [he] at h1 h3
    exact (not_lt_of_ge (hsep a ha b hb hne)) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  let image := s.image f
  let N := image.sup id + 1
  have hsub : image ⊆ Finset.Ioo 0 N := by
    intro k hk
    have ltN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ioo.mpr ⟨hf a ha,ltN⟩
  calc
    _ ≤ ∑ a ∈ s, (((f a : ℕ) : ℝ)^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro a ha
      have hpos : 0 < (f a : ℝ) := by exact_mod_cast hf a ha
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hpos.le (Nat.floor_le (by linarith [hv a ha])) _
    _ = ∑ k ∈ image, ((k : ℝ)^2)⁻¹ := by unfold image; rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ Finset.Ioo 0 N, ((k : ℝ)^2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := by simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 N)

private theorem inverse_gap_row {n : Type*} [Fintype n] [DecidableEq n] (e : n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ i j, i ≠ j → δ ≤ |e i-e j|) (i : n) :
    ∑ j, ((δ/(e i-e j))^2) ≤ 4 := by
  let v (j : n) := (e i-e j)/δ
  let s := Finset.univ.filter fun j => 1 ≤ v j
  let t := Finset.univ.filter fun j => 1 ≤ -v j
  have hsep (a b : n) (hab : a ≠ b) : 1 ≤ |v a-v b| := by
    rw [show v a-v b = (e b-e a)/δ by dsimp [v]; ring,abs_div,abs_of_pos hδ,le_div_iff₀ hδ,one_mul]
    exact hg b a hab.symm
  have h1 := sum_one_side s v (fun _ h => (Finset.mem_filter.mp h).2) (fun a _ b _ => hsep a b)
  have h2 := sum_one_side t (fun j => -v j) (fun _ h => (Finset.mem_filter.mp h).2) (fun a _ b _ hab => by
    rw [show -v a - -v b = v b-v a by ring]; exact hsep b a hab.symm)
  have eq : ∑ j, ((δ/(e i-e j))^2) = ∑ j, ((v j)^2)⁻¹ := by
    simp only [v,← inv_pow,inv_div]
  rw [eq]
  have split : Finset.univ.erase i = s ∪ t := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,s,t,Finset.mem_filter,true_and]
    constructor
    · intro hne
      have hh := hg i j hne.symm
      rcases le_total (e j) (e i) with h | h
      · left; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh; exact (one_le_div hδ).mpr hh
      · right; rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
        simpa only [v,neg_div] using (one_le_div hδ).mpr hh
    · rintro (h | h) he <;> subst j <;> norm_num [v] at h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),split]
  have hdis : Disjoint s t := Finset.disjoint_left.mpr (by
    intro j hj hk
    have a := (Finset.mem_filter.mp hj).2
    have b := (Finset.mem_filter.mp hk).2
    change 1 ≤ v j at a
    change 1 ≤ -v j at b
    linarith)
  rw [Finset.sum_union hdis]
  simp only [neg_sq] at h2
  have hzero : v i = 0 := by simp [v]
  rw [hzero]; norm_num; linarith

/-- A matrix whose entries are a Schur product has operator norm bounded by
the maximum Euclidean row norm of the first factor times the operator norm
of the second factor. The estimate is independent of the matrix size. -/
theorem norm_schur_of_row_sq {n : Type*} [Fintype n] [DecidableEq n] (M R : Matrix n n ℂ)
    (weight : n → n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ i, ∑ j, (weight i j)^2 ≤ c^2)
    (hm : ∀ i j, ‖M i j‖ = weight i j * ‖R i j‖) : ‖M‖ ≤ c*‖R‖ := by
  rw [Matrix.cstar_norm_def M]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have row (i : n) :
      ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i‖^2 ≤ c^2 * ∑ j, ‖R i j‖^2 * ‖x j‖^2 := by
    have he : (toEuclideanCLM (n := n) (𝕜 := ℂ) M x) i = ∑ j, M i j * x j := by
      rw [ofLp_toEuclideanCLM]; rfl
    rw [he]
    calc
      _ ≤ (∑ j, ‖M i j * x j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
      _ = (∑ j, weight i j * (‖R i j‖ * ‖x j‖))^2 := by simp only [norm_mul,hm,mul_assoc]
      _ ≤ (∑ j, (weight i j)^2) * ∑ j, (‖R i j‖ * ‖x j‖)^2 := Finset.sum_mul_sq_le_sq_mul_sq ..
      _ ≤ _ := by simp only [mul_pow]; exact mul_le_mul_of_nonneg_right (hw i) (by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ i, c^2 * ∑ j, ‖R i j‖^2 * ‖x j‖^2 := Finset.sum_le_sum fun i _ => row i
    _ = c^2 * ∑ j, (∑ i, ‖R i j‖^2) * ‖x j‖^2 := by rw [← Finset.mul_sum,Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ c^2 * ∑ j, ‖R‖^2 * ‖x j‖^2 := by gcongr with j; exact column_sq_le R j
    _ = _ := by rw [← Finset.mul_sum,EuclideanSpace.norm_eq x]; simp only [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]; ring

/-- Only energy differences inside one spectator sector enter its Schur
multiplier. The bound is uniform over the number and size of the sectors. -/
theorem norm_sector_multiplier {n σ : Type*} [Fintype n] [DecidableEq n]
    (label : n → σ) (e : n → ℝ) {g v : ℝ} (hg : 0 < g) (hv : 0 ≤ v)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e i-e j|)
    (f : n → n → ℝ) (far : ∀ i j, label i ≠ label j → f i j = 0)
    (near : ∀ i j, label i = label j → |f i j| ≤ v*|(e i-e j)⁻¹|)
    (R : Matrix n n ℂ) :
    ‖Matrix.of (fun i j => (f i j : ℂ)*R i j)‖ ≤ (v*(2/g))*‖R‖ := by
  classical
  apply norm_schur_of_row_sq _ R (fun i j => |f i j|) (by positivity)
  · intro i
    let p (j : n) := label i = label j
    have row := inverse_gap_row (fun j : Subtype p => e j) hg
      (fun j k ne => sep j k (fun h => ne (Subtype.ext h)) (j.2.symm.trans k.2)) (⟨i,rfl⟩ : Subtype p)
    have inv : ∑ j : Subtype p, |(e i-e j)⁻¹|^2 ≤ (2/g)^2 := by
      simp only [div_eq_mul_inv,mul_pow,← Finset.mul_sum] at row
      rw [div_pow,le_div_iff₀ (by positivity)]
      simp only [sq_abs]
      nlinarith only [row]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have out (j : {j // ¬p j}) : |f i j|^2=0 := by simp [far i j j.2]
    simp only [out,Finset.sum_const_zero,add_zero]
    calc
      _ ≤ ∑ j : Subtype p, (v*|(e i-e j)⁻¹|)^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (near i j j.2) _
      _ = v^2 * ∑ j : Subtype p, |(e i-e j)⁻¹|^2 := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left inv (sq_nonneg _)
  · intro i j; simp [Complex.norm_real,Real.norm_eq_abs]

/-- A real spectrum with minimum separation `δ` admits a dimension-independent
bound on the off-diagonal part in terms of its commutator with the diagonal. -/
theorem norm_offdiag_le_commutator {n : Type*} [Fintype n] [DecidableEq n] (e : n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg : ∀ i j, i ≠ j → δ ≤ |e i-e j|) (X : Matrix n n ℂ) :
    ‖X-diagonal X.diag‖ ≤ (2/δ)*‖diagonal (fun j => (e j : ℂ))*X - X*diagonal (fun j => (e j : ℂ))‖ := by
  let D := diagonal (fun j => (e j : ℂ))
  let R := D*X-X*D
  apply norm_schur_of_row_sq _ R (fun i j => |(e i-e j)⁻¹|) (by positivity)
  · intro i
    have h := inverse_gap_row e hδ hg i
    simp only [div_eq_mul_inv,mul_pow,inv_pow,← Finset.mul_sum] at h
    simp only [sq_abs,inv_pow,div_pow]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · intro i j
    by_cases he : i = j
    · subst j; simp [R,D]
    · have hne : e i-e j ≠ 0 := fun h => by simpa [h] using hδ.trans_le (hg i j he)
      have hR : R i j = ((e i-e j : ℝ) : ℂ)*X i j := by
        simp only [R,D,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]; ring
      rw [hR,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne),one_mul]
      simp [he]

end BoundedMBL
