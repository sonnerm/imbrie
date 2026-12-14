import imbrie.ext.bounded_mbl.FreeRotation

/-! # Clifford norm of an orbital residual in the spin representation -/

open MBL Matrix Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

private theorem pauli_anticomm {a b : Fin 3} (h : a≠b) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [pauli,Matrix.mul_apply,Fin.sum_univ_two]

private theorem site_anticomm (i : Fin L) {a b : Fin 3} (h : a≠b) :
    siteOp i (pauli a) * siteOp i (pauli b) = -(siteOp i (pauli b) * siteOp i (pauli a)) := by
  rw [MFI.siteOp_mul_siteOp,MFI.siteOp_mul_siteOp,pauli_anticomm h]
  ext s t; simp [siteOp]; split_ifs <;> simp

private theorem string_anticomm (i : Fin L) {a : Fin 3} (ha : a≠2) (k : ℕ) (hk : k≤L) (hi : i.val<k) :
    siteOp i (pauli a) * jw k = -(jw k * siteOp i (pauli a)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [jw_succ (by omega : k<L)]
    by_cases same : i.val=k
    · subst k
      rw [← mul_assoc,← jw_commute_siteOp le_rfl,mul_assoc,site_anticomm i ha,mul_neg,mul_assoc]
    · have ne : i ≠ (⟨k,by omega⟩ : Fin L) := fun h => same (congrArg Fin.val h)
      rw [← mul_assoc,ih (by omega) (by omega),neg_mul,mul_assoc,siteOp_commute ne,← mul_assoc]

private theorem majorana_anticomm_lt {x y : Fin L} (h : x.val < y.val) {a : Fin 3} (ha : a≠2) (b : Fin 3) :
    majorana a x * majorana b y = -(majorana b y * majorana a x) := by
  have ne : x ≠ y := fun eq => (Nat.ne_of_lt h) (congrArg Fin.val eq)
  have strings : Commute (jw (L := L) x.val) (jw y.val) := Matrix.commute_diagonal _ _
  unfold majorana
  calc
    _ = jw x.val * (siteOp x (pauli a) * jw y.val) * siteOp y (pauli b) := by simp only [mul_assoc]
    _ = -(jw y.val * jw x.val * (siteOp y (pauli b) * siteOp x (pauli a))) := by
      rw [string_anticomm x ha y.val y.isLt.le h,mul_neg,neg_mul,← mul_assoc,
        ← mul_assoc,strings.eq,mul_assoc (jw y.val * jw x.val),siteOp_commute ne, mul_assoc (jw y.val * jw x.val)]
    _ = _ := by rw [mul_assoc (jw y.val),← mul_assoc (jw x.val),jw_commute_siteOp h.le]; simp only [mul_assoc]

/-- Distinct Majorana modes anticommute on the entire spin Hilbert space. -/
theorem majorana_anticomm {a b : Fin 3} (ha : a≠2) (hb : b≠2) (x y : Fin L)
    (distinct : a≠b ∨ x≠y) : majorana a x * majorana b y = -(majorana b y * majorana a x) := by
  rcases lt_trichotomy x y with lt | eq | gt
  · exact majorana_anticomm_lt lt ha b
  · subst y
    have different : a≠b := distinct.resolve_right (not_not.mpr rfl)
    have strip (p q : Fin 3) : majorana p x * majorana q x = siteOp x (pauli p) * siteOp x (pauli q) := by
      unfold majorana
      rw [jw_commute_siteOp (P := pauli p) le_rfl]
      simp only [← mul_assoc]
      rw [mul_assoc (siteOp x (pauli p)) (jw x.val) (jw x.val),jw_mul_self,mul_one]
    rw [strip,strip,site_anticomm x different]
  · rw [majorana_anticomm_lt gt hb a,neg_neg]

/-- The real Majorana mode with orbital coefficients f. -/
def mode (a : Fin 3) (f : Fin L → ℝ) : Op L := ∑ x, (f x:ℂ) • majorana a x

theorem mode_anticomm (a b : Fin 3) (ha : a≠2) (hb : b≠2)
    (f : Fin L → ℝ) (y : Fin L) :
    mode a f * majorana b y + majorana b y * mode a f =
      if a=b then (2*(f y:ℂ)) • (1:Op L) else 0 := by
  have term (x : Fin L) : majorana a x * majorana b y + majorana b y * majorana a x =
      if a=b ∧ x=y then (2:ℂ) • (1:Op L) else 0 := by
    by_cases h : a=b ∧ x=y
    · rcases h with ⟨rfl,rfl⟩
      simp [majorana_mul_self,two_smul]
    · rw [majorana_anticomm ha hb x y (by tauto),ite_eq_right h,neg_add_cancel]
  simp only [mode,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ← Finset.sum_add_distrib,← smul_add,term]
  by_cases eq : a=b <;> simp [eq,smul_ite,smul_smul,mul_comm]

theorem mode_square (a : Fin 3) (ha : a≠2) (f : Fin L → ℝ) :
    mode a f * mode a f = ((∑ x, (f x)^2 : ℝ):ℂ) • (1:Op L) := by
  let M := mode a f
  have twice : M*M + M*M = (2:ℂ) • (((∑ x, (f x)^2 : ℝ):ℂ) • (1:Op L)) := calc
    _ = (∑ x, (f x:ℂ) • (M * majorana a x)) + ∑ x, (f x:ℂ) • (majorana a x * M) := by
      conv_lhs => lhs; rhs; change (∑ x, (f x:ℂ) • majorana a x)
      conv_lhs => rhs; lhs; change (∑ x, (f x:ℂ) • majorana a x)
      simp only [Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
    _ = _ := by
      simp only [← Finset.sum_add_distrib,← smul_add,M,mode_anticomm a a ha ha,ite_true,
        Complex.ofReal_sum,Complex.ofReal_pow,Finset.sum_smul,Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      ring
  ext s t
  have h := congrArg (fun X : Op L => X s t) twice
  change (M*M) s t = _
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h/2

/-- The mode norm is bounded by the Euclidean norm of its orbital, with
the same constant on spin spaces of every dimension. -/
theorem norm_mode_le (a : Fin 3) (ha : a≠2) (f : Fin L → ℝ) :
    ‖mode a f‖ ≤ Real.sqrt (∑ x, (f x)^2) := by
  have self : star (mode a f) = mode a f := by simp [mode,star_sum,star_smul,star_majorana]
  have hs := CStarRing.norm_star_mul_self (x := mode a f)
  rw [self,mode_square a ha,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg (f x))] at hs
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun x _ => sq_nonneg (f x))).mpr
  rw [sq,← hs]
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun x _ => sq_nonneg (f x)) MFI.norm_one_le

private theorem product_comm (A B M : Op L) :
    Anderson.comm (A*B) M = A*(M*B+B*M) - (M*A+A*M)*B := by
  unfold Anderson.comm
  noncomm_ring

private theorem pair_comm_zero (x y : Fin L) (f : Fin L → ℝ) :
    Anderson.comm (majoranaPair x y) (mode 0 f) =
      (2*Complex.I*(f x:ℂ)) • majorana 1 y := by
  rw [majoranaPair,comm_smul,product_comm,mode_anticomm 0 1 (by decide) (by decide),
    mode_anticomm 0 0 (by decide) (by decide)]
  simp only [ite_eq_right (by decide : (0:Fin 3) ≠ 1),ite_true,mul_zero,zero_sub,
    smul_mul_assoc,one_mul,smul_smul,← neg_smul]
  congr 1
  ring

private theorem pair_comm_one (x y : Fin L) (f : Fin L → ℝ) :
    Anderson.comm (majoranaPair x y) (mode 1 f) =
      (-(2*Complex.I*(f y:ℂ))) • majorana 0 x := by
  rw [majoranaPair,comm_smul,product_comm,mode_anticomm 1 1 (by decide) (by decide),
    mode_anticomm 1 0 (by decide) (by decide)]
  simp only [ite_eq_right (by decide : (1:Fin 3) ≠ 0),ite_true,zero_mul,sub_zero,
    mul_smul_comm,mul_one,smul_smul]
  congr 1
  ring

theorem quadratic_comm_mode_zero (K : Matrix (Fin L) (Fin L) ℝ) (f : Fin L → ℝ) :
    Anderson.comm (quadratic K) (mode 0 f) = (2*Complex.I) • mode 1 (Kᵀ *ᵥ f) := by
  simp only [quadratic,comm_sum,comm_smul,pair_comm_zero]
  simp only [mode,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

theorem quadratic_comm_mode_one (K : Matrix (Fin L) (Fin L) ℝ) (f : Fin L → ℝ) :
    Anderson.comm (quadratic K) (mode 1 f) = (-(2*Complex.I)) • mode 0 (K *ᵥ f) := by
  simp only [quadratic,comm_sum,comm_smul,pair_comm_one]
  simp only [mode,Matrix.mulVec,dotProduct,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  ring

/-- Spin Z associated to a real unit orbital. -/
def orbitalZ (f : Fin L → ℝ) : Op L := (-Complex.I) • (mode 0 f * mode 1 f)

private theorem mode_residual (a : Fin 3) (f v : Fin L → ℝ) (E : ℝ) :
    mode a v = mode a (fun i => v i-E*f i) + (E:ℂ) • mode a f := by
  simp only [mode,Finset.smul_sum,← Finset.sum_add_distrib,Complex.ofReal_sub,Complex.ofReal_mul,
    sub_smul,smul_smul,sub_add_cancel]

/-- The spin conservation equation for a trial orbital involves only its
one-particle residual. The energy E cancels on the full spin space. -/
theorem orbital_commutator (K : Matrix (Fin L) (Fin L) ℝ) (symm : Kᵀ=K)
    (f : Fin L → ℝ) (E : ℝ) :
    let r := fun i => (K *ᵥ f) i - E*f i
    Anderson.comm (quadratic K) (orbitalZ f) =
      (2:ℂ) • (mode 1 r * mode 1 f - mode 0 f * mode 0 r) := by
  let r := fun i => (K *ᵥ f) i - E*f i
  have leibniz (A B H : Op L) :
      Anderson.comm H (A*B) = Anderson.comm H A * B + A * Anderson.comm H B := by
    unfold Anderson.comm; noncomm_ring
  have scalar (t : ℂ) (A H : Op L) :
      Anderson.comm H (t • A) = t • Anderson.comm H A := by
    unfold Anderson.comm; rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [orbitalZ,scalar,leibniz,quadratic_comm_mode_zero,quadratic_comm_mode_one,symm,
    mode_residual 1 f (K *ᵥ f) E,mode_residual 0 f (K *ᵥ f) E]
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,smul_add,smul_smul,
    mode_square 0 (by decide),mode_square 1 (by decide),smul_sub]
  match_scalars <;> ring_nf <;> norm_num

/-- For a normalized orbital the full spin commutator costs at most four
times its Euclidean eigenvector residual, uniformly in the volume. -/
theorem orbital_error (K : Matrix (Fin L) (Fin L) ℝ) (symm : Kᵀ=K)
    (f : Fin L → ℝ) (unit : ∑ x, (f x)^2=1) (E : ℝ) :
    ‖Anderson.comm (quadratic K) (orbitalZ f)‖ ≤
      4*Real.sqrt (∑ i, ((K *ᵥ f) i-E*f i)^2) := by
  let r := fun i => (K *ᵥ f) i-E*f i
  let err := Real.sqrt (∑ i, (r i)^2)
  have hf (a : Fin 3) (ha : a≠2) : ‖mode a f‖ ≤ 1 := by
    simpa [unit] using norm_mode_le a ha f
  have first : ‖mode 1 r * mode 1 f‖ ≤ err := (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hf 1 (by decide))).trans (norm_mode_le 1 (by decide) r))
  have second : ‖mode 0 f * mode 0 r‖ ≤ err := (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hf 0 (by decide))).trans (norm_mode_le 0 (by decide) r))
  rw [orbital_commutator K symm f E,norm_smul]
  change ‖(2:ℂ)‖ * ‖mode 1 r * mode 1 f - mode 0 f * mode 0 r‖ ≤ 4*err
  norm_num
  linarith only [norm_sub_le (mode 1 r * mode 1 f) (mode 0 f * mode 0 r),first,second]

end BoundedMBL.FreeRotation
