import imbrie.ext.bounded_mbl.Model
import imbrie.ext.properties.light_cone.LightCone
import imbrie.ext.anderson.SpinLocality

/-! # Rotating the free spin Hamiltonian by its orbital matrix -/

open MBL Matrix Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

def majoranaPair (x y : Fin L) : Op L :=
  (-Complex.I) • (majorana 0 x * majorana 1 y)

/-- Real hopping coefficients in the Majorana representation, with on-site
fields on the diagonal. -/
def quadratic (K : Matrix (Fin L) (Fin L) ℝ) : Op L :=
  ∑ x, ∑ y, (K x y : ℂ) • majoranaPair x y

private theorem pair_self (x : Fin L) : majoranaPair x x = siteOp x (pauli 2) :=
  (siteOp_pauli_two_eq x).symm

private theorem adjacent_products (x : Fin L) (hx : x.val+1 < L) :
    let y : Fin L := ⟨x.val+1,hx⟩
    majoranaPair x y + majoranaPair y x = -hop x y := by
  let y : Fin L := ⟨x.val+1,hx⟩
  have ne : x ≠ y := by intro eq; have := congrArg Fin.val eq; dsimp [y] at this; omega
  have same (a : Fin 3) : jw x.val * siteOp x (pauli a) * jw x.val = siteOp x (pauli a) := by
    rw [jw_commute_siteOp le_rfl, mul_assoc, jw_mul_self, mul_one]
  have strip (a b : Fin 3) :
      majorana a x * majorana b y = siteOp x (pauli a * pauli 2) * siteOp y (pauli b) := by
    unfold majorana
    rw [show y.val=x.val+1 from rfl, jw_succ x.isLt, ← MFI.siteOp_mul_siteOp]
    change _ = (siteOp x (pauli a) * siteOp x (pauli 2)) * siteOp y (pauli b)
    simp only [← mul_assoc, same]
  have reverse : majorana 0 y * majorana 1 x = star (majorana 1 x * majorana 0 y) := by
    rw [star_mul,star_majorana,star_majorana]
  have xz : pauli 0 * pauli 2 = (-Complex.I) • pauli 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have yz : pauli 1 * pauli 2 = Complex.I • pauli 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  change majoranaPair x y + majoranaPair y x = _
  simp only [majoranaPair,reverse,strip,xz,yz,siteOp_smul,smul_mul_assoc,star_smul,star_mul,
    star_siteOp,star_pauli,Complex.star_def,Complex.conj_I,smul_smul]
  rw [siteOp_commute ne.symm]
  simp [hop,neg_add_rev,y]

/-- The orbital matrix of the physical free chain in the normalization of
`quadratic`. A bond has coefficient `-J` in each orientation. -/
def chainMatrix (J : ℝ) (ω : Disorder) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  ∑ x : Fin L, (Matrix.single x x (ω x.val) +
    if hx : x.val+1 < L then
      let y : Fin L := ⟨x.val+1,hx⟩
      Matrix.single x y (-J) + Matrix.single y x (-J)
    else 0)

private theorem quadratic_single (x y : Fin L) (t : ℝ) :
    quadratic (Matrix.single x y t) = (t:ℂ) • majoranaPair x y := by
  classical
  simp [quadratic, Matrix.single, ite_smul,ite_and]

private theorem quadratic_add (K T : Matrix (Fin L) (Fin L) ℝ) :
    quadratic (K+T) = quadratic K + quadratic T := by
  simp [quadratic,add_smul,Finset.sum_add_distrib]

theorem quadratic_chainMatrix (J : ℝ) (ω : Disorder) (L : ℕ) :
    quadratic (chainMatrix J ω L) = BoundedMBL.hamiltonian J 0 L ω := by
  have sumMap (s : Finset (Fin L)) (K : Fin L → Matrix (Fin L) (Fin L) ℝ) :
      quadratic (∑ i ∈ s, K i) = ∑ i ∈ s, quadratic (K i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [quadratic]
    | insert i s hi ih => simp [hi,quadratic_add,ih]
  unfold chainMatrix BoundedMBL.hamiltonian chainHam
  rw [sumMap]
  apply Finset.sum_congr rfl
  intro x _
  rw [quadratic_add,quadratic_single,pair_self]
  congr 1
  split_ifs with hx
  · rw [quadratic_add,quadratic_single,quadratic_single,← smul_add,adjacent_products]
    simp
  · simp [quadratic]

/-- Conjugation of the full spin Hamiltonian uses ordinary matrix
multiplication on the orbital coefficients. -/
theorem rotate_quadratic {U : unitaryGroup (Config L) ℂ} {V : Matrix (Fin L) (Fin L) ℝ}
    (rot : Rotation (U:Op L) V) (K : Matrix (Fin L) (Fin L) ℝ) :
    MBL.Imbrie.inEigenbasis U (quadratic K) = quadratic (V*K*Vᵀ) := by
  let e := Unitary.conjStarAlgAut ℂ (Op L) U
  change e (quadratic K) = _
  have transformed (a : Fin 3) (ha : a≠2) (x : Fin L) :
      e (majorana a x) = ∑ z, (V z x:ℂ) • majorana a z := rot.maj a ha x
  have exchange (f : Fin L → Fin L → Fin L → Fin L → Op L) :
      (∑ x, ∑ y, ∑ u, ∑ v, f x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
    let F (p q : Fin L × Fin L) := f p.1 p.2 q.1 q.2
    simpa only [Fintype.sum_prod_type,F] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := F))
  unfold quadratic majoranaPair
  simp only [map_sum,map_smul,map_mul,transformed 0 (by decide),transformed 1 (by decide),
    Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,smul_mul_assoc,mul_smul_comm,
    Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,smul_smul]
  rw [exchange,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

private theorem pair_commute_z (i x y : Fin L) (hx : x ≠ i) (hy : y ≠ i) :
    Commute (majoranaPair x y) (siteOp i (pauli 2)) := by
  have each (a : Fin 3) (k : Fin L) (hk : k ≠ i) :
      Commute (majorana a k) (siteOp i (pauli 2)) := by
    apply Commute.mul_left
    · rw [jw,siteOp_pauli_two]
      exact Matrix.commute_diagonal _ _
    · exact siteOp_commute hk _ _
  exact ((each 0 x hx).mul_left (each 1 y hy)).smul_left _

/-- Only the off-diagonal row and column at a given site can contribute to
its spin defect, even when every other site is occupied. -/
theorem bare_spin_error (K : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) :
    ‖comm (quadratic K) (siteOp i (pauli 2))‖ ≤
      2*∑ j : Fin L, if j=i then 0 else |K i j| + |K j i| := by
  let Z := siteOp i (pauli 2)
  let cost (x y : Fin L) : ℝ := (if x=i ∧ y≠i then 2*|K x y| else 0) +
    (if y=i ∧ x≠i then 2*|K x y| else 0)
  have each (x y : Fin L) : ‖comm ((K x y:ℂ) • majoranaPair x y) Z‖ ≤ cost x y := by
    rw [comm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have crude : ‖comm (majoranaPair x y) Z‖ ≤ 2 := by
      apply norm_comm_le_two _ (norm_siteOp_pauli_le i 2)
      rw [majoranaPair,norm_smul,norm_neg,Complex.norm_I,one_mul]
      exact (norm_mul_le ..).trans (mul_le_one_of (norm_majorana_le 0 x) (norm_nonneg _) (norm_majorana_le 1 y))
    by_cases hx : x=i <;> by_cases hy : y=i
    · subst x; subst y; simp [cost,pair_self,Anderson.comm,Z]
    · simpa [cost,hx,hy,mul_comm] using mul_le_mul_of_nonneg_left crude (abs_nonneg (K x y))
    · simpa [cost,hx,hy,mul_comm] using mul_le_mul_of_nonneg_left crude (abs_nonneg (K x y))
    · simp [cost,hx,hy,Anderson.comm,Z,(pair_commute_z i x y hx hy).eq]
  change ‖comm (quadratic K) Z‖ ≤ _
  simp only [quadratic,comm_sum]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun x _ =>
    (norm_sum_le ..).trans (Finset.sum_le_sum fun y _ => each x y)).trans_eq ?_)
  simp only [cost,Finset.sum_add_distrib,ite_and]
  rw [Finset.sum_comm (f := fun x y : Fin L => if y=i then if x≠i then 2*|K x y| else 0 else 0)]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i <;> simp [h,mul_add]

open MBL.Imbrie MBL.LightCone

private theorem error_in_rotated_frame (H : Op L) (U : unitaryGroup (Config L) ℂ) (i : Fin L) :
    ‖Anderson.comm H (lbit U i 2)‖ = ‖Anderson.comm (inEigenbasis U H) (siteOp i (pauli 2))‖ := by
  have fixed : inEigenbasis U (lbit U i 2)=siteOp i (pauli 2) :=
    (Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply _
  rw [← norm_inEigenbasis U,Anderson.comm,inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,fixed]
  rfl

/-- The physical conservation error after an orbital rotation, uniformly in
the number of occupied orbitals. -/
theorem rotated_free_error {U : unitaryGroup (Config L) ℂ} {V : Matrix (Fin L) (Fin L) ℝ}
    (rot : Rotation (U:Op L) V) (J : ℝ) (ω : Disorder) (i : Fin L) :
    let T := V * chainMatrix J ω L * Vᵀ
    ‖Anderson.comm (BoundedMBL.hamiltonian J 0 L ω) (lbit U i 2)‖ ≤
      2*∑ j : Fin L, if j=i then 0 else |T i j| + |T j i| := by
  rw [error_in_rotated_frame,← quadratic_chainMatrix,rotate_quadratic rot]
  exact bare_spin_error _ i

end BoundedMBL.FreeRotation
