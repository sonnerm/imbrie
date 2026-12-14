import imbrie.ext.bounded_mbl.FreeStretch
import Mathlib.InformationTheory.Hamming

/-! # Interaction error of a trial orbital on the full XXZ spin chain -/

open MBL Matrix Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

/-- Sitewise spread of a normalized orbital. It vanishes for occupation
probability zero or one. -/
def siteSpread (f : Fin L → ℝ) (x : Fin L) := |f x| * Real.sqrt (1-(f x)^2)

theorem onsite_error (f : Fin L → ℝ) (unit : ∑ x,(f x)^2=1) (x : Fin L) :
    ‖Anderson.comm (siteOp x (pauli 2)) (orbitalZ f)‖ ≤ 4*siteSpread f x := by
  let K : Matrix (Fin L) (Fin L) ℝ := Matrix.single x x 1
  have symm : Kᵀ=K := by ext i j; simp [K,Matrix.single,and_comm]
  have phys : quadratic K = siteOp x (pauli 2) := by
    simp [K,quadratic,Matrix.single,ite_smul,ite_and,majoranaPair,siteOp_pauli_two_eq]
  have applyK (i : Fin L) : (K *ᵥ f) i = if i=x then f x else 0 := by
    simp [K,mulVec,dotProduct,Matrix.single,ite_and,ite_mul,eq_comm]
  have each (i : Fin L) :
      ((K *ᵥ f) i - (f x)^2*f i)^2 =
        (if i=x then (f x)^2-2*(f x)^4 else 0) + (f x)^4*(f i)^2 := by
    rw [applyK]
    by_cases eq : i=x <;> simp [eq] <;> ring
  have sumSq : ∑ i, ((K *ᵥ f) i - (f x)^2*f i)^2 = (f x)^2*(1-(f x)^2) := by
    simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Finset.mul_sum,unit,mul_one]
    ring
  have err := orbital_error K symm f unit ((f x)^2)
  rwa [phys,sumSq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at err

private def isingTerm (Δ : ℝ) (i : Fin L) : Op L :=
  if h : i.val+1<L then (Δ:ℂ) • zz i ⟨i.val+1,h⟩ else 0

private theorem free_add_ising (J Δ : ℝ) (ω : Disorder) (L : ℕ) :
    BoundedMBL.hamiltonian J Δ L ω = BoundedMBL.hamiltonian J 0 L ω + ∑ i, isingTerm Δ i := by
  unfold BoundedMBL.hamiltonian chainHam
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [isingTerm]
  split_ifs <;> simp [add_assoc]

/-- The free one-particle residual and the actual Ising contribution to a
trial spin observable. The latter counts orbital spread at the two ends
of each physical bond. -/
theorem interacting_orbital_error (J Δ E : ℝ) (ω : Disorder) (f : Fin L → ℝ)
    (unit : ∑ x, (f x)^2=1) :
    ‖Anderson.comm (BoundedMBL.hamiltonian J Δ L ω) (orbitalZ f)‖ ≤
      4*Real.sqrt (∑ i, ((chainMatrix J ω L *ᵥ f) i-E*f i)^2) +
        4*|Δ| * ∑ i : Fin L, if h : i.val+1<L then siteSpread f i + siteSpread f ⟨i.val+1,h⟩ else 0 := by
  let T := isingTerm (L := L) Δ
  have each (i : Fin L) : ‖Anderson.comm (T i) (orbitalZ f)‖ ≤ 4*|Δ| *
      (if h : i.val+1<L then siteSpread f i + siteSpread f ⟨i.val+1,h⟩ else 0) := by
    dsimp only [T,isingTerm]
    split_ifs with h
    · let j : Fin L := ⟨i.val+1,h⟩
      rw [comm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      have cost := norm_comm_mul_le (orbitalZ f) (norm_siteOp_pauli_le i 2) (norm_siteOp_pauli_le j 2)
      calc
        _ ≤ |Δ| * (4*siteSpread f i + 4*siteSpread f j) :=
          mul_le_mul_of_nonneg_left (cost.trans (add_le_add (onsite_error f unit i) (onsite_error f unit j))) (abs_nonneg _)
        _ = _ := by ring
    · simp [Anderson.comm]
  have sums : ‖Anderson.comm (∑ i,T i) (orbitalZ f)‖ ≤
      4*|Δ| * ∑ i : Fin L, if h : i.val+1<L then siteSpread f i + siteSpread f ⟨i.val+1,h⟩ else 0 := by
    rw [comm_sum,Finset.mul_sum]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => each i)
  have free := orbital_error (chainMatrix J ω L) (chainMatrix_symmetric ..) f unit E
  rw [quadratic_chainMatrix] at free
  rw [free_add_ising,show ∀ A B P : Op L, Anderson.comm (A+B) P = Anderson.comm A P + Anderson.comm B P by
    intro A B P; unfold Anderson.comm; noncomm_ring]
  exact (norm_add_le ..).trans (add_le_add free sums)

open MBL.Imbrie MBL.LightCone

theorem rotate_site_z {U : unitaryGroup (Config L) ℂ} {V : Matrix (Fin L) (Fin L) ℝ}
    (rot : Rotation (U:Op L) V) (i : Fin L) :
    (Unitary.conjStarAlgAut ℂ (Op L) U) (siteOp i (pauli 2)) = orbitalZ (V.col i) := by
  rw [siteOp_pauli_two_eq,map_smul,map_mul]
  change (-Complex.I) • (((U:Op L)*majorana 0 i*star (U:Op L)) *
    ((U:Op L)*majorana 1 i*star (U:Op L))) = _
  rw [rot.maj 0 (by decide),rot.maj 1 (by decide)]
  rfl

/-- Exact interacting Hamiltonian in a real orbital rotation. Each Ising bond
becomes the product of the two orbital occupations in spin-Z normalization. -/
theorem rotated_xxz {U : unitaryGroup (Config L) ℂ} {V : Matrix (Fin L) (Fin L) ℝ}
    (rot : Rotation (U:Op L) V) (J Δ : ℝ) (ω : Disorder) :
    inEigenbasis U (BoundedMBL.hamiltonian J Δ L ω) = quadratic (V * chainMatrix J ω L * Vᵀ) +
      ∑ i : Fin L, if h : i.val+1<L then (Δ:ℂ) • (orbitalZ (V.col i) * orbitalZ (V.col ⟨i.val+1,h⟩)) else 0 := by
  let e := Unitary.conjStarAlgAut ℂ (Op L) U
  have z := rotate_site_z rot
  change e _ = _
  rw [free_add_ising,map_add,map_sum,← quadratic_chainMatrix,
    show e (quadratic (chainMatrix J ω L)) = _ from rotate_quadratic rot _]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold isingTerm
  split_ifs
  · rw [map_smul,zz,map_mul,z,z]
  · exact map_zero e

private def flipBound (n : ℕ) (A : Op L) := ∀ s t, n < hammingDist s t → A s t=0

private theorem flip_smul {A : Op L} {n : ℕ} (c : ℂ) (h : flipBound n A) : flipBound n (c • A) := by
  intro s t far; simp [h s t far]

private theorem flip_sum {ι : Type*} [Fintype ι] {F : ι → Op L} {n : ℕ}
    (h : ∀ i, flipBound n (F i)) : flipBound n (∑ i, F i) := by
  intro s t far; simp [Matrix.sum_apply,fun i => h i s t far]

private theorem flip_mul {A B : Op L} {m n : ℕ} (a : flipBound m A) (b : flipBound n B) :
    flipBound (m+n) (A*B) := by
  intro s t far
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  have tri := hammingDist_triangle s u t
  by_cases left : m < hammingDist s u
  · rw [a s u left,zero_mul]
  · rw [b u t (by omega),mul_zero]

private theorem flip_majorana (a : Fin 3) (i : Fin L) : flipBound 1 (majorana a i) := by
  intro s t far
  have miss : ¬∀ j, j≠i → s j=t j := by
    intro agree
    have sub : Finset.univ.filter (fun j => s j≠t j) ⊆ {i} := by
      intro j hj
      by_contra outside
      exact (Finset.mem_filter.mp hj).2 (agree j (by simpa using outside))
    exact far.not_ge (by simpa [hammingDist] using Finset.card_le_card sub)
  simp [majorana,jw,Matrix.diagonal_mul,siteOp,miss]

private theorem flip_orbitalZ (f : Fin L → ℝ) : flipBound 2 (orbitalZ f) :=
  flip_smul _ (flip_mul (flip_sum fun x => flip_smul _ (flip_majorana 0 x))
    (flip_sum fun x => flip_smul _ (flip_majorana 1 x)))

/-- At arbitrary density and interaction, an orbital rotation of the physical
chain connects configurations differing at at most four sites. -/
theorem rotated_xxz_entry_zero {U : unitaryGroup (Config L) ℂ} {V : Matrix (Fin L) (Fin L) ℝ}
    (rot : Rotation (U:Op L) V) (J Δ : ℝ) (ω : Disorder) (s t : Config L)
    (far : 4 < hammingDist s t) : inEigenbasis U (BoundedMBL.hamiltonian J Δ L ω) s t = 0 := by
  have free (K : Matrix (Fin L) (Fin L) ℝ) : flipBound 2 (quadratic K) :=
    flip_sum fun x => flip_sum fun y => flip_smul _ (flip_smul _ (flip_mul (flip_majorana 0 x) (flip_majorana 1 y)))
  rw [rotated_xxz rot,Matrix.add_apply,free _ s t (by omega),zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · exact flip_smul _ (flip_mul (flip_orbitalZ _) (flip_orbitalZ _)) s t far
  · rfl

end BoundedMBL.FreeRotation
