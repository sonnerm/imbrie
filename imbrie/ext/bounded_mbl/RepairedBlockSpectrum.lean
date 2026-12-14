import imbrie.ext.bounded_mbl.BlockShiftRank
import imbrie.ext.bounded_mbl.JointCutSpectrum

/-! # Exact energies in a box with all inter-block exchanges cut

Magnetization in each block labels a joint sector. Field shifts constant
on the blocks preserve the centered Hamiltonian. This gives a single
frame for all levels and a joint law for their charged differences even
when the internal rotations are arbitrarily large. -/

open MBL MeasureTheory Matrix MBL.Imbrie
open scoped ENNReal Classical
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum

variable {L : ℕ} {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq τ]
variable (P : Fin L → τ)

def block (k : τ) := Finset.univ.filter (fun j => P j=k)
def charge (s : Config L) (k : τ) := blockCharge (block P k) s

def fields (x : Fin L → ℝ) (i : ℕ) := if h : i<L then x ⟨i,h⟩ else 0
def matrix (J Δ : ℝ) (x : Fin L → ℝ) := boxHam J Δ (fields x) 0 L
def centered (anchor : τ → Fin L) (x : Fin L → ℝ) (j : Fin L) := x j-x (anchor (P j))
def anchorValue (anchor : τ → Fin L) (x : Fin L → ℝ) (s : Config L) :=
  ∑ k, x (anchor k)*charge P s k

/-- Exact energy label at every degeneracy; anchors select the internal field differences. -/
def energy (anchor : τ → Fin L) (J Δ : ℝ) (x : Fin L → ℝ) (s : Config L) :=
  sectorEigen (charge P) (matrix J Δ (centered P anchor x)) (boxHam_isHermitian ..) s +
    anchorValue P anchor x s

theorem measurable_energy (anchor : τ → Fin L) (J Δ : ℝ) (s : Config L) :
    Measurable (fun x => energy P anchor J Δ x s) := by
  apply Measurable.add
  · apply measurable_sectorEigen_family
    intro s t
    simp only [matrix,boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Nat.zero_add,fields,Fin.is_lt,↓reduceDIte,Fin.eta,centered]
    fun_prop
  · unfold anchorValue
    fun_prop

private theorem anchor_sum (anchor : τ → Fin L) (x : Fin L → ℝ) (s : Config L) :
    anchorValue P anchor x s = ∑ j : Fin L, x (anchor (P j))*(Anderson.zsign (s j)).re := by
  unfold anchorValue charge blockCharge block
  simp_rw [Finset.mul_sum]
  have each (k) : (∑ j∈Finset.univ.filter (fun j => P j=k), x (anchor k)*(Anderson.zsign (s j)).re) =
      ∑ j∈Finset.univ.filter (fun j => P j=k), x (anchor (P j))*(Anderson.zsign (s j)).re := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  simp_rw [each]
  exact Finset.sum_fiberwise ..

theorem recover (anchor : τ → Fin L) (J Δ : ℝ) (x : Fin L → ℝ) :
    matrix J Δ x = matrix J Δ (centered P anchor x)+diagonal (fun s => (anchorValue P anchor x s:ℂ)) := by
  rw [← sub_eq_iff_eq_add']
  unfold matrix boxHam chainHam
  rw [← Finset.sum_sub_distrib]
  ext s t
  simp only [add_sub_add_right_eq_sub,← sub_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    fields,zero_add,Fin.is_lt,↓reduceDIte,Fin.eta,centered,Complex.ofReal_sub,sub_sub_cancel]
  by_cases eq : s=t
  · subst t
    rw [diagonal_apply_eq,anchor_sum]
    simp only [Anderson.siteOp_pauli_two,diagonal_apply_eq,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro j _
    generalize s j=z
    fin_cases z <;> simp [Anderson.zsign]
  · simp [Anderson.siteOp_pauli_two,diagonal_apply_ne _ eq]

/-- The energies belong to the same exact diagonalization of the joint-sector
pinching. Every Ising bond is present in this Hamiltonian. -/
theorem common_frame (anchor : τ → Fin L) (J Δ : ℝ) (x : Fin L → ℝ) :
    ∃ U : unitaryGroup (Config L) ℂ, (∀ s t, charge P s≠charge P t → (U : Op L) s t=0) ∧
      inEigenbasis U (sectorPinch (charge P) (matrix J Δ x)) =
        diagonal (fun s => (energy P anchor J Δ x s:ℂ)) := by
  let H₀ := matrix J Δ (centered P anchor x)
  let q (s : Config L) : ℂ := anchorValue P anchor x s
  have pin : sectorPinch (charge P) (matrix J Δ x)=sectorPinch (charge P) H₀+diagonal q := by
    rw [recover P anchor J Δ x]
    ext s t
    by_cases eq : s=t
    · subst t; simp [sectorPinch,H₀,q]
    · simp [sectorPinch,H₀,q,diagonal_apply_ne _ eq]
  obtain ⟨U,off,diag⟩ := sectorFrame (charge P) H₀ (boxHam_isHermitian ..)
  have comm : Commute (U:Op L) (diagonal q) := by
    ext s t
    rw [mul_diagonal,diagonal_mul]
    by_cases eq : charge P s=charge P t
    · simp [q,anchorValue,eq,mul_comm]
    · simp [off s t eq]
  refine ⟨U,off,?_⟩
  rw [pin]
  unfold inEigenbasis at diag ⊢
  rw [mul_add,add_mul,diag,comm.eq,mul_assoc (diagonal q),show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one,diagonal_add]
  simp only [energy,H₀,q,Complex.ofReal_add]

/-- Half of the charge difference, as an integer. -/
def transfer (s t : Config L) (k : τ) : ℤ := ∑ j∈block P k, bareGapCoefficient s t j

omit [Fintype τ] in
theorem transfer_twice (s t : Config L) (k : τ) :
    2*(transfer P s t k:ℝ)=charge P s k-charge P t k := by
  simp only [transfer,Int.cast_sum,Finset.mul_sum,bareGapCoefficient_twice,charge,blockCharge,Finset.sum_sub_distrib]

theorem energy_shift (anchor : τ → Fin L) (right : Function.RightInverse anchor P)
    (J Δ : ℝ) (x : Fin L → ℝ) (h : τ → ℝ) (s : Config L) :
    energy P anchor J Δ (x+(fun j => h (P j))) s=energy P anchor J Δ x s+∑ k, h k*charge P s k := by
  have eq : centered P anchor (x+(fun j => h (P j))) = centered P anchor x := by
    funext j; simp [centered,right (P j)]
  simp only [energy,eq,anchorValue,Pi.add_apply,right _,add_mul,Finset.sum_add_distrib,add_assoc]

end BoundedMBL.RepairedBlockSpectrum
