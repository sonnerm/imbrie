import imbrie.ext.bounded_mbl.RepairedBlockSpectrum

/-! # Field response of the actual XXZ diagonal in a block-local repair frame -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped Classical
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum
variable {L : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem matrix_box (J Δ : ℝ) (o : ℕ) (ω : Disorder) :
    matrix J Δ (fun j => ω (o+j.val))=boxHam J Δ ω o L := by
  unfold matrix boxHam chainHam
  simp [fields]

def frameEnergy (J Δ : ℝ) (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ) (x : Fin L → ℝ) (s : Config L) :=
  (inEigenbasis (U x) (matrix J Δ x) s s).re

theorem measurable_frameEnergy (J Δ : ℝ) (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (mU : ∀ s t, Measurable fun x => (U x : Op L) s t) (s : Config L) :
    Measurable fun x => frameEnergy J Δ U x s := by
  have mh (v w : Config L) : Measurable fun x => matrix J Δ x v w := by
    simp only [matrix,boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Nat.zero_add,fields,Fin.is_lt,↓reduceDIte,Fin.eta]
    fun_prop
  apply Complex.measurable_re.comp
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  fun_prop (disch := first | exact mU _ _ | exact mh _ _)

theorem matrix_shift (P : Fin L → τ) (J Δ : ℝ) (x : Fin L → ℝ) (h : τ → ℝ) :
    matrix J Δ (x+fun j => h (P j))=matrix J Δ x+diagonal (fun s => ((∑ k,h k*charge P s k:ℝ):ℂ)) := by
  have term (s : Config L) : ∑ k,h k*charge P s k=∑ j, h (P j)*(Anderson.zsign (s j)).re := by
    unfold charge blockCharge block
    simp_rw [Finset.mul_sum]
    have eq k : (∑ j∈Finset.univ.filter (fun j => P j=k),h k*(Anderson.zsign (s j)).re)=
        ∑ j∈Finset.univ.filter (fun j => P j=k),h (P j)*(Anderson.zsign (s j)).re := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    simp_rw [eq]
    exact Finset.sum_fiberwise ..
  rw [← sub_eq_iff_eq_add']
  unfold matrix boxHam chainHam
  rw [← Finset.sum_sub_distrib]
  ext s t
  simp only [add_sub_add_right_eq_sub,← sub_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    fields,zero_add,Fin.is_lt,↓reduceDIte,Fin.eta,Pi.add_apply,Complex.ofReal_add,add_sub_cancel_left]
  by_cases same : s=t
  · subst t
    rw [diagonal_apply_eq,term]
    simp only [Anderson.siteOp_pauli_two,diagonal_apply_eq,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro j _
    generalize s j=z
    fin_cases z <;> simp [Anderson.zsign]
  · simp [Anderson.siteOp_pauli_two,diagonal_apply_ne _ same]

/-- Sector preservation alone gives the exact response. The diagonal here
includes every physical bond, irrespective of what the local gates diagonalize. -/
theorem frame_energy_shift (P : Fin L → τ) (J Δ : ℝ)
    (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (inv : ∀ x (h : τ → ℝ), U (x+fun j => h (P j))=U x)
    (off : ∀ x s t, charge P s≠charge P t → (U x : Op L) s t=0)
    (x : Fin L → ℝ) (h : τ → ℝ) (s : Config L) :
    frameEnergy J Δ U (x+fun j => h (P j)) s =
      frameEnergy J Δ U x s+∑ k,h k*charge P s k := by
  let d (t : Config L) : ℂ := (∑ k,h k*charge P t k:ℝ)
  have comm : Commute (U x : Op L) (diagonal d) := by
    ext u v
    rw [mul_diagonal,diagonal_mul]
    by_cases eq : charge P u=charge P v
    · simp [d,eq,mul_comm]
    · simp [off x u v eq]
  rw [frameEnergy,inv,matrix_shift P]
  change (((U x : Op L)*(matrix J Δ x +diagonal d)*star (U x : Op L)) s s).re = _
  rw [mul_add,add_mul,comm.eq,mul_assoc (diagonal d),
    show (U x:Op L)*star (U x:Op L)=1 from Unitary.coe_mul_star_self (U x),mul_one,Matrix.add_apply,
    diagonal_apply_eq,Complex.add_re]
  rfl

/-- The partially restored Hamiltonian differs from the physical diagonal
Hamiltonian by a fixed sum of internal exchange operators. -/
def partialFrameEnergy (A : Finset (Fin L)) (J Δ : ℝ)
    (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ) (x : Fin L → ℝ) (s : Config L) :=
  (inEigenbasis (U x) (partialHam J Δ (fields x) 0 A) s s).re

private theorem partial_split (A : Finset (Fin L)) (J Δ : ℝ)
    (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ) (x : Fin L → ℝ) (s : Config L) :
    partialFrameEnergy A J Δ U x s = frameEnergy 0 Δ U x s+
      (inEigenbasis (U x) (∑ j∈A,cutBond J 0 j) s s).re := by
  simp [partialFrameEnergy,frameEnergy,partialHam,matrix,inEigenbasis,mul_add,add_mul]

theorem measurable_partialFrameEnergy (A : Finset (Fin L)) (J Δ : ℝ)
    (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (mU : ∀ s t, Measurable fun x => (U x : Op L) s t) (s : Config L) :
    Measurable fun x => partialFrameEnergy A J Δ U x s := by
  simp_rw [partial_split]
  apply (measurable_frameEnergy 0 Δ U mU s).add
  simp only [inEigenbasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  fun_prop (disch := exact mU _ _)

theorem partial_frame_energy_shift (P : Fin L → τ) (A : Finset (Fin L)) (J Δ : ℝ)
    (U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ) (inv : ∀ x (h : τ → ℝ), U (x+fun j => h (P j))=U x)
    (off : ∀ x s t, charge P s≠charge P t → (U x : Op L) s t=0)
    (x : Fin L → ℝ) (h : τ → ℝ) (s : Config L) :
    partialFrameEnergy A J Δ U (x+fun j => h (P j)) s =
      partialFrameEnergy A J Δ U x s+∑ k,h k*charge P s k := by
  simp only [partial_split,frame_energy_shift P 0 Δ U inv off,inv x h]
  ring

end BoundedMBL.RepairedBlockSpectrum
