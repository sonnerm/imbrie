import imbrie.ext.Definitions

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.BHFibers
variable {L : ℕ}

/-- The actual sites on which some matrix entry changes a spin. -/
def flips (H : Op L) : Finset (Fin L) :=
  Finset.univ.filter fun j => ∃ x y : Config L, H x y ≠ 0 ∧ x j ≠ y j

abbrev Inside (Q : Finset (Fin L)) := (i : ↥Q) → Fin 2
abbrev Outside (Q : Finset (Fin L)) := (i : {i : Fin L // i ∉ Q}) → Fin 2
abbrev Block (Q : Finset (Fin L)) := Matrix (Inside Q) (Inside Q) ℂ

def labels (Q : Finset (Fin L)) : Config L ≃ Inside Q × Outside Q :=
  Equiv.piEquivPiSubtypeProd (fun j => j ∈ Q) (fun _ => Fin 2)

def join (Q : Finset (Fin L)) (A : Outside Q → Block Q) : Op L :=
  Matrix.reindexAlgEquiv ℂ ℂ (labels Q).symm (blockDiagonal A)

theorem entry (Q : Finset (Fin L)) (A : Outside Q → Block Q) (x y : Config L) :
    join Q A x y = if (labels Q x).2 = (labels Q y).2 then
      A (labels Q x).2 (labels Q x).1 (labels Q y).1 else 0 := rfl

theorem mul_join (Q : Finset (Fin L)) (A B : Outside Q → Block Q) :
    join Q (fun e => A e * B e) = join Q A * join Q B := by
  unfold join
  rw [blockDiagonal_mul,map_mul]

theorem star_join (Q : Finset (Fin L)) (A : Outside Q → Block Q) :
    star (join Q A) = join Q (fun e => star (A e)) := by
  ext x y
  change star (join Q A y x) = _
  rw [entry,entry]
  by_cases h : (labels Q y).2 = (labels Q x).2
  · rw [ite_eq_left h,ite_eq_left h.symm,h]; rfl
  · simp [h,Ne.symm h]

theorem one_join (Q : Finset (Fin L)) : join Q (fun _ => 1) = 1 := by
  unfold join
  rw [show (fun _ : Outside Q => (1 : Block Q)) = 1 from rfl,blockDiagonal_one,map_one]

def controlled (Q : Finset (Fin L)) (U : Outside Q → unitaryGroup (Inside Q) ℂ) :
    unitaryGroup (Config L) ℂ :=
  ⟨join Q (fun e => (U e).val),by
    constructor
    · rw [star_join,← mul_join]
      simpa only [Unitary.coe_star_mul_self] using one_join Q
    · rw [star_join,← mul_join]
      exact (congrArg (join Q) (funext fun e => (U e).property.2)).trans (one_join Q)⟩

def slice (Q : Finset (Fin L)) (H : Op L) (e : Outside Q) : Block Q :=
  H.submatrix (fun z => (labels Q).symm (z,e)) (fun z => (labels Q).symm (z,e))

theorem recover (H : Op L) (Q : Finset (Fin L)) (inc : flips H ⊆ Q) :
    H = join Q (slice Q H) := by
  ext x y
  rw [entry]
  split
  next h =>
    have hy : (labels Q).symm ((labels Q y).1,(labels Q x).2) = y := by
      rw [h]; exact (labels Q).symm_apply_apply y
    simp [slice,hy]
  next h =>
    by_contra ne
    apply h
    funext j
    change x j.val = y j.val
    by_contra dif
    exact j.property (inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,ne,dif⟩))

theorem join_diag (Q : Finset (Fin L)) (A : Outside Q → Block Q) (h : ∀ e, (A e).IsDiag) :
    (join Q A).IsDiag := by
  intro x y ne
  rw [entry]
  split
  next he =>
    apply h
    intro hi
    exact ne ((labels Q).injective (Prod.ext hi he))
  next => rfl

/-- A scalar shift of a slice changes its energies, but can use the same eigenbasis. -/
def offset {Q : Finset (Fin L)} (A : Block Q) : ℝ := (A 0 0).re
def center {Q : Finset (Fin L)} (A : Block Q) : Block Q := A - ((offset A : ℂ) • 1)

def basis {Q : Finset (Fin L)} (A : Block Q) : unitaryGroup (Inside Q) ℂ :=
  if h : A.IsHermitian then star h.eigenvectorUnitary else 1

theorem diagonalize {Q : Finset (Fin L)} (A : Block Q) (h : A.IsHermitian) :
    ((basis (center A)).val * A * star (basis (center A)).val).IsDiag := by
  have hs : ((offset A : ℂ) • (1 : Block Q)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,Complex.conj_ofReal]
  have hc : (center A).IsHermitian := h.sub hs
  have hc' : ((basis (center A)).val * center A * star (basis (center A)).val).IsDiag := by
    rw [basis,dite_eq_left hc]
    have e := hc.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply,RCLike.ofReal_eq_complex_ofReal,Function.comp_def] at e
    simp only [Unitary.coe_star,star_star]
    rw [e]
    exact Matrix.isDiag_diagonal _
  let V := basis (center A)
  have shift : V.val * ((offset A : ℂ) • (1 : Block Q)) * star V.val =
      (offset A : ℂ) • (1 : Block Q) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,← Unitary.coe_star,Unitary.coe_mul_star_self]
  have eq : A = center A + (offset A : ℂ) • 1 := (sub_add_cancel ..).symm
  change (V.val * A * star V.val).IsDiag
  rw [eq,Matrix.mul_add,Matrix.add_mul,shift]
  exact hc'.add (Matrix.isDiag_one.smul _)

end ImbrieModel.BHFibers
