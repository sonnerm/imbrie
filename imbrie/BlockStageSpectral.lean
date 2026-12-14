import imbrie.BirthConstruction
import imbrie.ext.bounded_mbl.LocalConjugation

/-! Completed diagonal tables and the filtered Liouvillian for a frozen frame of full cells. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open Birth.Stage (Cutoff IsInverse)
open Birth.Construction (diagonalInverse)
open BoundedMBL.Interaction (ad ad_apply)
variable {L : ℕ}

structure Frame (L : ℕ) where
  physical : Op L ≃⋆ₐ[ℂ] Op L
  energy : Config L → ℝ
  /-- Diagonal entries of the completed states in joint label coordinates. -/
  weight : Config L → Config L → ℝ

namespace Frame
def E (F : Frame L) := F.physical (diagonal fun i => (F.energy i : ℂ))
def table (F : Frame L) (W : Op L) (i : Config L) :=
  ∑ j, (F.weight i j : ℂ) * F.physical.symm W j j
def D (F : Frame L) (W : Op L) := F.physical (diagonal (F.table W))
def O (F : Frame L) (W : Op L) := W - F.D W
def inverse (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) :=
  F.physical (diagonalInverse χ δ F.energy (F.physical.symm W))
def generator (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) := F.inverse χ δ (F.O W)
def residual (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) :=
  ad (F.generator χ δ W) F.E + F.O W

theorem split (F : Frame L) (W : Op L) : F.D W + F.O W = W := by unfold O; abel

theorem tables_commute (F : Frame L) (u v : Config L → ℂ) :
    Commute (F.physical (diagonal u)) (F.physical (diagonal v)) := by
  change F.physical _ * F.physical _ = F.physical _ * F.physical _
  rw [← map_mul,← map_mul,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp [mul_comm]

theorem inverse_eigenoperator (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) (freq : ℝ)
    (h : F.E * W - W * F.E = (freq : ℂ) • W) :
    F.inverse χ δ W = (χ.fδ δ freq : ℂ) • W := by
  have e := congrArg F.physical.symm h
  simp only [map_sub,map_mul,map_smul,E,StarAlgEquiv.symm_apply_apply] at e
  unfold inverse
  rw [Birth.Construction.diagonalInverse_valid χ δ F.energy _ _ e,map_smul,StarAlgEquiv.apply_symm_apply]

theorem inverse_D (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) : F.inverse χ δ (F.D W) = 0 := by
  have comm := (F.tables_commute (fun i => (F.energy i : ℂ)) (F.table W)).eq
  have h : F.E * F.D W - F.D W * F.E = (0 : ℂ) • F.D W := by rw [zero_smul]; exact sub_eq_zero.mpr comm
  simpa [Cutoff.fδ] using F.inverse_eigenoperator χ δ (F.D W) 0 h

theorem residual_entry (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) (i j : Config L) :
    F.physical.symm (F.residual χ δ W) i j =
      ((1-χ.χ ((F.energy i-F.energy j)/δ) : ℝ) : ℂ) * F.physical.symm (F.O W) i j := by
  simp only [residual,ad_apply,generator,inverse,E,map_add,map_sub,map_mul,StarAlgEquiv.symm_apply_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (χ.fδ δ (F.energy i-F.energy j) : ℂ)*_ * _ - _*((χ.fδ δ (F.energy i-F.energy j) : ℂ)*_) + _ = _
  by_cases e : F.energy i = F.energy j
  · simp [e,Cutoff.fδ,χ.zero 0 (by norm_num)]
  · have ne : (F.energy i : ℂ) - F.energy j ≠ 0 := by exact_mod_cast sub_ne_zero.mpr e
    unfold Cutoff.fδ
    push_cast
    field_simp
    ring

theorem D_hermitian (F : Frame L) (W : Op L) (h : W.IsHermitian) : (F.D W).IsHermitian := by
  have hW : star (F.physical.symm W) = F.physical.symm W := by rw [← map_star,show star W = W from h.eq]
  change star (F.physical (diagonal (F.table W))) = _
  rw [← map_star]
  congr 1
  ext i j
  by_cases ij : i = j
  · subst j
    have diag (k : Config L) : star (F.physical.symm W k k) = F.physical.symm W k k :=
      congrFun (congrFun hW k) k
    simp [Matrix.star_apply,table,diag]
  · simp [Matrix.star_apply,ij,Ne.symm ij]

theorem skew (F : Frame L) (χ : Cutoff) (δ : ℝ) (W : Op L) (h : W.IsHermitian) :
    star (F.generator χ δ W) = - F.generator χ δ W := by
  have ho := h.sub (F.D_hermitian W h)
  have he : star (F.physical.symm (F.O W)) = F.physical.symm (F.O W) := by rw [← map_star,show star (F.O W) = F.O W from ho.eq]
  unfold generator inverse
  rw [← map_star,← map_neg]
  congr 1
  ext i j
  have sym := congrFun (congrFun he i) j
  change star (F.physical.symm (F.O W) j i) = _ at sym
  change star (((χ.fδ δ (F.energy j-F.energy i) : ℝ) : ℂ)*_) = -(_*_)
  have odd (t : ℝ) : χ.fδ δ (-t) = -χ.fδ δ t := by
    unfold Cutoff.fδ
    rw [neg_div,χ.even,div_neg]
  have rev : χ.fδ δ (F.energy j-F.energy i) = -χ.fδ δ (F.energy i-F.energy j) := by
    rw [← neg_sub (F.energy i) (F.energy j),odd]
  rw [rev]
  simp [sym]

end Frame

def oneCell {K : Op 1} (hK : K.IsHermitian) (gate : ℝ) : Frame 1 where
  physical := Unitary.conjStarAlgAut ℂ _ hK.eigenvectorUnitary
  energy := hK.eigenvalues
  weight i j := (if i = j then gate else 0) + (1-gate)/2

theorem oneCell_E {K : Op 1} (hK : K.IsHermitian) (g : ℝ) : (oneCell hK g).E = K := by
  exact hK.spectral_theorem.symm

def ordinary (e : Config L → ℝ) : Frame L where
  physical := StarAlgEquiv.refl ..
  energy := e
  weight i j := if i = j then 1 else 0

theorem ordinary_inverse (χ : Cutoff) (δ : ℝ) (e : Config L → ℝ) (W : Op L) :
    (ordinary e).inverse χ δ W = diagonalInverse χ δ e W := rfl

end ImbrieModel.BlockStage
