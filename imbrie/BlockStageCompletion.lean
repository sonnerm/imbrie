import imbrie.BlockStage
import imbrie.RunSpinArithmetic
import imbrie.RunSpinLabels

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open RegularRun Prefix
open RegularRun.Spin (up down)
open Birth.Stage (Cutoff)
variable {L : ℕ}

/-- Display 27 in the frozen eigenframe. Mixing is on the block label only. -/
theorem oneCell_table {K : Op 1} (h : K.IsHermitian) (g : ℝ) (W : Op 1) (i : Config 1) :
    let f := oneCell h g
    f.table W i = (g : ℂ)*f.physical.symm W i i + ((1-g)/2 : ℂ)*(f.physical.symm W).trace := by
  intro f
  unfold Frame.table
  change ∑ j, (((if i=j then g else 0) + (1-g)/2 : ℝ) : ℂ)*_ = _
  simp only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,
    apply_ite,Complex.ofReal_zero,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,← Finset.mul_sum,Matrix.trace,Matrix.diag_apply]

theorem trace_in_frame {K : Op 1} (h : K.IsHermitian) (g : ℝ) (W : Op 1) :
    ((oneCell h g).physical.symm W).trace = W.trace := by
  change (star (h.eigenvectorUnitary : Op 1) * W * (h.eigenvectorUnitary : Op 1)).trace = _
  rw [Matrix.trace_mul_cycle,h.eigenvectorUnitary.property.2,one_mul]

theorem collapsed_table {K : Op 1} (h : K.IsHermitian) (W : Op 1) :
    (oneCell h 0).D W = (W.trace/2) • (1 : Op 1) := by
  have htab : (oneCell h 0).table W = fun _ => W.trace/2 := by
    funext i
    rw [oneCell_table,trace_in_frame]
    push_cast
    ring
  unfold Frame.D
  rw [htab,show (diagonal fun _ : Config 1 => W.trace/2) = (W.trace/2) • 1 by
    ext i j; by_cases e : i=j <;> simp [e],map_smul,map_one]

theorem gate_zero_at_degeneracy (K : Op 1) (t : ℝ) (h : gap₂ K = 0) : birthGate K t = 0 := by
  unfold birthGate
  rw [h]
  apply Real.smoothTransition.zero_of_nonpos
  norm_num

/-- Uniqueness on the complete set of commutator eigenoperators. This also compares two
diagonalizations with different choices inside a repeated eigenspace. -/
theorem Frame.inverse_unique (F : Frame L) (χ : Cutoff) (δ : ℝ) (B : Op L →ₗ[ℂ] Op L)
    (hb : Birth.Stage.IsInverse χ F.E δ B) (W : Op L) : B W = F.inverse χ δ W := by
  let C := F.physical.symm.toAlgEquiv.toLinearEquiv.toLinearMap.comp (B.comp F.physical.toAlgEquiv.toLinearEquiv.toLinearMap)
  have hc : Birth.Stage.IsInverse χ (diagonal fun i => (F.energy i : ℂ)) δ C := by
    intro X r h
    have eq := congrArg F.physical h
    simp only [map_sub,map_mul,map_smul] at eq
    change F.E * F.physical X - F.physical X * F.E = _ at eq
    change F.physical.symm (B (F.physical X)) = _
    rw [hb _ _ eq,map_smul,StarAlgEquiv.symm_apply_apply]
  have ce := Birth.Construction.inverse_unique χ δ F.energy C hc
  have h := LinearMap.congr_fun ce (F.physical.symm W)
  apply F.physical.symm.injective
  change F.physical.symm (B (F.physical (F.physical.symm W))) = _ at h
  rw [StarAlgEquiv.apply_symm_apply] at h
  change F.physical.symm (B W) = F.physical.symm (F.physical _)
  rw [StarAlgEquiv.symm_apply_apply]; exact h

def Frame.inverseMap (F : Frame L) (χ : Cutoff) (δ : ℝ) : Op L →ₗ[ℂ] Op L :=
  F.physical.toAlgEquiv.toLinearEquiv.toLinearMap.comp
    ((Birth.Construction.diagonalInverse χ δ F.energy).comp F.physical.symm.toAlgEquiv.toLinearEquiv.toLinearMap)

theorem Frame.inverse_agrees (F H : Frame L) (eq : F.E = H.E) (χ : Cutoff) (δ : ℝ) (W : Op L) :
    F.inverse χ δ W = H.inverse χ δ W := by
  apply H.inverse_unique χ δ (F.inverseMap χ δ)
  rw [← eq]
  exact F.inverse_eigenoperator χ δ

namespace Transition
def sign (s : Config 1) : ℝ := if s 0 = 0 then 1 else -1
def Z : Op 1 := diagonal fun s => (sign s : ℂ)
def K : Op 1 := (3/4 : ℂ) • Z
def g := birthGate K 2
def F : Frame 1 := { ordinary (fun s => (3/4)*sign s) with
  weight := fun i j => (if i=j then g else 0) + (1-g)/2 }

theorem intermediate : 0 < g ∧ g < 1 := by
  have gap : gap₂ K = 3/2 := by
    change Real.sqrt (((K up up-K down down).re)^2+4*Complex.normSq (K up down)) = _
    have ne : up ≠ down := by intro h; have := congrFun h 0; contradiction
    norm_num [K,Z,diagonal_apply,sign,up,down,ne,Real.sqrt_div]
  unfold g birthGate
  rw [gap]
  constructor
  · apply Real.smoothTransition.pos_of_pos; norm_num
  · apply Real.smoothTransition.lt_one_of_lt_one; norm_num

private theorem sum_two (f : Config 1 → ℂ) : ∑ j, f j = f up + f down := by
  rw [← Equiv.sum_comp Prefix.spinLabel.symm f,Fin.sum_univ_two]
  rfl

theorem Z_split (c : ℂ) : F.D (c • Z) = ((g : ℂ)*c) • Z := by
  ext i j
  change diagonal _ i j = _
  by_cases eq : i=j
  · subst j
    simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
    change (∑ k, ((F.weight i k : ℝ) : ℂ) * (c * Z k k)) = (g:ℂ)*c*Z i i
    rw [sum_two]
    have all : i = up ∨ i = down := by
      have eq := Prefix.spinLabel.symm_apply_apply i
      generalize h : Prefix.spinLabel i = b at eq
      fin_cases b <;> first | exact Or.inl eq.symm | exact Or.inr eq.symm
    have ne : up ≠ down := by intro h; have := congrFun h 0; contradiction
    rcases all with rfl | rfl <;> simp [F,Z,ne,Ne.symm ne,up,down,sign] <;> ring
  · simp [F,ordinary,Z,eq]

theorem not_idempotent : F.D (F.D Z) ≠ F.D Z := by
  have hz : F.D Z = (g : ℂ) • Z := by simpa using Z_split 1
  rw [hz,Z_split]
  intro h
  have eq := congrFun (congrFun h up) up
  simp [Z,sign,up] at eq
  have rg : g*g = g := by exact_mod_cast eq
  nlinarith [intermediate.1,intermediate.2,mul_pos intermediate.1 (sub_pos.mpr intermediate.2)]

theorem physical_reference : F.E = K := by
  ext i j
  change diagonal (fun s => (((3/4 : ℝ)*sign s : ℝ) : ℂ)) i j = _
  by_cases e : i=j <;> simp [K,Z,e]

theorem diagonal_residual (χ : Cutoff) (δ : ℝ) :
    F.residual χ δ Z = (1-(g : ℂ)) • Z := by
  have hz : F.D Z = (g : ℂ) • Z := by simpa using Z_split 1
  have comm : Commute F.E (F.O Z) := by
    rw [physical_reference,Frame.O,hz]
    exact ((Commute.refl Z).smul_left (3/4 : ℂ)).sub_right
      (((Commute.refl Z).smul_left (3/4 : ℂ)).smul_right (g : ℂ))
  have he : F.E * F.O Z - F.O Z * F.E = ((0 : ℝ) : ℂ) • F.O Z := by
    rw [comm.eq,sub_self]; simp
  have hg := F.inverse_eigenoperator χ δ (F.O Z) 0 he
  simp [Cutoff.fδ] at hg
  rw [Frame.residual,Frame.generator,hg,BoundedMBL.Interaction.ad_apply,zero_mul,mul_zero,sub_zero,zero_add,
    Frame.O,hz,sub_smul,one_smul]

def step (χ : Cutoff) : Stage 1 := ⟨F,χ,fun _ => 1,3,4,6,[⟨0,[],4,Z⟩],0⟩

theorem transition_step (χ : Cutoff) :
    Prefix.conjugate (step χ).A ((step χ).frame.E + (sumWords (step χ).listed + (step χ).high)) =
      (step χ).reference + (step χ).regular + (step χ).pending := (step χ).exact

end Transition
end ImbrieModel.BlockStage
