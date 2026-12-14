import imbrie.ext.bounded_mbl.ScheduledInduction

/-! # Hermitian normalization of a scale's interaction labels -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem norm_hermitian_part (A : Op L) : ‖(selfAdjointPart ℝ A : Op L)‖ ≤ ‖A‖ := by
  rw [selfAdjointPart_apply_coe,norm_smul]
  calc
    _ ≤ ‖(⅟2 : ℝ)‖*(‖A‖+‖star A‖) := mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)
    _ = _ := by rw [norm_star]; norm_num; ring

/-- Hermitian projection on each original label and support. -/
def Interaction.hermitianPart (A : Interaction L ι) : Interaction L ι where
  region := A.region
  term t := (selfAdjointPart ℝ (A.term t) : Op L)
  supported t j hj P := by
    have hs : Commute (siteOp j P) (star (A.term t)) := by
      have h := congrArg Star.star (A.supported t j hj (star P)).eq
      change _ * _ = _ * _
      simpa only [star_mul,Anderson.star_siteOp,star_star] using h.symm
    rw [selfAdjointPart_apply_coe]
    exact ((A.supported t j hj P).add_right hs).smul_right _

omit [Fintype ι] in
theorem Interaction.hermitianPart_term (A : Interaction L ι) (t : ι) :
    (A.hermitianPart.term t).IsHermitian := (selfAdjointPart ℝ (A.term t)).property

omit [Fintype ι] in
theorem Interaction.hermitianPart_flips (A : Interaction L ι) (t : ι) {F : Region L}
    (flip : FlipsIn F (A.term t)) : FlipsIn F (A.hermitianPart.term t) := by
  intro s u h
  simp only [Interaction.hermitianPart,selfAdjointPart_apply_coe,Matrix.smul_apply,Matrix.add_apply,
    flip s u h,flip.star s u h,add_zero,smul_zero]

/-- The real diagonal energy of every label, and hence its sum, also survives
the normalization. -/
theorem Interaction.hermitianPart_energy (A : Interaction L ι) (s : Config L) :
    A.hermitianPart.energy s = A.energy s := by
  apply Finset.sum_congr rfl
  intro t _
  simp [Interaction.hermitianPart,selfAdjointPart_apply_coe,Matrix.star_apply,Complex.real_smul]
  ring

theorem Interaction.hermitianPart_total (A : Interaction L ι) :
    A.hermitianPart.total = (selfAdjointPart ℝ A.total : Op L) := by
  simp [Interaction.total,Interaction.hermitianPart,selfAdjointPart_apply_coe,Finset.sum_add_distrib]

theorem Interaction.hermitianPart_piece (A : Interaction L ι) (S : Region L) :
    A.hermitianPart.piece S = (selfAdjointPart ℝ (A.piece S) : Op L) := by
  classical
  unfold Interaction.piece
  rw [← Finset.sum_filter,← Finset.sum_filter]
  simp [Interaction.hermitianPart,selfAdjointPart_apply_coe,Finset.sum_add_distrib]

theorem Interaction.Bounded.hermitianPart {A : Interaction L ι} {μ b : ℝ} (h : A.Bounded μ b) :
    A.hermitianPart.Bounded μ b := by
  intro i
  refine (Finset.sum_le_sum fun t _ => ?_).trans (h i)
  change (if i ∈ A.region t then _ else _) ≤ _
  split_ifs <;> first | rfl | exact mul_le_mul_of_nonneg_left (norm_hermitian_part _) (Real.exp_pos _).le

omit [Fintype ι] in
theorem Interaction.Intervals.hermitianPart {A : Interaction L ι} (h : A.Intervals) :
    A.hermitianPart.Intervals :=
  fun t ne => h t (fun z => ne (by simp [Interaction.hermitianPart,z]))

theorem hermitianPart_responseMass (A : Interaction L ι) (B : Interaction L κ) (μ : ℝ) :
    responseMass μ A.hermitianPart B.hermitianPart ≤ responseMass μ A B := by
  apply Finset.sum_le_sum
  intro S _
  rw [A.hermitianPart_piece,B.hermitianPart_piece]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [map_sub,AddSubgroup.coe_sub] using norm_hermitian_part (A.piece S-B.piece S)

theorem Multiscale.RemainderResponse.hermitianPart {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ slope : ℝ} (h : RemainderResponse H R μ slope) :
    RemainderResponse H (fun ω => (R ω).hermitianPart) μ slope where
  region_measurable := h.region_measurable
  term_measurable t s u := by
    simp only [Interaction.hermitianPart,selfAdjointPart_apply_coe,Matrix.smul_apply,Matrix.add_apply,Matrix.star_apply]
    have h₁ := h.term_measurable t s u
    have h₂ := h.term_measurable t u s
    fun_prop
  secant i ω x y hi hj := (hermitianPart_responseMass ..).trans (h.secant i ω x y hi hj)

namespace ScaleClass
variable {J Δ : ℝ} {p : Schedule} {k : ℕ}

/-- The same physical state with Hermitian reserved terms and Hermitian
remainder terms. Their individual anti-Hermitian parts cancel by the exact
Hamiltonian identity. All supports, frames, diagonal data and history agree. -/
def hermitianPart (x : ScaleClass J Δ p L k) : ScaleClass J Δ p L k where
  toScaleData := {x.toScaleData with C := fun ω => (x.C ω).hermitianPart, R := fun ω => (x.R ω).hermitianPart}
  form := by
    filter_upwards [x.form,x.diagonal] with ω form diag
    have hH : IsSelfAdjoint (inEigenbasis (x.U ω) (hamiltonian J Δ L ω)) := by
      rw [hamiltonian_eq_boxHam]
      exact (isHermitian_inEigenbasis (boxHam_isHermitian ..)).star_eq
    have hD : IsSelfAdjoint (x.D ω).total := by
      rw [diag.1.total_eq]
      exact (isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)).star_eq
    have eq := congrArg (fun T : Op L => (selfAdjointPart ℝ T : Op L)) form
    simp only [map_add,AddSubgroup.coe_add,hH.coe_selfAdjointPart_apply ℝ,hD.coe_selfAdjointPart_apply ℝ] at eq
    simpa only [Interaction.hermitianPart_total] using eq
  diagonal := x.diagonal
  reserved := by
    filter_upwards [x.reserved] with ω cover
    exact fun t ne => cover t (fun z => ne (by simp [Interaction.hermitianPart,z]))
  geometry := x.geometry
  fields := x.fields
  exterior := x.exterior
  shell_profile := x.shell_profile
  cores_paid := x.cores_paid
  remainder := by
    filter_upwards [x.remainder] with ω h
    exact ⟨h.1.hermitianPart,h.2.hermitianPart⟩
  hull_law := x.hull_law

theorem SplitRegular.hermitianPart {x : ScaleClass J Δ p L k} {r c : ℝ} (h : x.SplitRegular r c) :
    x.hermitianPart.SplitRegular r c := ⟨h.remainder.hermitianPart,h.reserved.hermitianPart,h.cores,h.history⟩

theorem hermitianPart_terms (x : ScaleClass J Δ p L k) (ω : Disorder) :
    (∀ t, ((x.hermitianPart.C ω).term t).IsHermitian) ∧
      ∀ t, ((x.hermitianPart.R ω).term t).IsHermitian :=
  ⟨(x.C ω).hermitianPart_term,(x.R ω).hermitianPart_term⟩

end ScaleClass
end BoundedMBL
