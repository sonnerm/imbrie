import imbrie.ext.bounded_mbl.OrbitalInteraction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # A common spin frame for every real orthogonal trial basis -/

open Matrix MBL Anderson Submodule
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}
private abbrev Space (L : ℕ) := EuclideanSpace ℝ (Fin L)

private theorem mode_inner (a b : Fin 3) (ha : a≠2) (hb : b≠2) (h v : Space L) :
    mode a h * mode b v + mode b v * mode a h =
      if a=b then (2*(inner ℝ h v : ℂ)) • (1:Op L) else 0 := by
  change mode a h * (∑ j, (v j:ℂ) • majorana b j) +
    (∑ j, (v j:ℂ) • majorana b j) * mode a h = _
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ← Finset.sum_add_distrib,← smul_add,mode_anticomm a b ha hb]
  by_cases same : a=b
  · simp only [same,ite_true,smul_smul,PiLp.inner_apply,Real.inner_apply,Complex.ofReal_sum,
      Complex.ofReal_mul,Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  · simp [same]

private def Implements (U : unitaryGroup (Config L) ℂ) (T : Space L ≃ₗᵢ[ℝ] Space L) : Prop :=
  ∀ (a : Fin 3), a≠2 → ∀ v : Space L, (U:Op L) * mode a v * star (U:Op L) = mode a (T v)

private theorem implements_reflection (h : Space L) (unit : ‖h‖=1) :
    ∃ U : unitaryGroup (Config L) ℂ, Implements U (ℝ ∙ h)ᗮ.reflection := by
  let X := mode 0 h
  let Y := mode 1 h
  have normed : ∑ x, (h x)^2=1 := by rw [← EuclideanSpace.real_norm_sq_eq,unit]; norm_num
  have XX : X*X=1 := by rw [show X=mode 0 h from rfl,mode_square 0 (by decide),normed]; simp
  have YY : Y*Y=1 := by rw [show Y=mode 1 h from rfl,mode_square 1 (by decide),normed]; simp
  have sx : star X=X := by simp [X,mode,star_sum,star_smul,star_majorana]
  have sy : star Y=Y := by simp [Y,mode,star_sum,star_smul,star_majorana]
  have sXY : star (X*Y)=Y*X := by rw [star_mul,sx,sy]
  let U : unitaryGroup (Config L) ℂ := ⟨X*Y,by
    constructor
    · rw [sXY,mul_assoc,← mul_assoc X X,XX,one_mul,YY]
    · rw [sXY,mul_assoc,← mul_assoc Y Y,YY,one_mul,XX]⟩
  refine ⟨U,?_⟩
  intro a ha v
  have flip (p b : Fin 3) (hp : p≠2) (hb : b≠2) :
      mode p h * mode b v * mode p h =
        (if p=b then (2*(inner ℝ h v : ℂ)) • mode p h else 0) - mode b v := by
    have anti := mode_inner p b hp hb h v
    have twice := congrArg (fun M : Op L => M * mode p h) anti
    simp only [add_mul, mul_assoc (mode b v),mode_square p hp,normed,Complex.ofReal_one,
      one_smul,mul_one,ite_mul,smul_mul_assoc,one_mul,zero_mul] at twice
    exact eq_sub_of_add_eq twice
  change X*Y*mode a v*star (X*Y) = _
  rw [sXY,show X*Y*mode a v*(Y*X)=X*(Y*mode a v*Y)*X by simp only [mul_assoc]]
  have rhs : mode a ((ℝ ∙ h)ᗮ.reflection v) = mode a v - (2*(inner ℝ h v:ℂ)) • mode a h := by
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,unit]
    simp only [mode,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [PiLp.sub_apply,PiLp.smul_apply,two_smul,sub_smul,add_smul]
    module
  rw [rhs]
  change X*(mode 1 h * mode a v * mode 1 h)*X = _
  rw [flip 1 a (by decide) ha]
  have casesA : a=0 ∨ a=1 := by fin_cases a <;> simp_all
  rcases casesA with rfl|rfl
  · simp only [ite_eq_right (by decide : (1:Fin 3)≠0),zero_sub,mul_neg,neg_mul,X,flip 0 0 (by decide) (by decide),
      ite_true,neg_sub]
  · have XYX : X*Y*X = -Y := by
      have own := mode_inner 0 1 (by decide) (by decide) h h
      have hxy : X*Y= -(Y*X) := eq_neg_of_add_eq_zero_left (by simpa [X,Y] using own)
      rw [hxy,neg_mul,mul_assoc,XX,mul_one]
    simp only [ite_true,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
    change (2*(inner ℝ h v:ℂ)) • (X*Y*X) - (mode 0 h * mode 1 v * mode 0 h) = _
    rw [XYX,flip 0 1 (by decide) (by decide)]
    simp [Y]
    abel

private theorem implements_orthogonal (T : Space L ≃ₗᵢ[ℝ] Space L) :
    ∃ U : unitaryGroup (Config L) ℂ, Implements U T := by
  have ident : Implements (1 : unitaryGroup (Config L) ℂ) (1 : Space L ≃ₗᵢ[ℝ] Space L) := by
    intro a _ v; simp
  have step (h : Space L) : ∃ U : unitaryGroup (Config L) ℂ, Implements U (ℝ ∙ h)ᗮ.reflection := by
    by_cases hz : h=0
    · subst h; refine ⟨1,?_⟩
      intro a ha v
      rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
      simp
    let u := ‖h‖⁻¹ • h
    have unit : ‖u‖=1 := norm_smul_inv_norm hz
    obtain ⟨U,hu⟩ := implements_reflection u unit
    have same : ℝ ∙ u = ℝ ∙ h := Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hz))) h
    have eq := congrArg (fun S : Submodule ℝ (Space L) => Sᗮ.reflection) same
    exact ⟨U,eq ▸ hu⟩
  obtain ⟨l,lengthBound,rfl⟩ := T.reflections_generate_dim
  clear lengthBound
  induction l with
  | nil => exact ⟨1,ident⟩
  | cons h l ih =>
    obtain ⟨U,hu⟩ := step h
    obtain ⟨V,hv⟩ := ih
    refine ⟨U*V,?_⟩
    intro a ha v
    change ((U:Op L)*V)*mode a v*star ((U:Op L)*V) = _
    rw [star_mul]
    rw [show (U:Op L)*V*mode a v*(star (V:Op L)*star (U:Op L)) =
      U*((V:Op L)*mode a v*star (V:Op L))*star (U:Op L) by simp only [mul_assoc],
      hv a ha,hu a ha]
    rfl

/-- Columns of a real orthogonal trial frame. -/
def orbitalColumns (T : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L)) :
    Matrix (Fin L) (Fin L) ℝ := Matrix.of fun x i => T (EuclideanSpace.single i 1) x

private theorem mode_single (a : Fin 3) (i : Fin L) :
    mode a (EuclideanSpace.single i (1:ℝ)) = majorana a i := by
  simp [mode,PiLp.single_apply,ite_smul]

/-- Every orthogonal orbital basis has one spin dressing for all labels.
The forward and inverse rotations also control the X and Y tails. -/
theorem spin_lift (T : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L)) :
    ∃ U : unitaryGroup (Config L) ℂ,
      Rotation (star (U:Op L)) (orbitalColumns T) ∧
      Rotation (U:Op L) (orbitalColumns T.symm) ∧
      ∀ i, lbit U i 2 = orbitalZ ((orbitalColumns T).col i) := by
  obtain ⟨N,impl⟩ := implements_orthogonal T
  have inverse : Implements (star N) T.symm := by
    intro a ha v
    have eq := impl a ha (T.symm v)
    rw [T.apply_symm_apply] at eq
    rw [← eq,Unitary.coe_star,star_star]
    simp only [← mul_assoc,Unitary.coe_star_mul_self,one_mul]
    simp only [mul_assoc,Unitary.coe_star_mul_self,mul_one]
  have rotation {A : unitaryGroup (Config L) ℂ} {S : Space L ≃ₗᵢ[ℝ] Space L}
      (h : Implements A S) : Rotation (A:Op L) (orbitalColumns S) :=
    ⟨Unitary.coe_mul_star_self _,Unitary.coe_star_mul_self _,fun a ha i => by
      rw [← mode_single a i,h a ha]; rfl⟩
  refine ⟨star N,?_,rotation inverse,?_⟩
  · simpa only [Unitary.coe_star,star_star] using rotation impl
  · intro i
    let e := Unitary.conjStarAlgAut ℂ (Op L) N
    have eq (a : Fin 3) (ha : a≠2) : e (majorana a i) = mode a ((orbitalColumns T).col i) := by
      rw [← mode_single a i]; exact impl a ha _
    change star (star (N:Op L)) * siteOp i (pauli 2) * star (N:Op L) = _
    rw [star_star]
    change e (siteOp i (pauli 2)) = _
    rw [siteOp_pauli_two_eq,map_smul,map_mul,eq 0 (by decide),eq 1 (by decide)]
    rfl

theorem inverse_columns (T : Space L ≃ₗᵢ[ℝ] Space L) :
    orbitalColumns T.symm = (orbitalColumns T)ᵀ := by
  ext x i
  let b (k : Fin L) := EuclideanSpace.single k (1:ℝ)
  have eq := T.inner_map_map (b x) (T.symm (b i))
  rw [T.apply_symm_apply] at eq
  simpa [orbitalColumns,b,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using eq.symm

/-- All labels of an arbitrary real orthogonal trial basis share a physical
dressing. The same dressing has spatial tails bounded by the orbital cross
sum and conservation errors bounded by the XXZ residual at each label. -/
theorem trial_spin_frame (J Δ : ℝ) (ω : Disorder)
    (T : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L)) (E : Fin L → ℝ) :
    let W := orbitalColumns T
    ∃ U : unitaryGroup (Config L) ℂ,
      (∀ i a r, tail U i a r ≤ crossSum W i r) ∧
      ∀ i, let f := W.col i
        ‖Anderson.comm (BoundedMBL.hamiltonian J Δ L ω) (lbit U i 2)‖ ≤
          4*Real.sqrt (∑ j, ((chainMatrix J ω L *ᵥ f) j-E i*f j)^2) +
          4*|Δ| * ∑ j : Fin L, if h : j.val+1<L then siteSpread f j + siteSpread f ⟨j.val+1,h⟩ else 0 := by
  obtain ⟨U,forward,backward,bits⟩ := spin_lift T
  rw [inverse_columns] at backward
  refine ⟨U,tail_le_crossSum_of_rotation _ _ forward backward,?_⟩
  intro i
  rw [bits]
  apply interacting_orbital_error
  change ∑ x, (T (EuclideanSpace.single i 1) x)^2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq,T.norm_map]
  simp

/-- A normalized trial orbital, including an extended Dirichlet mode, is a
dressed physical Z at any chosen label. -/
theorem exists_lbit_of_unit_orbital (i : Fin L) (f : Fin L → ℝ) (unit : ∑ x,(f x)^2=1) :
    ∃ U : unitaryGroup (Config L) ℂ, lbit U i 2 = orbitalZ f := by
  let v : Space L := WithLp.toLp 2 f
  let e := EuclideanSpace.single i (1:ℝ)
  have hv : ‖v‖^2=1 := (EuclideanSpace.real_norm_sq_eq v).trans unit
  have he : ‖e‖=‖v‖ := by simp only [e,PiLp.norm_single,norm_one]; nlinarith [norm_nonneg v]
  let T := (ℝ ∙ (e-v))ᗮ.reflection
  have maps : T e=v := Submodule.reflection_sub he
  obtain ⟨U,_,_,bits⟩ := spin_lift T
  refine ⟨U,(bits i).trans ?_⟩
  change orbitalZ (T e) = orbitalZ v
  rw [maps]

/-- A physical dressed spin with arbitrary-order conservation across a
detuned free stretch. The orbital comes from the actual Dirichlet eigenproblem. -/
theorem exists_stretch_lbit {N L m : ℕ} {J E g : ℝ} (ω : Disorder) (hNL : N<L) (hg : 0<g)
    (f : Fin N → ℝ) (unit : ∑ x,(f x)^2=1) (eigen : chainMatrix J ω N *ᵥ f = E • f)
    (clean : ∀ x : Fin N, N ≤ x.val+m → g ≤ |ω x.val-E|) (last : Fin N) (hLast : last.val+1=N)
    (i : Fin L) : ∃ U : unitaryGroup (Config L) ℂ,
      lbit U i 2 = orbitalZ (fun j : Fin L => extendOrbital f j.val) ∧
      ‖Anderson.comm (BoundedMBL.hamiltonian J 0 L ω) (lbit U i 2)‖ ≤ 4*|J| * (2*|J|/g)^m := by
  obtain ⟨U,spin⟩ := exists_lbit_of_unit_orbital i _ (prefix_unit hNL.le f unit)
  exact ⟨U,spin,spin ▸ free_stretch_spin_error ω hNL hg f unit eigen clean last hLast⟩

end BoundedMBL.FreeRotation
