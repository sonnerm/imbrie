import imbrie.ext.bounded_mbl.GapMultiplier
import imbrie.ext.bounded_mbl.DressedDenominators

/-! # Local Schrieffer–Wolff generators and their dependence on spectator energies -/

open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal is zero by the convention for inversion at zero. -/
def swGenerator (e : n → ℝ) (V : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (((e i-e j)⁻¹ : ℝ) : ℂ)*V i j

omit [Fintype n] [DecidableEq n] in
theorem swGenerator_skew (e : n → ℝ) {V : Matrix n n ℂ} (hh : V.IsHermitian) :
    star (swGenerator e V) = -swGenerator e V := by
  ext i j
  have hv := hh.apply i j
  simp only [swGenerator,star_eq_conjTranspose,conjTranspose_apply,Matrix.of_apply,
    Matrix.neg_apply,star_mul]
  rw [hv,show e j-e i = -(e i-e j) by ring,inv_neg,Complex.ofReal_neg]
  simp [mul_comm]

/-- A uniform bound for entrywise multipliers on a sector-preserving perturbation. -/
private theorem sector_bound {σ : Type*} (label : n → σ) (e : n → ℝ) (V : Matrix n n ℂ)
    (sector : ∀ i j, label i ≠ label j → V i j = 0) {g v : ℝ} (hg : 0 < g) (hv : 0 ≤ v)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e i-e j|)
    (f : n → n → ℝ) (near : ∀ i j, label i = label j → |f i j| ≤ v*|(e i-e j)⁻¹|) :
    ‖Matrix.of (fun i j => (f i j : ℂ)*V i j)‖ ≤ (v*(2/g))*‖V‖ := by
  classical
  let coeff i j := if label i = label j then f i j else 0
  have eq : Matrix.of (fun i j => (f i j : ℂ)*V i j) = Matrix.of (fun i j => (coeff i j : ℂ)*V i j) := by
    ext i j
    by_cases h : label i = label j <;> simp [coeff,h,sector]
  rw [eq]
  exact norm_sector_multiplier label e hg hv sep coeff (by intros; simp_all [coeff])
    (fun i j h => by simpa only [coeff,h,ite_true] using near i j h) V

theorem swGenerator_bound {σ : Type*} (label : n → σ) (e : n → ℝ) (V : Matrix n n ℂ)
    (sector : ∀ i j, label i ≠ label j → V i j = 0) {g : ℝ} (hg : 0 < g)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e i-e j|) :
    ‖swGenerator e V‖ ≤ (2/g)*‖V‖ := by
  simpa only [swGenerator,one_mul] using sector_bound label e V sector hg zero_le_one sep
    (fun i j => (e i-e j)⁻¹) (fun _ _ _ => by simp)

/-- The sign matches conjugation by `exp(S) H exp(−S)`. -/
theorem swGenerator_cancel {σ : Type*} (label : n → σ) (e : n → ℝ) (V : Matrix n n ℂ)
    (sector : ∀ i j, label i ≠ label j → V i j = 0) {g : ℝ} (hg : 0 < g)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e i-e j|) :
    let D := diagonal (fun i => (e i : ℂ))
    swGenerator e V*D-D*swGenerator e V = diagonal V.diag-V := by
  ext i j
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,swGenerator,Matrix.of_apply]
  by_cases he : i=j
  · subst j; simp
  rw [diagonal_apply_ne _ he,zero_sub]
  by_cases h : label i = label j
  · have ne : e i-e j ≠ 0 := fun z => by simpa [z] using hg.trans_le (sep i j he h)
    push_cast
    field_simp [show (e i : ℂ)-e j ≠ 0 by exact_mod_cast ne]
    ring
  · simp [sector i j h]

/-- Changing the transition energies by `η` changes the generator by at most
`2η‖V‖/(g*g')` in operator norm. Each spectator sector can have an arbitrary
common energy shift. -/
theorem swGenerator_difference {σ : Type*} (label : n → σ) (e e' : n → ℝ) (V : Matrix n n ℂ)
    (sector : ∀ i j, label i ≠ label j → V i j = 0) {g g' η : ℝ} (hg : 0 < g) (hg' : 0 < g') (hη : 0 ≤ η)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e i-e j|)
    (sep' : ∀ i j, i ≠ j → label i = label j → g' ≤ |e' i-e' j|)
    (changeE : ∀ i j, label i = label j → |(e i-e j)-(e' i-e' j)| ≤ η) :
    ‖swGenerator e V-swGenerator e' V‖ ≤ ((η/g')*(2/g))*‖V‖ := by
  let f i j := (e i-e j)⁻¹-(e' i-e' j)⁻¹
  have eq : swGenerator e V-swGenerator e' V = Matrix.of (fun i j => (f i j : ℂ)*V i j) := by
    ext i j; simp [f,swGenerator,sub_mul]
  rw [eq]
  apply sector_bound label e V sector hg (div_nonneg hη hg'.le) sep
  intro i j same
  by_cases he : i=j
  · subst j; simp [f]
  let x := e i-e j
  let y := e' i-e' j
  have hx : 0 < |x| := hg.trans_le (sep i j he same)
  have hy : 0 < |y| := hg'.trans_le (sep' i j he same)
  have formula : f i j = ((y-x)/y)*x⁻¹ := by
    change x⁻¹-y⁻¹ = _
    field_simp [(abs_pos.mp hx),(abs_pos.mp hy)]
  rw [formula,abs_mul,abs_div]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_sub_comm]
  exact div_le_div₀ hη (changeE i j same) hg' (sep' i j he same)

variable {L : ℕ}

/-- Freezing spectators outside a window yields a generator on that window. -/
theorem swGenerator_frozen_support (W : Finset (Fin L)) (e : Config L → ℝ) {V : Op L}
    (hs : MFI.SupportedOn W V) :
    MFI.SupportedOn W (swGenerator (fun s => e (splice W s 0)) V) := by
  intro k hk P
  ext s t
  have freeze (v : Config L) (b : Fin 2) : splice W (Function.update v k b) 0 = splice W v 0 := MFI.splice_update W hk v 0 b
  have hv := congrFun (congrFun (hs k hk P).eq s) t
  rw [MFI.siteOp_mul_apply,MFI.mul_siteOp_apply] at hv ⊢
  simp only [swGenerator,Matrix.of_apply,freeze]
  let c : ℂ := ((e (splice W s 0)-e (splice W t 0))⁻¹ : ℝ)
  change (∑ b, P (s k) b*(c*V (Function.update s k b) t)) = ∑ b, (c*V s (Function.update t k b))*P b (t k)
  simpa only [Finset.mul_sum,mul_left_comm c,mul_assoc] using congrArg (c*·) hv

/-- A generator built from truncated denominators cancels the true
off-diagonal perturbation up to a dimension-independent error proportional
to the discarded change in transition energy. -/
theorem swGenerator_cancel_error {σ : Type*} (label : n → σ) (e e' : n → ℝ) (V : Matrix n n ℂ)
    (sector : ∀ i j, label i ≠ label j → V i j = 0) {g η : ℝ} (hg : 0 < g) (hη : 0 ≤ η)
    (sep : ∀ i j, i ≠ j → label i = label j → g ≤ |e' i-e' j|)
    (changeE : ∀ i j, label i = label j → |(e i-e j)-(e' i-e' j)| ≤ η) :
    let D := diagonal (fun i => (e i : ℂ))
    let S := swGenerator e' V
    ‖S*D-D*S+(V-diagonal V.diag)‖ ≤ (η*(2/g))*‖V‖ := by
  let D := diagonal (fun i => (e i : ℂ))
  let D' := diagonal (fun i => (e' i : ℂ))
  let S := swGenerator e' V
  have can : S*D'-D'*S = diagonal V.diag-V := swGenerator_cancel label e' V sector hg sep
  let f i j := ((e' i-e' j)-(e i-e j))*(e' i-e' j)⁻¹
  have eq : S*D-D*S+(V-diagonal V.diag) = Matrix.of (fun i j => (f i j : ℂ)*V i j) := by
    rw [show V-diagonal V.diag=-(S*D'-D'*S) by rw [can]; abel]
    ext i j
    simp only [D,D',S,f,Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,Matrix.diagonal_mul,
      Matrix.mul_diagonal,swGenerator,Matrix.of_apply,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  change ‖S*D-D*S+(V-diagonal V.diag)‖ ≤ _
  rw [eq]
  apply sector_bound label e' V sector hg hη sep
  intro i j same
  dsimp only [f]
  rw [abs_mul,abs_sub_comm (e' i-e' j)]
  exact mul_le_mul_of_nonneg_right (changeE i j same) (abs_nonneg _)

end BoundedMBL
