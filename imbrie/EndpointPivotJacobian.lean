import imbrie.ScaleJointWindow
import imbrie.FlipGap

/-! # Endpoint pivots: the bare Jacobian of one group is triangular

Source: `imbrie-log-moment/pointwise_exponential_lioms.tex`, "Pivot safety and
ordering" (lines 4709–4712): "Order a right-assigned group by increasing
assigned-component position; use the reverse order for a left-assigned group.
In an ordinary group, a later pivot lies beyond the full changed/affected
footprint of every earlier row. The bare derivative matrix is therefore
exactly lower triangular, with diagonal `±2`."

* `bareRow I σ off ω = 2 ∑_{y ∈ I} σ y · h_y + off(ω.2)`: a signed sum of
  longitudinal fields over the flip set `I` plus a term that does not depend on
  the longitudinal fields. `bareEnergy_sub_eq` checks that every difference of
  bare energies `E(s') - E(s)` in this repository's convention
  (`Model.bareEnergy`) has this form, with `I` the flipped sites (shifted by
  the box origin) and `σ = -spinSign(s)` there, so the coefficient is `±2`.
* `bareRow_replacePivots`: on a fiber where the fields at a pivot set `S` are
  replaced by `x`, the rows (labelled by their pivots) are the affine map
  `x ↦ pivotJacobian S I σ *ᵥ x + const`; `pivotJacobian` is therefore exactly
  the matrix of partial derivatives in the pivot fields.
* `pivotJacobian_isLowerTriangular` / `_isUpperTriangular`: for a right group
  (every flip site at most the row's pivot) the matrix is lower triangular, for
  a left group (every flip site at least the pivot) upper triangular.
  `pivotJacobian_abs_det`: with the pivot in the flip set and `|σ| = 1` there,
  `|det| = 2^m`. Distinct pivots alone do not suffice (two equal rows
  `x₁ + x₂` with pivots `1` and `2` have singular Jacobian); the side condition
  is what makes it triangular.
* `bareRow_union`: a parent whose flip set is the disjoint union of its
  children's is their sum, so joint rank of the family fails
  (`nested_rows_dependent`); the endpoint groups never put all three in one
  group.
-/

noncomputable section
open MBL Finset Matrix
open scoped BigOperators

namespace ImbrieModel.EndpointPivot

open Multiscale.JointWindow

/-- A bare row: signed longitudinal field sum over the flip set `I`, coefficient
`2 σ`, plus an offset that depends only on the transverse and bond streams. -/
def bareRow (I : Finset ℤ) (σ : ℤ → ℝ) (off : Stream × Stream → ℝ) (ω : Disorder) : ℝ :=
  2 * ∑ y ∈ I, σ y * field ω y + off ω.2

/-- The matrix of partial derivatives of the rows of one group, labelled by their
pivots `v ∈ S`, in the pivot fields `w ∈ S`. -/
def pivotJacobian (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ) : Matrix S S ℝ :=
  fun v w => if (w : ℤ) ∈ I v then 2 * σ v w else 0

theorem measurable_bareRow (I : Finset ℤ) (σ : ℤ → ℝ) {off : Stream × Stream → ℝ}
    (moff : Measurable off) : Measurable (bareRow I σ off) := by
  unfold bareRow field
  refine (measurable_const.mul (Finset.measurable_sum _ fun y _ =>
    measurable_const.mul ((measurable_pi_apply y).comp measurable_fst))).add (moff.comp measurable_snd)

/-- **The rows are affine in the pivot fields, with matrix `pivotJacobian`.** -/
theorem bareRow_replacePivots (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ)
    (off : S → Stream × Stream → ℝ) (ω : Disorder) (x : S → ℝ) (v : S) :
    bareRow (I v) (σ v) (off v) (replacePivots S ω x) =
      (pivotJacobian S I σ *ᵥ x) v + bareRow ((I v).filter (· ∉ S)) (σ v) (off v) ω := by
  classical
  have split := (sum_filter_add_sum_filter_not (I v) (· ∈ S)
    (fun y => σ v y * field (replacePivots S ω x) y))
  have outside : ∑ y ∈ (I v).filter (· ∉ S), σ v y * field (replacePivots S ω x) y =
      ∑ y ∈ (I v).filter (· ∉ S), σ v y * field ω y := by
    refine sum_congr rfl fun y hy => ?_
    have hy' : y ∉ S := (mem_filter.mp hy).2
    simp [field, replacePivots, Function.updateFinset, hy']
  have inside : ∑ y ∈ (I v).filter (· ∈ S), σ v y * field (replacePivots S ω x) y =
      ∑ w : S, (if (w : ℤ) ∈ I v then σ v w * x w else 0) := by
    rw [← sum_filter]
    refine sum_bij' (fun y hy => ⟨y, (mem_filter.mp hy).2⟩) (fun w _ => w.val)
      (fun y hy => by simp [(mem_filter.mp hy).1]) (fun w hw => by simpa using hw)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => ?_)
    have hy' : y ∈ S := (mem_filter.mp hy).2
    simp [field, replacePivots, Function.updateFinset, hy']
  have mv : (pivotJacobian S I σ *ᵥ x) v = 2 * ∑ w : S, (if (w : ℤ) ∈ I v then σ v w * x w else 0) := by
    simp only [mulVec, dotProduct, pivotJacobian, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have h2 : (replacePivots S ω x).2 = ω.2 := rfl
  rw [bareRow, bareRow, mv, ← split, outside, inside, h2]
  ring

/-- Right group: every flip site is at most the pivot ⇒ lower triangular. -/
theorem pivotJacobian_isLowerTriangular (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ)
    (right : ∀ v : S, ∀ y ∈ I v, y ≤ v) : (pivotJacobian S I σ).IsLowerTriangular := by
  intro v w hvw
  have hlt : (v : ℤ) < w := hvw
  have hw : (w : ℤ) ∉ I v := fun hw => absurd (right v w hw) (not_le.mpr hlt)
  simp [pivotJacobian, hw]

/-- Left group: every flip site is at least the pivot ⇒ upper triangular. -/
theorem pivotJacobian_isUpperTriangular (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ)
    (left : ∀ v : S, ∀ y ∈ I v, (v : ℤ) ≤ y) : (pivotJacobian S I σ).IsUpperTriangular := by
  intro v w hvw
  have hlt : (w : ℤ) < v := hvw
  have hw : (w : ℤ) ∉ I v := fun hw => absurd (left v w hw) (not_le.mpr hlt)
  simp [pivotJacobian, hw]

/-- The pivot of a row of the group lies at the selected end of its flip set. -/
def AtEnd (side : Bool) (v : ℤ) (y : ℤ) : Prop := cond side (y ≤ v) (v ≤ y)

/-- **Triangular Jacobian.** In a group with all pivots on the same side, the
determinant in the pivot fields is the product of the diagonal entries
`2 σ_v(v)`. -/
theorem pivotJacobian_det (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ) (side : Bool)
    (hend : ∀ v : S, ∀ y ∈ I v, AtEnd side v y) (mem : ∀ v : S, (v : ℤ) ∈ I v) :
    (pivotJacobian S I σ).det = ∏ v : S, 2 * σ v v := by
  have diag : ∀ v : S, pivotJacobian S I σ v v = 2 * σ v v := fun v => by
    simp [pivotJacobian, mem v]
  cases side
  · rw [det_of_isUpperTriangular (pivotJacobian_isUpperTriangular S I σ hend)]
    exact prod_congr rfl fun v _ => diag v
  · rw [det_of_isLowerTriangular _ (pivotJacobian_isLowerTriangular S I σ hend)]
    exact prod_congr rfl fun v _ => diag v

/-- `|det| = 2^m` when the diagonal signs are units. -/
theorem pivotJacobian_abs_det (S : Finset ℤ) (I : S → Finset ℤ) (σ : S → ℤ → ℝ) (side : Bool)
    (hend : ∀ v : S, ∀ y ∈ I v, AtEnd side v y) (mem : ∀ v : S, (v : ℤ) ∈ I v)
    (unit : ∀ v : S, |σ v v| = 1) :
    |(pivotJacobian S I σ).det| = 2 ^ S.card := by
  rw [pivotJacobian_det S I σ side hend mem, Finset.abs_prod]
  simp only [abs_mul, unit, abs_two, mul_one, prod_const, card_univ, Fintype.card_coe]

/-- A parent whose flip set is the disjoint union of two children's is the sum of
the two children (offsets add). -/
theorem bareRow_union {I₁ I₂ : Finset ℤ} (hd : Disjoint I₁ I₂) (σ : ℤ → ℝ)
    (off₁ off₂ : Stream × Stream → ℝ) (ω : Disorder) :
    bareRow (I₁ ∪ I₂) σ (off₁ + off₂) ω = bareRow I₁ σ off₁ ω + bareRow I₂ σ off₂ ω := by
  simp only [bareRow, sum_union hd, Pi.add_apply]
  ring

/-- **Joint rank fails for nested rows.** Children `{0,1}`, `{2,3}` and their parent
`{0,1,2,3}`: on every fiber of the four fields the parent minus the two
children is constant, so the `3 × 4` Jacobian has rank at most two and no
choice of three pivots gives an invertible matrix. -/
theorem nested_rows_dependent (σ : ℤ → ℝ) (off₁ off₂ : Stream × Stream → ℝ) (ω : Disorder)
    (x : ({0, 1, 2, 3} : Finset ℤ) → ℝ) :
    bareRow {0, 1, 2, 3} σ (off₁ + off₂) (replacePivots {0, 1, 2, 3} ω x) -
      bareRow {0, 1} σ off₁ (replacePivots {0, 1, 2, 3} ω x) -
      bareRow {2, 3} σ off₂ (replacePivots {0, 1, 2, 3} ω x) = 0 := by
  have u := bareRow_union (I₁ := {0, 1}) (I₂ := {2, 3}) (by decide) σ off₁ off₂
    (replacePivots {0, 1, 2, 3} ω x)
  have : ({0, 1} ∪ {2, 3} : Finset ℤ) = {0, 1, 2, 3} := by decide
  rw [this] at u
  rw [u]
  ring

/-- **Repository convention.** A difference of bare energies (`Model.bareEnergy`)
is a bare row: flip set `o + F` with `F` the flipped sites, coefficient
`2 σ = -2 spinSign(s)`, and an offset depending on the bonds only. -/
theorem bareEnergy_sub_eq {L : ℕ} (o : ℤ) (s s' : Config L) :
    ∃ off : Stream × Stream → ℝ, Measurable off ∧ ∀ ω : Disorder,
      bareEnergy ω o s' - bareEnergy ω o s =
        bareRow ((univ.filter fun i : Fin L => s' i ≠ s i).image fun i : Fin L => o + ((i : ℕ) : ℤ))
          (Function.extend (fun i : Fin L => o + ((i : ℕ) : ℤ)) (fun i => -spinSign (s i)) 0)
          off ω := by
  classical
  let e : Fin L → ℤ := fun i => o + ((i : ℕ) : ℤ)
  have einj : Function.Injective e := fun i j h => Fin.ext (by simpa [e] using h)
  let bonds (y : Stream × Stream) (t : Config L) : ℝ :=
    ∑ k : Fin (L + 1), y.2 (o + (k.val : ℤ) - 1) * leftSpin t k * rightSpin t k
  refine ⟨fun y => bonds y s' - bonds y s, ?_, fun ω => ?_⟩
  · refine (Finset.measurable_sum _ fun k _ => ?_).sub (Finset.measurable_sum _ fun k _ => ?_) <;>
      exact ((measurable_pi_apply _).comp measurable_snd).mul_const _ |>.mul_const _
  have flipSign (i : Fin L) (h : s' i ≠ s i) : spinSign (s' i) = -spinSign (s i) := by
    revert h
    generalize s' i = b'
    generalize s i = b
    fin_cases b <;> fin_cases b' <;> simp [spinSign]
  have fields : ∑ i : Fin L, field ω (o + i) * spinSign (s' i) -
      ∑ i : Fin L, field ω (o + i) * spinSign (s i) =
      2 * ∑ i ∈ univ.filter (fun i : Fin L => s' i ≠ s i), (-spinSign (s i)) * field ω (o + i) := by
    rw [← sum_sub_distrib, mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : s' i = s i
    · simp [h]
    · simp [h, flipSign i h]; ring
  simp only [bareEnergy, bareRow]
  rw [sum_image (fun i _ j _ h => einj h)]
  have ext (i : Fin L) : Function.extend e (fun i => -spinSign (s i)) 0 (e i) = -spinSign (s i) :=
    einj.extend_apply _ _ i
  simp only [e] at ext
  simp only [e, bonds, field, bond] at fields ⊢
  simp only [ext]
  linear_combination fields

end ImbrieModel.EndpointPivot
