import imbrie.ext.bounded_mbl.PrefixFieldWindow
import imbrie.ext.bounded_mbl.RangeSplit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Simultaneous gap tests on a rectangular field record -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL
variable {L : ℕ} {ι : Type*} [Fintype ι]

/-- Signed responses of the tested gaps to the unread fields. -/
def fieldResponseMatrix (U : unitaryGroup (Config L) ℂ) (i : ι → Fin L)
    (s t : ι → Config L) : Matrix ι ι ℝ :=
  fun a b => (frameGap U (siteOp (i b) (pauli 2)) (s a) (t a)).re

/-- The affine identity for simultaneous increments from an arbitrary physical
reference Hamiltonian. The frame and the tested pairs are fixed on this cell. -/
theorem frameGap_field_increments (U : unitaryGroup (Config L) ℂ) (H : Op L)
    (i : ι → Fin L) (s t : ι → Config L) (h : ι → ℝ) (a : ι) :
    (frameGap U (H + ∑ b, (h b : ℂ) • siteOp (i b) (pauli 2)) (s a) (t a)).re =
      (frameGap U H (s a) (t a)).re + (fieldResponseMatrix U i s t *ᵥ h) a := by
  simp only [frameGap, inEigenbasis, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    fieldResponseMatrix, Matrix.mulVec, dotProduct]
  simp only [mul_comm (_ : ℝ) (h _), mul_sub, Finset.sum_sub_distrib]
  abel

variable [DecidableEq ι]

/-- A column margin costs one factor per tested gap, even for a nonsymmetric
response matrix. -/
theorem det_lower_of_column_margin (M : Matrix ι ι ℝ) {g : ℝ} (hg : 0 ≤ g)
    (margin : ∀ k, g + ∑ j ∈ Finset.univ.erase k, |M j k| ≤ |M k k|) :
    g ^ Fintype.card ι ≤ |M.det| := by
  let B : Matrix ι ι ℂ := M.transpose.map Complex.ofRealHom
  have each (z : ℂ) (hz : z ∈ B.charpoly.roots) : g ≤ ‖z‖ := by
    have eig : Module.End.HasEigenvalue B.toLin' z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball eig
    rw [mem_closedBall_iff_norm'] at hk
    have tri := norm_sub_le_norm_sub_add_norm_sub (B k k) z 0
    simp only [sub_zero] at tri
    change ‖(M k k : ℂ) - z‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖(M j k : ℂ)‖ at hk
    change ‖(M k k : ℂ)‖ ≤ ‖(M k k : ℂ) - z‖ + ‖z‖ at tri
    simp only [Complex.norm_real, Real.norm_eq_abs] at tri hk
    linarith only [tri, hk, margin k]
  have prod (m : Multiset ℂ) (hm : ∀ z ∈ m, g ≤ ‖z‖) : g ^ m.card ≤ ‖m.prod‖ := by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, norm_mul, mul_comm ‖a‖]
      exact mul_le_mul (ih (fun z hz => hm z (Multiset.mem_cons_of_mem hz)))
        (hm a (Multiset.mem_cons_self ..)) hg (norm_nonneg _)
  have h := prod B.charpoly.roots each
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    ← Matrix.det_eq_prod_roots_charpoly] at h
  have det : B.det = (M.det : ℂ) := (Complex.ofRealHom.map_det M.transpose).symm.trans
    (congrArg Complex.ofRealHom M.det_transpose)
  simpa only [det, Complex.norm_real, Real.norm_eq_abs] using h

/-- Simultaneous affine windows on a finite family of uniform field coordinates. -/
theorem linear_window_volume (M : Matrix ι ι ℝ) (E : Set (ι → ℝ)) (c w : ι → ℝ)
    (nz : M.det ≠ 0) (cover : ∀ h ∈ E, ∀ a, |(M *ᵥ h) a - c a| ≤ w a) :
    volume E ≤ ENNReal.ofReal |M.det|⁻¹ * ∏ a, ENNReal.ofReal (2 * w a) := by
  let W := Icc (fun a => c a - w a) (fun a => c a + w a)
  have pre : E ⊆ M.toLin' ⁻¹' W := by
    intro h hh
    change (∀ a, c a - w a ≤ (M *ᵥ h) a) ∧ (∀ a, (M *ᵥ h) a ≤ c a + w a)
    constructor <;> intro a <;> linarith only [(abs_le.mp (cover h hh a)).1, (abs_le.mp (cover h hh a)).2]
  refine (measure_mono pre).trans_eq ?_
  rw [Measure.addHaar_preimage_linearMap volume (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv, Real.volume_Icc_pi]
  simp only [add_sub_sub_cancel, ← two_mul]

/-- Volume inside any parent rectangle. Dividing by the parent volume gives
the conditional probability for independent uniform unread fields. -/
theorem joint_prefix_window (U : unitaryGroup (Config L) ℂ) (H : Op L)
    (i : ι → Fin L) (s t : ι → Config L) (lo hi c w : ι → ℝ) {g : ℝ}
    (hg : 0 < g) (margin : ∀ k, g + ∑ j ∈ Finset.univ.erase k,
      |fieldResponseMatrix U i s t j k| ≤ |fieldResponseMatrix U i s t k k|) :
    volume {h ∈ Icc lo hi | ∀ a,
      |(frameGap U (H + ∑ b, (h b : ℂ) • siteOp (i b) (pauli 2)) (s a) (t a)).re - c a| ≤ w a} ≤
      ENNReal.ofReal ((g ^ Fintype.card ι)⁻¹) * ∏ a, ENNReal.ofReal (2 * w a) := by
  let M := fieldResponseMatrix U i s t
  let center a := c a - (frameGap U H (s a) (t a)).re
  have lower := det_lower_of_column_margin M hg.le margin
  have pos : 0 < |M.det| := (pow_pos hg _).trans_le lower
  refine (linear_window_volume M _ center w (abs_pos.mp pos) ?_).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hg _) lower)) _)
  rintro h ⟨_, hits⟩ a
  have hit := hits a
  rw [frameGap_field_increments] at hit
  dsimp only [M, center]
  rwa [show ∀ x y z : ℝ, x - (y-z) = z+x-y by intros; ring]

/-- A gap certified with a buffer survives every later diagonal update up to
the accumulated local strength on its changed occupations. -/
theorem gap_after_local_updates {κ : ℕ → Type*} [∀ j, Fintype (κ j)]
    (R : (j : ℕ) → Interaction L (κ j)) (e : ℕ → Config L → ℝ) (b : ℕ → ℝ)
    (s t : Config L) (F : Finset (Fin L)) (agree : ∀ k ∉ F, s k = t k)
    (n : ℕ) (step : ∀ j < n, ∀ u, e (j+1) u = e j u + (R j).energy u)
    (bound : ∀ j < n, (R j).Bounded 0 (b j)) :
    |e 0 s - e 0 t| - 2 * F.card * ∑ j ∈ Finset.range n, b j ≤ |e n s - e n t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
      (fun j hj => bound j (Nat.lt_succ_of_lt hj))
    have inc := Interaction.energy_difference_le (bound n (Nat.lt_succ_self n)) agree
    have tri := abs_sub (e (n+1) s - e (n+1) t) ((R n).energy s - (R n).energy t)
    rw [show (e (n+1) s - e (n+1) t) - ((R n).energy s - (R n).energy t) =
        e n s - e n t by rw [step n (Nat.lt_succ_self n), step n (Nat.lt_succ_self n)]; ring] at tri
    rw [Finset.sum_range_succ, mul_add]
    linarith only [prev, inc, tri]

omit [DecidableEq ι] in
/-- Local terms of a transported charge can affect several disjoint
transitions. A term meets at most as many changed sets as it has sites. -/
theorem disjoint_gap_variation {κ : Type*} [Fintype κ] (R : Interaction L κ)
    (s t : ι → Config L) (separate : ∀ x j k, s j x ≠ t j x → s k x ≠ t k x → j = k) :
    (∑ j, |R.energy (s j) - R.energy (t j)|) ≤
      2 * ∑ k, (R.region k).card * ‖R.term k‖ := by
  classical
  let d (j : ι) (k : κ) := ((R.term k) (s j) (s j)).re - ((R.term k) (t j) (t j)).re
  let hits (k : κ) := Finset.univ.filter fun j => ∃ x ∈ R.region k, s j x ≠ t j x
  have count (k : κ) : (hits k).card ≤ (R.region k).card := by
    have find (j) (hj : j ∈ hits k) : ∃ x ∈ R.region k, s j x ≠ t j x := (Finset.mem_filter.mp hj).2
    let pick (j : ι) := if h : j ∈ hits k then some (find j h).choose else none
    have mem (j) (hj : j ∈ hits k) : (find j hj).choose ∈ R.region k := (find j hj).choose_spec.1
    have flip (j) (hj : j ∈ hits k) : s j (find j hj).choose ≠ t j (find j hj).choose :=
      (find j hj).choose_spec.2
    exact Finset.card_le_card_of_injOn (fun j => pick j)
      (t := (R.region k).map ⟨some, Option.some_injective _⟩)
      (by
        intro j hj
        change j ∈ hits k at hj
        exact Finset.mem_map.mpr ⟨_, mem j hj, by simp [pick, hj]⟩)
      (by
        intro j hj l hl eq
        change j ∈ hits k at hj
        change l ∈ hits k at hl
        have same : (find j hj).choose = (find l hl).choose := by simpa [pick,hj,hl] using eq
        exact separate _ j l (flip j hj) (same.symm ▸ flip l hl))
      |>.trans_eq (Finset.card_map _)
  have column (k : κ) : ∑ j, |d j k| ≤ 2 * ((R.region k).card * ‖R.term k‖) := by
    have zero (j : ι) (_ : j ∈ Finset.univ) (out : j ∉ hits k) : |d j k| = 0 := by
      have same : ∀ x ∈ R.region k, s j x = t j x := fun x hx => by_contra fun ne =>
        out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ne⟩)
      simp [d, R.diagonal_entry_congr k _ _ same]
    rw [← Finset.sum_subset (Finset.subset_univ (hits k)) zero]
    have bound (u : Config L) : |((R.term k) u u).re| ≤ ‖R.term k‖ :=
      (Complex.abs_re_le_norm _).trans (entry_le_norm ..)
    calc
      _ ≤ ∑ _j ∈ hits k, 2 * ‖R.term k‖ := Finset.sum_le_sum fun j _ =>
        (abs_sub ..).trans (by linarith only [bound (s j), bound (t j)])
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast count k) (norm_nonneg _)) (by norm_num)
  simp only [Interaction.energy, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Finset.abs_sum_le_sum_abs (d j) Finset.univ).trans (by
      rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => column k)

/-- Transfer the joint window margin to a later interacting frame using the
support sizes of the changes in its diagonal charge observables. -/
theorem field_margin_after_rotation {κ : Type*} [Fintype κ]
    (U V : unitaryGroup (Config L) ℂ) (i : ι → Fin L) (s t : ι → Config L)
    (R : ι → Interaction L κ)
    (charge : ∀ k u, ((inEigenbasis V (siteOp (i k) (pauli 2))) u u).re =
      ((inEigenbasis U (siteOp (i k) (pauli 2))) u u).re + (R k).energy u)
    (separate : ∀ x j k, s j x ≠ t j x → s k x ≠ t k x → j = k)
    {g a : ℝ} (margin : ∀ k, g + ∑ j ∈ Finset.univ.erase k,
      |fieldResponseMatrix U i s t j k| ≤ |fieldResponseMatrix U i s t k k|)
    (budget : ∀ k, 2 * ∑ b, ((R k).region b).card * ‖(R k).term b‖ ≤ a) (k : ι) :
    g - a + ∑ j ∈ Finset.univ.erase k, |fieldResponseMatrix V i s t j k| ≤
      |fieldResponseMatrix V i s t k k| := by
  let old j := fieldResponseMatrix U i s t j k
  let new j := fieldResponseMatrix V i s t j k
  let d j := (R k).energy (s j) - (R k).energy (t j)
  have eq (j) : new j = old j + d j := by
    simp only [new, old, d, fieldResponseMatrix, frameGap, Complex.sub_re, charge]
    ring
  have err : ∑ j, |d j| ≤ a := (disjoint_gap_variation (R k) s t separate).trans (budget k)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at err
  have diag : |old k| ≤ |new k| + |d k| := by
    simpa only [eq k, add_sub_cancel_right] using abs_sub (new k) (d k)
  have off : (∑ j ∈ Finset.univ.erase k, |new j|) ≤
      (∑ j ∈ Finset.univ.erase k, |old j|) + ∑ j ∈ Finset.univ.erase k, |d j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (eq j ▸ abs_add_le (old j) (d j))
  change g - a + _ ≤ |new k|
  change g - a + (∑ j ∈ Finset.univ.erase k, |new j|) ≤ _
  have oldMargin : g + (∑ j ∈ Finset.univ.erase k, |old j|) ≤ |old k| := margin k
  linarith only [oldMargin, off, diag, err]

end BoundedMBL
