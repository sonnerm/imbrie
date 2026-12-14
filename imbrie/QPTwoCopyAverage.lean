import imbrie.I1WPrim
import imbrie.QURLSmear
import imbrie.QUNearAlg

/-! # Two-copy comparison through the actual completed-state average

The weights are the original `I1WPrim.wt`, with pairwise disjoint cores and
physical gates in `[0,1]`. Their positivity and normalization are discharged.
The shell modulus is transported through the original `I1WPrim.shellS` with no
loss when the core list and plus label agree. Motion of gates or core data is
not silently discarded. The radial-cap corollary requires a common cap radius.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL I1WPrim
namespace TwoCopyAverage
variable {L : ℕ}

lemma agree_nonneg (S : Finset (Fin L)) (z y : Config L) : 0 ≤ agree S z y := by
  unfold agree
  split_ifs <;> norm_num

lemma wt_nonneg (cs : Units L) (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (z y : Config L) : 0 ≤ wt cs z y := by
  unfold wt
  refine mul_nonneg ?_ (agree_nonneg _ _ _)
  apply List.prod_nonneg
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact add_nonneg (mul_nonneg (hg c hc).1 (agree_nonneg _ _ _))
    (div_nonneg (sub_nonneg.mpr (hg c hc).2) (by positivity))

/-- Exact normalization, obtained from the source averaging identity on the empty support. -/
lemma wt_sum (cs : Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (z : Config L) : ∑ y, wt cs z y = 1 := by
  have h := QURLSmear.sum_wt (∅ : Finset (Fin L)) z (fun _ => (1 : ℂ))
    (by intros; rfl) cs hd (by intro c hc hne; simp at hne)
  simp only [mul_one] at h
  exact_mod_cast h

/-- An actual common completed-state average preserves any uniform two-copy operator bound. -/
theorem average_two (cs : Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1) (z : Config L) (A A' : Config L → Op L)
    {K : ℝ} (hK : ∀ y, ‖A' y - A y‖ ≤ K) :
    ‖(∑ y, ((wt cs z y : ℝ) : ℂ) • A' y) -
        ∑ y, ((wt cs z y : ℝ) : ℂ) • A y‖ ≤ K := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ y, (((wt cs z y : ℝ) : ℂ) • A' y - ((wt cs z y : ℝ) : ℂ) • A y)‖
        ≤ ∑ y, ‖((wt cs z y : ℝ) : ℂ) • A' y - ((wt cs z y : ℝ) : ℂ) • A y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y, wt cs z y * K := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (wt_nonneg cs hg z y)]
      exact mul_le_mul_of_nonneg_left (hK y) (wt_nonneg cs hg z y)
    _ = K := by rw [← Finset.sum_mul, wt_sum cs hd z, one_mul]

/-- The same statement for the exact shell used by the completed primitive. -/
theorem shellS_two (P : PX.Params) (cs : Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (X X' : PX.State L) (i : X.ord.idx) (i' : X'.ord.idx)
    (t : PX.ShellIx X.aIdx) (t' : PX.ShellIx X'.aIdx)
    (hplus : X'.plus = X.plus) {K : ℝ}
    (hK : ∀ y, ‖PX.Weak.A P { X' with plus := y } i' t' -
      PX.Weak.A P { X with plus := y } i t‖ ≤ K) :
    ‖shellS P cs X' i' t' - shellS P cs X i t‖ ≤ K := by
  unfold shellS
  rw [hplus]
  exact average_two cs hd hg X.plus _ _ hK

/-- A common radial cap costs at most the already established factor two. -/
theorem capped_shellS_two (P : PX.Params) (cs : Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (X X' : PX.State L) (i : X.ord.idx) (i' : X'.ord.idx)
    (t : PX.ShellIx X.aIdx) (t' : PX.ShellIx X'.aIdx)
    (hplus : X'.plus = X.plus) {K M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ y, ‖PX.Weak.A P { X' with plus := y } i' t' -
      PX.Weak.A P { X with plus := y } i t‖ ≤ K) :
    ‖QUNearAlg.radial M (shellS P cs X' i' t') • shellS P cs X' i' t' -
      QUNearAlg.radial M (shellS P cs X i t) • shellS P cs X i t‖ ≤ 2 * K :=
  (QUNearAlg.norm_radial_smul_sub_le hM _ _).trans
    (mul_le_mul_of_nonneg_left (shellS_two P cs hd hg X X' i i' t t' hplus hK) zero_le_two)

/-- Motion of the actual averaging weights, with no equality of gates assumed. -/
theorem average_weight_motion (cs cs' : Units L) (z z' : Config L)
    (A : Config L → Op L) {M : ℝ} (hA : ∀ y, ‖A y‖ ≤ M) :
    ‖(∑ y, ((wt cs' z' y : ℝ) : ℂ) • A y) -
      ∑ y, ((wt cs z y : ℝ) : ℂ) • A y‖ ≤
      (∑ y, |wt cs' z' y - wt cs z y|) * M := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ y, (((wt cs' z' y : ℝ) : ℂ) • A y - ((wt cs z y : ℝ) : ℂ) • A y)‖
        ≤ ∑ y, ‖((wt cs' z' y : ℝ) : ℂ) • A y - ((wt cs z y : ℝ) : ℂ) • A y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ y, |wt cs' z' y - wt cs z y| * M := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hA y) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Both sources of change are retained: kernel motion and completed-weight motion. -/
theorem average_two_moving (cs cs' : Units L)
    (hd' : cs'.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg' : ∀ c ∈ cs', 0 ≤ c.2 ∧ c.2 ≤ 1) (z z' : Config L)
    (A A' : Config L → Op L) {K M : ℝ}
    (hK : ∀ y, ‖A' y - A y‖ ≤ K) (hA : ∀ y, ‖A y‖ ≤ M) :
    ‖(∑ y, ((wt cs' z' y : ℝ) : ℂ) • A' y) -
      ∑ y, ((wt cs z y : ℝ) : ℂ) • A y‖ ≤
      K + (∑ y, |wt cs' z' y - wt cs z y|) * M := by
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (∑ y, ((wt cs' z' y : ℝ) : ℂ) • A y) _).trans
      (add_le_add (average_two cs' hd' hg' z' A A' hK)
        (average_weight_motion cs cs' z z' A hA))

/-- The actual completed-shell comparison, including gate/weight motion. -/
theorem shellS_two_moving (P : PX.Params) (cs cs' : Units L)
    (hd' : cs'.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg' : ∀ c ∈ cs', 0 ≤ c.2 ∧ c.2 ≤ 1)
    (X X' : PX.State L) (i : X.ord.idx) (i' : X'.ord.idx)
    (t : PX.ShellIx X.aIdx) (t' : PX.ShellIx X'.aIdx) {K M : ℝ}
    (hK : ∀ y, ‖PX.Weak.A P { X' with plus := y } i' t' -
      PX.Weak.A P { X with plus := y } i t‖ ≤ K)
    (hA : ∀ y, ‖PX.Weak.A P { X with plus := y } i t‖ ≤ M) :
    ‖shellS P cs' X' i' t' - shellS P cs X i t‖ ≤
      K + (∑ y, |wt cs' X'.plus y - wt cs X.plus y|) * M :=
  average_two_moving cs cs' hd' hg' X.plus X'.plus _ _ hK hA

end TwoCopyAverage
