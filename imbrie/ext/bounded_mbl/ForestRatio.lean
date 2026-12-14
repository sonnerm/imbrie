import imbrie.ext.bounded_mbl.ExcursionMoment
import imbrie.ext.bounded_mbl.EndpointResampling
import imbrie.ext.anderson.Resample

/-! # Fractional moments along a path with a fresh field at each hop -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

/-- A pin-changing affine gap on one original uniform field. The inverse
uses Lean's value zero at its single null pole. -/
theorem fresh_gap_moment (c : ℝ) {s : ℝ} (hs : 0 < s) (small : s < 1) :
    (∫⁻ h, ENNReal.ofReal (((2*|h-c|)⁻¹)^s) ∂WeakLink.unif) ≤
      ENNReal.ofReal (((1/2:ℝ)^s)/(1-s)) := by
  apply fractionalMoment_of_weakTail WeakLink.unif (fun h => (2*|h-c|)⁻¹)
    (fun _ => by positivity) (by fun_prop) _ s (by norm_num) hs small
  intro t ht
  apply unif_le_of_diameter
  have bound (x : ℝ) (hit : t ≤ (2*|x-c|)⁻¹) : |x-c| ≤ (1/2:ℝ)/t := by
    by_cases zero : |x-c|=0
    · rw [zero]; positivity
    have pos : 0 < 2*|x-c| := mul_pos (by norm_num) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm zero))
    rw [inv_eq_one_div,le_div_iff₀ pos] at hit
    rw [le_div_iff₀ ht]; linarith
  intro x hx y hy
  linarith [abs_sub_le x c y,abs_sub_comm c y,bound x hx,bound y hy]

/-- Summing arbitrary backtracks on a two-site intermediate block gives
the diagonal resolvent b/(2*(u-h)*b-k²). Conditional on its other gap b,
the number of visits costs nothing in its fractional moment. -/
theorem resummed_backtrack_moment (u k b : ℝ) (hb : b ≠ 0) {s : ℝ} (hs : 0 < s) (small : s < 1) :
    (∫⁻ h, ENNReal.ofReal (|b/(2*(u-h)*b-k^2)|^s) ∂WeakLink.unif) ≤
      ENNReal.ofReal (((1/2:ℝ)^s)/(1-s)) := by
  let c := u-k^2/(2*b)
  have eq (h : ℝ) : |b/(2*(u-h)*b-k^2)| = (2*|h-c|)⁻¹ := by
    have fac : 2*(u-h)*b-k^2=b*(2*(c-h)) := by dsimp [c]; field_simp; ring
    rw [fac,div_mul_eq_div_div,div_self hb,one_div,abs_inv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm c h]
  simp_rw [eq]
  exact fresh_gap_moment c hs small

/-- Earlier gaps may share old fields arbitrarily. With those fields fixed,
the current gap must be affine in a new pivot with slope of magnitude two.
No common denominator floor enters the product. -/
theorem fresh_path_moment (gap : ℕ → Disorder → ℝ) (pivot : ℕ → ℕ)
    (meas : ∀ m, Measurable (gap m))
    (earlier : ∀ m i, i < m → ∀ ω h, gap i (Function.update ω (pivot m) h) = gap i ω)
    (fresh : ∀ m ω, ∃ c : ℝ, ∀ h, |gap m (Function.update ω (pivot m) h)| = 2*|h-c|)
    {s : ℝ} (hs : 0 < s) (small : s < 1) (n : ℕ) :
    (∫⁻ ω, ∏ i ∈ Finset.range n, ENNReal.ofReal ((|gap i ω|⁻¹)^s) ∂law) ≤
      (ENNReal.ofReal (((1/2:ℝ)^s)/(1-s)))^n := by
  let X (i : ℕ) (ω : Disorder) := ENNReal.ofReal ((|gap i ω|⁻¹)^s)
  let F (m : ℕ) (ω : Disorder) := ∏ i ∈ Finset.range m, X i ω
  let C := ENNReal.ofReal (((1/2:ℝ)^s)/(1-s))
  have mx (i) : Measurable (X i) := ((meas i).abs.inv.pow_const s).ennreal_ofReal
  have mf (m) : Measurable (F m) := Finset.measurable_prod _ (fun i _ => mx i)
  change (∫⁻ ω, F n ω ∂law) ≤ C^n
  induction n with
  | zero => simp [F]
  | succ m ih =>
    have old (ω : Disorder) (h : ℝ) : F m (Function.update ω (pivot m) h) = F m ω := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [X,earlier m i (Finset.mem_range.mp hi)]
    calc
      _ = ∫⁻ ω, ∫⁻ h, F (m+1) (Function.update ω (pivot m) h) ∂WeakLink.unif ∂law :=
        Anderson.lintegral_resample WeakLink.unif (pivot m) _ (mf (m+1))
      _ ≤ ∫⁻ ω, F m ω*C ∂law := by
        apply lintegral_mono
        intro ω
        obtain ⟨c,eq⟩ := fresh m ω
        have split (h : ℝ) : F (m+1) (Function.update ω (pivot m) h) =
            F m ω * ENNReal.ofReal (((2*|h-c|)⁻¹)^s) := by
          rw [show F (m+1) (Function.update ω (pivot m) h) =
            F m (Function.update ω (pivot m) h)*X m (Function.update ω (pivot m) h)
            from Finset.prod_range_succ ..,old]
          simp only [X,eq]
        simp_rw [split]
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul_right (fresh_gap_moment c hs small) _
      _ ≤ C^(m+1) := by rw [lintegral_mul_const _ (mf m),pow_succ]; exact mul_le_mul_left ih C

/-- A weighted product of conditional costs. Previous factors and the initial
weight may share disorder but must be invariant under the new resampling. -/
theorem fresh_weighted_product (F : ℕ → Disorder → ℝ≥0∞) (q : ℕ → ℕ)
    (W : Disorder → ℝ≥0∞) (mw : Measurable W) (mf : ∀ i, Measurable (F i))
    (base : ∀ i ω h, W (Function.update ω (q i) h)=W ω)
    (past : ∀ m i, i < m → ∀ ω h, F i (Function.update ω (q m) h)=F i ω)
    (C : ℕ → ℝ≥0∞) (fiber : ∀ i, ∀ᵐ ω ∂law,
      (∫⁻ h, F i (Function.update ω (q i) h) ∂WeakLink.unif) ≤ C i)
    (n : ℕ) :
    (∫⁻ ω, W ω*∏ i ∈ Finset.range n, F i ω ∂law) ≤ (∫⁻ ω, W ω ∂law)*∏ i ∈ Finset.range n, C i := by
  let P (m : ℕ) (ω : Disorder) := W ω*∏ i ∈ Finset.range m, F i ω
  have mp (m : ℕ) : Measurable (P m) := mw.mul (Finset.measurable_prod _ (fun i _ => mf i))
  change (∫⁻ ω, P n ω ∂law) ≤ _
  induction n with
  | zero => simp [P]
  | succ m ih =>
    have same (ω : Disorder) (h : ℝ) : P m (Function.update ω (q m) h)=P m ω := by
      simp only [P,base]
      congr 1
      exact Finset.prod_congr rfl (fun i hi => past m i (Finset.mem_range.mp hi) ω h)
    have split (ω) : P (m+1) ω=P m ω*F m ω := by simp [P,Finset.prod_range_succ,mul_assoc]
    calc
      _ = ∫⁻ ω, ∫⁻ h, P (m+1) (Function.update ω (q m) h) ∂WeakLink.unif ∂law :=
        Anderson.lintegral_resample WeakLink.unif (q m) _ (mp _)
      _ ≤ ∫⁻ ω, P m ω*C m ∂law := by
        apply lintegral_mono_ae
        filter_upwards [fiber m] with ω hω
        simp_rw [split,same]
        have mh : Measurable (fun h => F m (Function.update ω (q m) h)) :=
          (mf m).comp (measurable_update ω)
        rw [lintegral_const_mul _ mh]
        exact mul_le_mul_right hω _
      _ ≤ _ := by
        rw [lintegral_mul_const _ (mp m),Finset.prod_range_succ,← mul_assoc]
        exact mul_le_mul_left ih (C m)

namespace GapTree

/-- Coefficients in a linear relation among the energy-gap rows of a binary product.
At a leaf the relation evaluates to the sum of the coefficients on its root path,
times the signed direction of that leaf's hop. -/
inductive Relation where
  | leaf (weight : ℝ)
  | branch (weight : ℝ) (left right : Relation)

def Relation.weight : Relation → ℝ
  | .leaf w | .branch w _ _ => w

/-- Give siblings opposite colors. In a relation supported on one color the
excluded child of each branch has coefficient zero. -/
def Relation.oneColor (excludeLeft : Bool) : Relation → Prop
  | .leaf _ => True
  | .branch _ l r =>
    (if excludeLeft then l.weight else r.weight) = 0 ∧
      l.oneColor excludeLeft ∧ r.oneColor excludeLeft

def Relation.zeroLeafSums (prefixSum : ℝ) : Relation → Prop
  | .leaf w => prefixSum + w = 0
  | .branch w l r => l.zeroLeafSums (prefixSum + w) ∧ r.zeroLeafSums (prefixSum + w)

def Relation.allZero : Relation → Prop
  | .leaf w => w = 0
  | .branch w l r => w = 0 ∧ l.allZero ∧ r.allZero

private theorem root_sum (t : Relation) (side : Bool) (a : ℝ)
    (h : t.oneColor side) (z : t.zeroLeafSums a) : a + t.weight = 0 := by
  induction t generalizing a with
  | leaf w => exact z
  | branch w l r il ir =>
    obtain ⟨off, hl, hr⟩ := h
    obtain ⟨zl, zr⟩ := z
    change a + w = 0
    cases side with
    | false => simpa only [show r.weight = 0 from off, add_zero] using ir (a+w) hr zr
    | true => simpa only [show l.weight = 0 from off, add_zero] using il (a+w) hl zl

/-- Each color of subtree indicators is linearly independent in leaf coordinates.
This includes the relation using all its internal nodes and leaves at once. -/
theorem independent_color (t : Relation) (side : Bool) (h : t.oneColor side)
    (z : t.zeroLeafSums 0) : t.allZero := by
  have hw : t.weight = 0 := by simpa using root_sum t side 0 h z
  induction t with
  | leaf w => exact hw
  | branch w l r il ir =>
    change w = 0 at hw
    obtain ⟨_, hl, hr⟩ := h
    obtain ⟨zl, zr⟩ := z
    rw [hw, add_zero] at zl zr
    exact ⟨hw, il hl zl (by simpa using root_sum l side 0 hl zl),
      ir hr zr (by simpa using root_sum r side 0 hr zr)⟩

end GapTree
end BoundedMBL
