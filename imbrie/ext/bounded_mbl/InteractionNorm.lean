import imbrie.ext.bounded_mbl.SweepObservables

/-! # Exponentially weighted local interactions and their commutators -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- A finite interaction can contain several terms on the same set of sites. -/
structure Interaction (L : ℕ) (ι : Type*) where
  region : ι → Finset (Fin L)
  term : ι → Op L
  supported : ∀ x, MFI.SupportedOn (region x) (term x)

namespace Interaction

variable {L : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def total (A : Interaction L ι) : Op L := ∑ x, A.term x

def weight (A : Interaction L ι) (μ : ℝ) (x : ι) : ℝ :=
  Real.exp (μ*(A.region x).card)*‖A.term x‖

/-- A uniform bound on the exponentially weighted sum of terms at a site. -/
def Bounded (A : Interaction L ι) (μ a : ℝ) : Prop :=
  ∀ i, (∑ x, if i ∈ A.region x then A.weight μ x else 0) ≤ a

omit [Fintype ι] in
theorem weight_nonneg (A : Interaction L ι) (μ : ℝ) (x : ι) : 0 ≤ A.weight μ x := by
  unfold weight; positivity

omit [Fintype ι] in
theorem weight_mono (A : Interaction L ι) {μ ν : ℝ} (h : μ ≤ ν) (x : ι) :
    A.weight μ x ≤ A.weight ν x := by unfold weight; gcongr

theorem Bounded.weaken {A : Interaction L ι} {μ ν a : ℝ} (hb : A.Bounded ν a) (h : μ ≤ ν) :
    A.Bounded μ a := by
  intro i
  refine (Finset.sum_le_sum fun x _ => ?_).trans (hb i)
  split_ifs <;> first | exact A.weight_mono h x | rfl

omit [Fintype ι] in
/-- Suppressing long terms costs the difference between the two weights.
At equal weights this estimate has factor one, even for a single term. -/
theorem long_weight_le (A : Interaction L ι) {μ ν : ℝ} (h : ν ≤ μ) {r : ℕ} (x : ι)
    (long : r ≤ (A.region x).card) :
    A.weight ν x ≤ Real.exp (-(μ-ν)*r)*A.weight μ x := by
  unfold weight
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long : (r:ℝ) ≤ _) (sub_nonneg.mpr h)
  linarith

/-- The sitewise mass of discarded terms inherits precisely the loss of
weight available between the input and output estimates. -/
theorem long_mass_le {A : Interaction L ι} {μ ν a : ℝ} (h : ν ≤ μ) (hb : A.Bounded μ a)
    (i : Fin L) (r : ℕ) :
    (∑ x, if i ∈ A.region x ∧ r ≤ (A.region x).card then A.weight ν x else 0)
      ≤ Real.exp (-(μ-ν)*r)*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb i) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hi : i ∈ A.region x
  · simp only [hi,true_and,ite_true]
    split_ifs with long
    · exact A.long_weight_le h x long
    · exact mul_nonneg (Real.exp_pos _).le (weight_nonneg ..)
  · simp [hi]

/-- Expand the matrix commutator into pairs of local terms. A pair with
disjoint supports has identically zero coefficient. -/
def bracket (A : Interaction L ι) (B : Interaction L κ) : Interaction L (ι × κ) where
  region p := A.region p.1 ∪ B.region p.2
  term p := A.term p.1*B.term p.2-B.term p.2*A.term p.1
  supported p j hj P := by
    have ha := A.supported p.1 j (fun h => hj (Finset.mem_union_left _ h)) P
    have hb := B.supported p.2 j (fun h => hj (Finset.mem_union_right _ h)) P
    exact (ha.mul_right hb).sub_right (hb.mul_right ha)

theorem total_bracket (A : Interaction L ι) (B : Interaction L κ) :
    (A.bracket B).total = A.total*B.total-B.total*A.total := by
  simp only [total,bracket,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x y => B.term y*A.term x), Finset.sum_comm (f := fun x y => A.term x*B.term y)]

theorem touch_sum {A : Interaction L ι} {μ a : ℝ} (hb : A.Bounded μ a) (S : Finset (Fin L)) :
    (∑ x, if Disjoint S (A.region x) then 0 else A.weight μ x) ≤ S.card*a := by
  calc
    _ ≤ ∑ x, ∑ j ∈ S, if j ∈ A.region x then A.weight μ x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hd
      · exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact A.weight_nonneg μ x | rfl
      obtain ⟨j,hj,hx⟩ := Finset.not_disjoint_iff.mp hd
      have single := Finset.single_le_sum (f := fun j => if j ∈ A.region x then A.weight μ x else 0)
        (fun j _ => by split_ifs <;> first | exact A.weight_nonneg μ x | rfl) hj
      simpa only [hx,ite_true] using single
    _ = ∑ j ∈ S, ∑ x, if j ∈ A.region x then A.weight μ x else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ S, a := Finset.sum_le_sum fun j _ => hb j
    _ = _ := by simp [nsmul_eq_mul]

omit [Fintype ι] in
theorem card_weight {μ ν : ℝ} (h : ν < μ) (A : Interaction L ι) (x : ι) :
    (A.region x).card*A.weight ν x ≤ A.weight μ x/(μ-ν) := by
  let n : ℝ := (A.region x).card
  have expbound : (μ-ν)*n ≤ Real.exp ((μ-ν)*n) :=
    (by linarith only [Real.add_one_le_exp ((μ-ν)*n)])
  have factor := mul_le_mul_of_nonneg_right expbound (mul_nonneg (Real.exp_pos (ν*n)).le (norm_nonneg (A.term x)))
  rw [← mul_assoc (Real.exp _) (Real.exp _) _,← Real.exp_add,show (μ-ν)*n+ν*n=μ*n by ring] at factor
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  change n*(Real.exp (ν*n)*‖A.term x‖)*(μ-ν) ≤ Real.exp (μ*n)*‖A.term x‖
  linarith only [factor]

private def hitting (A : Interaction L ι) (B : Interaction L κ) (ν : ℝ) (i : Fin L) (x : ι) (y : κ) :=
  if i ∈ A.region x then A.weight ν x*(if Disjoint (A.region x) (B.region y) then 0 else B.weight ν y) else 0

private theorem sum_hitting {A : Interaction L ι} {B : Interaction L κ} {μ ν a b : ℝ}
    (h : ν < μ) (ha : A.Bounded μ a) (hb : B.Bounded μ b) (hb₀ : 0 ≤ b) (i : Fin L) :
    (∑ x, ∑ y, hitting A B ν i x y) ≤ a*(b/(μ-ν)) := by
  calc
    _ ≤ ∑ x, if i ∈ A.region x then A.weight μ x*(b/(μ-ν)) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hi : i ∈ A.region x
      · simp only [hitting,hi,ite_true,← Finset.mul_sum]
        calc
          _ ≤ A.weight ν x*((A.region x).card*b) :=
            mul_le_mul_of_nonneg_left (touch_sum (hb.weaken h.le) _) (A.weight_nonneg _ _)
          _ = ((A.region x).card*A.weight ν x)*b := by ring
          _ ≤ (A.weight μ x/(μ-ν))*b := mul_le_mul_of_nonneg_right (card_weight h A x) hb₀
          _ = _ := by ring
      · simp [hitting,hi]
    _ = (∑ x, if i ∈ A.region x then A.weight μ x else 0)*(b/(μ-ν)) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha i) (div_nonneg hb₀ (sub_nonneg.mpr h.le))

omit [Fintype ι] [Fintype κ] in
theorem bracket_weight_le (A : Interaction L ι) (B : Interaction L κ) {ν : ℝ}
    (hν : 0 ≤ ν) (x : ι) (y : κ) :
    (A.bracket B).weight ν (x,y) ≤ 2*(A.weight ν x*B.weight ν y) := by
  have size : (((A.region x ∪ B.region y).card : ℕ) : ℝ) ≤ (A.region x).card+(B.region y).card := by
    exact_mod_cast Finset.card_union_le (A.region x) (B.region y)
  have ew := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left size hν)
  rw [mul_add,Real.exp_add] at ew
  have nw := (norm_sub_le (A.term x*B.term y) (B.term y*A.term x)).trans
    (add_le_add (norm_mul_le ..) (norm_mul_le ..))
  exact (mul_le_mul ew nw (norm_nonneg _) (by positivity)).trans_eq (by unfold weight; ring)

/-- One commutator costs one inverse loss of exponential weight, uniformly
in the number of sites, terms and overlaps. -/
theorem bounded_bracket {A : Interaction L ι} {B : Interaction L κ} {μ ν a b : ℝ}
    (hν : 0 ≤ ν) (h : ν < μ) (ha : A.Bounded μ a) (hb : B.Bounded μ b)
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) : (A.bracket B).Bounded ν (4*a*b/(μ-ν)) := by
  intro i
  have pair (x : ι) (y : κ) :
      (if i ∈ (A.bracket B).region (x,y) then (A.bracket B).weight ν (x,y) else 0) ≤
        2*(hitting A B ν i x y + hitting B A ν i y x) := by
    have hn : 0 ≤ A.weight ν x*B.weight ν y := mul_nonneg (A.weight_nonneg ..) (B.weight_nonneg ..)
    by_cases hd : Disjoint (A.region x) (B.region y)
    · have eq := (commute_supported_disjoint (A.supported x) (B.supported y) hd).eq
      simp [bracket,weight,hitting,hd,hd.symm,eq]
    have bound := bracket_weight_le A B hν x y
    have hd' : ¬ Disjoint (B.region y) (A.region x) := fun e => hd e.symm
    by_cases hi : i ∈ A.region x <;> by_cases hj : i ∈ B.region y
    all_goals simp only [bracket,Finset.mem_union,hi,hj,hitting,hd,hd',ite_false,ite_true,
      or_true,or_false,zero_add,add_zero] at bound ⊢
    all_goals first | exact bound | linarith [mul_comm (B.weight ν y) (A.weight ν x)]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ x, ∑ y, 2*(hitting A B ν i x y+hitting B A ν i y x) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pair x y
    _ = 2*((∑ x, ∑ y, hitting A B ν i x y)+(∑ y, ∑ x, hitting B A ν i y x)) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      rw [Finset.sum_comm (f := fun x y => 2*hitting B A ν i y x)]
    _ ≤ 2*(a*(b/(μ-ν))+b*(a/(μ-ν))) := mul_le_mul_of_nonneg_left
      (add_le_add (sum_hitting h ha hb hb₀ i) (sum_hitting h hb ha ha₀ i)) (by norm_num)
    _ = _ := by ring

end Interaction
end BoundedMBL
