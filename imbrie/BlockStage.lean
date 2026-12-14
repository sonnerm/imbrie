import imbrie.BlockStageWords

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open Prefix (conjugate)
open Birth.Stage (Cutoff)
open BoundedMBL.Interaction (ad ad_apply)
open GraphRotation.ConnectorGraded.Exact (defectSum)
variable {L : ℕ}

structure Stage (L : ℕ) where
  frame : Frame L
  χ : Cutoff
  cutoff : Word L → ℝ
  paid : ℕ
  a : ℕ
  b : ℕ
  listed : List (Word L)
  /-- The untruncated remainder above the exposed window. -/
  high : Op L

namespace Stage
def selected (s : Stage L) (x : Word L) := decide (s.a ≤ x.degree ∧ x.degree < s.b)
def active (s : Stage L) := s.listed.filter s.selected
def carry (s : Stage L) := s.listed.filter fun x => !s.selected x
def diagWord (s : Stage L) (x : Word L) := {x with value := s.frame.D x.value}
def offWord (s : Stage L) (x : Word L) := {x with value := s.frame.O x.value}
def gen (s : Stage L) (x : Word L) := {x with degree := s.paid, value := s.frame.generator s.χ (s.cutoff x) x.value}
def raw (s : Stage L) (x : Word L) := {x with value := s.frame.residual s.χ (s.cutoff x) x.value}
def gs (s : Stage L) := s.active.map s.gen
def A (s : Stage L) := sumWords s.gs
def ds (s : Stage L) := s.active.map s.diagWord
def os (s : Stage L) := s.active.map s.offWord
def reference (s : Stage L) := s.frame.E + sumWords s.ds
def nonlinear (s : Stage L) := correction s.gs s.os (s.ds ++ s.carry)
def regular (s : Stage L) :=
  sumWords s.carry + (∑' k, sumWords (s.nonlinear k)) + conjugate s.A s.high
def origin (s : Stage L) (x : Word L) := defectSum s.A (s.raw x).value
def pending (s : Stage L) := (s.active.map s.origin).sum

private theorem partition (pred : Word L → Bool) (xs : List (Word L)) :
    sumWords (xs.filter pred) + sumWords (xs.filter fun x => !pred x) = sumWords xs := by
  induction xs with
  | nil => simp [sumWords]
  | cons x xs ih =>
    cases h : pred x <;> simp [h,sumWords] at ih ⊢ <;> abel_nf <;> grind

theorem split_list (s : Stage L) (xs : List (Word L)) :
    sumWords (xs.map s.diagWord) + sumWords (xs.map s.offWord) = sumWords xs := by
  induction xs with
  | nil => simp [sumWords]
  | cons x xs ih =>
    change (s.frame.D x.value + sumWords (xs.map s.diagWord)) + (s.frame.O x.value + sumWords (xs.map s.offWord)) = x.value+sumWords xs
    calc _ = (s.frame.D x.value+s.frame.O x.value) + (sumWords (xs.map s.diagWord)+sumWords (xs.map s.offWord)) := by abel
         _ = _ := by rw [s.frame.split,ih]

theorem origin_sum (s : Stage L) (xs : List (Word L)) :
    (xs.map s.origin).sum = defectSum s.A (ad (sumWords (xs.map s.gen)) s.frame.E + sumWords (xs.map s.offWord)) := by
  induction xs with
  | nil => simp [sumWords,ad_apply,defectSum]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,origin,← Prefix.integral_add]
    congr 1
    change (ad (s.gen x).value s.frame.E + (s.offWord x).value) + _ =
      ad ((s.gen x).value + _) s.frame.E + ((s.offWord x).value + _)
    simp only [ad_apply,add_mul,mul_add]; abel

theorem exact (s : Stage L) :
    conjugate s.A (s.frame.E + (sumWords s.listed+s.high)) =
      s.reference + s.regular + s.pending := by
  have corr := (correction_sum s.gs s.os (s.ds++s.carry) s.frame.E).tsum_eq
  rw [sum_append] at corr
  have eq := grouped_step s.A s.frame.E (sumWords s.os) (sumWords s.ds) (sumWords s.carry) s.high 0
    (∑' k, sumWords (s.nonlinear k)) s.pending corr (s.origin_sum s.active)
  have part := partition s.selected s.listed
  change sumWords s.active + sumWords s.carry = _ at part
  have de := s.split_list s.active
  change sumWords s.ds + sumWords s.os = _ at de
  rw [de,show s.frame.E + sumWords s.active + (sumWords s.carry + s.high) = s.frame.E + ((sumWords s.active + sumWords s.carry) + s.high) by abel,part] at eq
  simpa only [conjugate,add_zero,mul_zero,zero_mul,reference,regular,add_assoc] using eq

theorem skew (s : Stage L) (h : ∀ x ∈ s.listed, x.value.IsHermitian) : star s.A = -s.A := by
  have go (xs : List (Word L)) (hx : ∀ x ∈ xs, x.value.IsHermitian) :
      star (sumWords (xs.map s.gen)) = -sumWords (xs.map s.gen) := by
    induction xs with
    | nil => simp [sumWords]
    | cons x xs ih =>
      change star (s.frame.generator s.χ (s.cutoff x) x.value + sumWords (xs.map s.gen)) = -(_ + sumWords (xs.map s.gen))
      rw [star_add,s.frame.skew _ _ _ (hx x (by simp)),ih (fun y hy => hx y (by simp [hy]))]
      simp only [gen,neg_add_rev]; abel
  exact go s.active fun x hx => h x (List.mem_filter.mp hx).1

def rotation (s : Stage L) (h : ∀ x ∈ s.listed, x.value.IsHermitian) : unitaryGroup (Config L) ℂ :=
  ⟨exp s.A,GraphRotation.ConnectorGraded.Exact.exp_unitary (s.skew h)⟩

theorem promoted_table (s : Stage L) (xs : List (Word L)) :
    ∃ t : Config L → ℂ, sumWords (xs.map s.diagWord) = s.frame.physical (diagonal t) := by
  induction xs with
  | nil => exact ⟨0,by simp [sumWords]⟩
  | cons x xs ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨s.frame.table x.value + t,?_⟩
    change s.frame.physical (diagonal _) + sumWords (xs.map s.diagWord) = _
    rw [ht,← map_add,diagonal_add]
    rfl

theorem reference_commutes (s : Stage L) (u : Config L → ℂ) :
    Commute s.reference (s.frame.physical (diagonal u)) := by
  obtain ⟨t,h⟩ := s.promoted_table s.active
  exact (s.frame.tables_commute _ u).add_left (h ▸ s.frame.tables_commute t u)

end Stage
end ImbrieModel.BlockStage
