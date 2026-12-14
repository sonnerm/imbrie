import Mathlib
/-! Confluent scalar kernels for the ordinary-spin connector formulas.
The middle argument of second is the shared resolvent node. -/
noncomputable section
open scoped BigOperators Classical
namespace ImbrieModel.RecordStage

def first (f : ℝ → ℝ) (x y : ℝ) :=
  if x = y then deriv f x else (f x-f y)/(x-y)

theorem first_symm (f : ℝ → ℝ) (x y : ℝ) : first f x y = first f y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp [first,h,Ne.symm h]; rw [← neg_sub (f x) (f y),← neg_sub x y,neg_div_neg_eq]

theorem first_sub (f : ℝ → ℝ) (x y : ℝ) :
    (x-y)*first f x y = f x-f y := by
  by_cases h : x = y
  · simp [h]
  · simp [first,h]; field_simp [sub_ne_zero.mpr h]

def second (f : ℝ → ℝ) (x y z : ℝ) :=
  if x = z then
    if x = y then deriv (deriv f) x / 2 else (deriv f x-first f x y)/(x-y)
  else (first f x y-first f z y)/(x-z)

theorem second_sub (f : ℝ → ℝ) (x y z : ℝ) :
    (x-z)*second f x y z = first f x y-first f z y := by
  by_cases h : x = z
  · simp [h]
  · simp [second,h]; field_simp [sub_ne_zero.mpr h]

structure Four where
  inner : ℝ
  left : ℝ
  right : ℝ
  outer : ℝ
  deriving DecidableEq

def Four.mixed (v : Four) := v.outer-v.left-v.right+v.inner
def Four.b (v : Four) := v.right-v.inner
def Four.c (v : Four) := v.outer-v.right
def Four.e (v : Four) := v.left-v.inner

def oneEnd (f : ℝ → ℝ) (inner outer change : ℝ) := change*first f outer inner

def single (f : ℝ → ℝ) (x u : Four) := u.mixed * first f x.outer x.left

/-- Both three-resolvent branches belonging to this ordered connector pair. -/
def double (f : ℝ → ℝ) (x u v : Four) :=
  u.b*v.c*second f x.outer x.inner x.right +
  u.b*v.e*second f x.left x.outer x.inner

theorem four_contexts (f : ℝ → ℝ) (x : Four) :
    single f x x + double f x x x = f x.outer-f x.left-f x.right+f x.inner := by
  have hc := second_sub f x.outer x.inner x.right
  have he := second_sub f x.left x.outer x.inner
  rw [first_symm f x.left x.outer,first_symm f x.inner x.outer] at he
  have h₁ := first_sub f x.outer x.left
  have h₂ := first_sub f x.right x.inner
  unfold single double Four.mixed Four.b Four.c Four.e
  linear_combination (x.right-x.inner)*hc + (x.right-x.inner)*he + h₁ - h₂

/-- The constant is the bare gap in every endpoint context. -/
def contexts {ι} (base : ℝ) (js : Finset ι) (u : ι → Four) : Four :=
  ⟨base+∑ j ∈ js,(u j).inner,base+∑ j ∈ js,(u j).left,
    base+∑ j ∈ js,(u j).right,base+∑ j ∈ js,(u j).outer⟩

theorem indexed_mixed {ι} (f : ℝ → ℝ) (base : ℝ) (js : Finset ι) (u : ι → Four) :
    let x := contexts base js u
    (∑ j ∈ js, single f x (u j)) + (∑ j ∈ js, ∑ k ∈ js, double f x (u j) (u k)) =
      f x.outer-f x.left-f x.right+f x.inner := by
  intro x
  rw [← four_contexts f x]
  unfold single double
  have mixed : ∑ j ∈ js,(u j).mixed = x.mixed := by
    simp [x,contexts,Four.mixed,Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring
  have hb : ∑ j ∈ js,(u j).b = x.b := by simp [x,contexts,Four.b,Finset.sum_sub_distrib]
  have hc : ∑ j ∈ js,(u j).c = x.c := by simp [x,contexts,Four.c,Finset.sum_sub_distrib]
  have he : ∑ j ∈ js,(u j).e = x.e := by simp [x,contexts,Four.e,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,mixed,hb,hc,he]

theorem indexed_end {ι} (f : ℝ → ℝ) (base : ℝ) (js : Finset ι) (u : ι → Four) :
    let x := contexts base js u
    ∑ j ∈ js, oneEnd f x.inner x.left (u j).e = f x.left-f x.inner := by
  intro x
  unfold oneEnd
  rw [← Finset.sum_mul,show ∑ j ∈ js,(u j).e = x.left-x.inner by
    simp [x,contexts,Four.e,Finset.sum_sub_distrib],first_sub]

end ImbrieModel.RecordStage
