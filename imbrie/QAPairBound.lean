import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Row bounds for two fixed samples
A factor of two in the amplitude pays for the two terms of the product difference. -/

set_option autoImplicit false
noncomputable section

namespace QAPair
structure Bound (v l r w a b : ℝ) : Prop where
  nonneg : 0 ≤ w
  left : |a| ≤ l * (w/2)
  right : |b| ≤ r * (w/2)
  delta : |b-a| ≤ w * v

namespace Bound
variable {v l r w u a b x y : ℝ}

theorem scalar (h : Bound v l r w a b) (q : ℝ) (hq : 0 ≤ q) :
    Bound v l r (q*w) (q*a) (q*b) := by
  refine ⟨mul_nonneg hq h.nonneg, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left h.left hq).trans_eq (by ring)
  · rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left h.right hq).trans_eq (by ring)
  · rw [← mul_sub, abs_mul, abs_of_nonneg hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.delta hq

theorem sub (h : Bound v l r w a b) (g : Bound v l r w x y) :
    Bound v l r (2*w) (a-x) (b-y) := by
  refine ⟨mul_nonneg (by norm_num) h.nonneg, ?_, ?_, ?_⟩
  · exact (abs_sub _ _).trans ((add_le_add h.left g.left).trans_eq (by ring))
  · exact (abs_sub _ _).trans ((add_le_add h.right g.right).trans_eq (by ring))
  · rw [show b-y-(a-x) = b-a-(y-x) by ring]
    exact (abs_sub _ _).trans ((add_le_add h.delta g.delta).trans_eq (by ring))

theorem grow {l' r' : ℝ} (h : Bound v l r w a b) (hl : l ≤ l') (hr : r ≤ r') :
    Bound v l' r' w a b :=
  ⟨h.nonneg, h.left.trans (mul_le_mul_of_nonneg_right hl (div_nonneg h.nonneg (by norm_num))),
    h.right.trans (mul_le_mul_of_nonneg_right hr (div_nonneg h.nonneg (by norm_num))), h.delta⟩

theorem prod (g : Bound v 1 1 u x y) (h : Bound v l r w a b) (hl : l ≤ 1) :
    Bound v l r (u*w) (x*a) (y*b) := by
  have hx := g.left.trans_eq (one_mul _)
  have hy := g.right.trans_eq (one_mul _)
  have hu := g.nonneg
  have hw := h.nonneg
  refine ⟨mul_nonneg hu hw, ?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul ((hx.trans (half_le_self hu))) h.left (abs_nonneg _) hu).trans_eq (by ring)
  · rw [abs_mul]
    exact (mul_le_mul ((hy.trans (half_le_self hu))) h.right (abs_nonneg _) hu).trans_eq (by ring)
  · have ha := (h.grow hl le_rfl).left.trans_eq (one_mul _)
    rw [show y*b-x*a = (y-x)*a + y*(b-a) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul g.delta ha (abs_nonneg _) ((abs_nonneg _).trans g.delta))
      (mul_le_mul hy h.delta (abs_nonneg _) (div_nonneg hu (by norm_num)))).trans_eq (by ring)

end Bound

end QAPair
