import imbrie.QUPreLine

/-! # Changing one coordinate of the physical sample -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAPair
variable {e : CD.Key} {x y : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}

def Only (x y : QPT1Price.coords e → ℝ) (k : QPT1Price.coords e) := ∀ j, j ≠ k → x j = y j
def pay (x y : QPT1Price.coords e → ℝ) (k : QPT1Price.coords e) (b : Fin 3) :=
  if k.1.2 = b then |x k - y k| else 0

theorem pay_nonneg (x y : QPT1Price.coords e → ℝ) (k : QPT1Price.coords e) (b : Fin 3) :
    0 ≤ pay x y k b :=
  ite_nonneg (abs_nonneg _) le_rfl

theorem total (x y : QPT1Price.coords e → ℝ) (k : QPT1Price.coords e) :
    pay x y k 0 + pay x y k 1 + pay x y k 2 = |x k - y k| := by
  unfold pay
  generalize k.1.2 = b
  fin_cases b <;> norm_num

theorem Only.value (h : Only x y k) (b : Fin 3) (u : ℤ) :
    let f := fun w => if h : u ∈ CD.box e then w (⟨(u,b), Finset.mem_product.2
      ⟨h, Finset.mem_univ _⟩⟩ : QPT1Price.coords e) else (0 : ℝ)
    |f y - f x| = if k.1.1 = u then pay x y k b else 0 := by
  dsimp only
  by_cases he : k.1.1 = u
  · subst u
    have hk := (Finset.mem_product.mp k.2).1
    rw [dite_eq_left hk, dite_eq_left hk, ite_eq_left rfl]
    let j : QPT1Price.coords e := ⟨(k.1.1, b), Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩⟩
    change |y j - x j| = _
    unfold pay
    split
    next hb =>
      rw [show j = k from Subtype.ext (Prod.ext rfl hb.symm), abs_sub_comm]
    next hb =>
      rw [h j (fun h' => hb (congrArg (fun q : QPT1Price.coords e => q.1.2) h'.symm)),
        sub_self, abs_zero]
  · rw [ite_eq_right he]
    split
    next hu =>
      let j : QPT1Price.coords e := ⟨(u, b), Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩⟩
      change |y j - x j| = _
      rw [h j (fun h' => he (congrArg (fun q : QPT1Price.coords e => q.1.1) h'.symm)),
        sub_self, abs_zero]
    next => simp

theorem Only.field (h : Only x y k) (u : ℤ) :
    |ImbrieModel.field (QPRLT1.ofBox e y) u - ImbrieModel.field (QPRLT1.ofBox e x) u| =
      if k.1.1 = u then pay x y k 0 else 0 := h.value 0 u

theorem Only.bond (h : Only x y k) (u : ℤ) :
    |ImbrieModel.bond (QPRLT1.ofBox e y) u - ImbrieModel.bond (QPRLT1.ofBox e x) u| =
      if k.1.1 = u then pay x y k 2 else 0 := h.value 2 u

theorem Only.tr (h : Only x y k) (u : ℤ) :
    |transverse (QPRLT1.ofBox e y) u - transverse (QPRLT1.ofBox e x) u| =
      if k.1.1 = u then pay x y k 1 else 0 := by
  have hh := h.value 1 u
  by_cases hu : u ∈ CD.box e
  · simpa [QUPreLine.transverse_ofBox_mem, hu] using hh
  · simpa [QUPreLine.transverse_ofBox_not_mem, hu] using hh

end QAPair
