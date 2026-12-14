import imbrie.QFEtStart

/-! # Initializing the field coefficient and bare-term shift -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX

namespace QAExcess
variable {L : ℕ} {e : CD.Key}

theorem field (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (z : QPT1Price.coords e → ℝ) :
    bareTerm (QPRLT1.ofBox e z) 0 (.inl d) = (z (QUT1Zero.kOf e d hd) : ℂ) • QUP4Mat.Zop d := by
  ext a b : 1
  rw [Matrix.smul_apply, QUP4Mat.zop_apply]
  simp only [bareTerm, diagonal_apply, zero_add, QUT1Zero.field_ofBox_mem e z hd, QUT1Zero.kOf, smul_eq_mul]
  split_ifs <;> simp

theorem bare_shift (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (x y : QPT1Price.coords e → ℝ)
    (ho : ∀ c, c ∉ ({QUT1Zero.kOf e d hd} : Finset (QPT1Price.coords e)) → x c = y c)
    (b : Fin L ⊕ Fin (L+1)) (Ψ : QPGauge.Phase (Config L)) :
    ‖QPGauge.cj Ψ.U (bareTerm (QPRLT1.ofBox e y) 0 b) - bareTerm (QPRLT1.ofBox e x) 0 b -
      (((if b = .inl d then y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd) else 0 : ℝ)) : ℂ) • QUP4Mat.Zop d‖ ≤ 0 := by
  rw [QPGauge.cj_of_isDiag Ψ (bareTerm_isDiag _ _ b)]
  by_cases hb : b = .inl d
  · subst b
    rw [ite_eq_left rfl, field d hd, field d hd, Complex.ofReal_sub, sub_smul, sub_self, norm_zero]
  · have he : (QUT1Zero.kOf e d hd).1 ≠ QFEtStart.bareC b :=
      fun h => hb (QFEtStart.bareC_injective (show QFEtStart.bareC b = QFEtStart.bareC (.inl d) from h.symm))
    rw [ite_eq_right hb, Complex.ofReal_zero, zero_smul, sub_zero]
    have h := QFEtStart.bare_move_cols e {QUT1Zero.kOf e d hd} x y ho b
    simpa only [Finset.sum_singleton, ite_eq_right he, zero_mul] using h

end QAExcess
