import imbrie.QALocalRun
import imbrie.QAExcessStart
import imbrie.QASourceAtoms

/-! # The moved field is a single protected shift in the initial state -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX

namespace QAProtected.Local
variable {L : ℕ}
variable {e : CD.Key}

theorem shift_field (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (x y : QPT1Price.coords e → ℝ) :
    Shift {d} ((↑(y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)) : ℂ) • QUP4Mat.Zop d) := by
  rw [Complex.ofReal_sub, sub_smul, ← QAExcess.field d hd, ← QAExcess.field d hd]
  refine ⟨?_,?_,(bareTerm_isHermitian _ _ _).sub (bareTerm_isHermitian _ _ _)⟩
  · intro z hz P
    exact (bareTerm_supported _ _ (.inl d) z hz P).sub_right
      (bareTerm_supported _ _ (.inl d) z hz P)
  · intro i j hij
    rw [Matrix.sub_apply, bareTerm_isDiag _ _ _ hij, bareTerm_isDiag _ _ _ hij, sub_zero]

theorem dd_field (d : Fin L) (t : ℝ) (u v : Config L) :
    QUCore.dd ((t : ℂ) • QUP4Mat.Zop d) u v = (spinSign (u d) - spinSign (v d)) * t := by
  simp only [QUCore.dd, Matrix.smul_apply, smul_eq_mul, QUP4Mat.zop_diag, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem initial (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r : QPT1Price.RowKey)
    (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (x y : QPT1Price.coords e → ℝ)
    (ho : ∀ c, c ∉ ({QUT1Zero.kOf e d hd} : Finset (QPT1Price.coords e)) → x c = y c) (A : ℝ)
    (ha : QASourceAtoms.bill (F.P γ) (F.n γ) (QPRLT1.maskL e r) 0 L (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) ≤ A)
    (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L)) :
    At (QARoster.pair F par' γ L e r x y) H N V 0 {d}
      ((↑(y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)) : ℂ) • QUP4Mat.Zop d) A := by
  let c := QUT1Zero.kOf e d hd
  let cost := fun i : I1YDefs.PosIdxY (FC.sOutYm (F.P γ) (QPRLT1.maskL e r) 0 L) =>
    ‖(FC.posTermYm (F.P γ) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e y) 0 L i.1).value -
      (FC.posTermYm (F.P γ) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) 0 L i.1).value‖
  let E := QFEtStart.startIso F.bp (F.P γ) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)
    (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) 0 L (F.plus L)
  let f := fun b : Fin L ⊕ Fin (L+1) =>
    ((↑(if b = .inl d then y c - x c else 0 : ℝ) : ℂ) • QUP4Mat.Zop d)
  refine ⟨E, fun j => Sum.elim f (fun _ => 0) j, fun j => Sum.elim (fun _ => 0) cost j,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (b|i)
    · change Shift _ (f b)
      unfold f
      split
      · exact shift_field d hd x y
      · rw [Complex.ofReal_zero, zero_smul]; exact Shift.zero
    · exact Shift.zero
  · refine (Fintype.sum_sum_type _).trans ?_
    simp only [apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
      Sum.elim_inl, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.elim_inr,
      Finset.sum_const_zero, add_zero, f, c]
  · rintro (b|i)
    · change MFI.SupportedOn _ (f b)
      unfold f
      split
      · rename_i he
        subst b
        refine QLPass.supp_mono (shift_field d hd x y).supp ?_
        exact Finset.Subset.trans (show ({d} : Finset (Fin L)) ⊆ _ from
          Finset.subset_union_right) Finset.subset_union_left
      · rw [Complex.ofReal_zero, zero_smul]; exact IntervalAverage.supportedOn_zero _
    · exact IntervalAverage.supportedOn_zero _
  · rintro (b|i)
    · exact le_rfl
    · exact norm_nonneg _
  · rintro (b|i) _ Ψ
    · exact QAExcess.bare_shift d hd x y ho b Ψ
    · change I1YDefs.PosIdxY (FC.sOutYm (F.P γ) (QPRLT1.maskL e r) 0 L) at i
      change ‖QPGauge.cj Ψ.U (FC.posTermYm (F.P γ) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e y) 0 L i.1).value -
        (FC.posTermYm (F.P γ) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) 0 L i.1).value - 0‖ ≤ cost i
      rw [QPGauge.cj_of_isDiag Ψ (QASourceAtoms.diag (F.P γ) (F.n γ) (QPRLT1.maskL e r) 0 L (QPRLT1.ofBox e y) i.1), sub_zero]
  · refine (Fintype.sum_sum_type _).trans_le ?_
    change (∑ _ : Fin L ⊕ Fin (L+1), (0 : ℝ)) + (∑ i, cost i) ≤ A
    rw [Finset.sum_const_zero, zero_add]
    exact ha

end QAProtected.Local
