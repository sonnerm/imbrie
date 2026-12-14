import imbrie.PXNormR

/-! # PX · (J6) after the weak pass

`weak_j6'`: the work order's `weak_j6` with `Hist P ω o X` and `0 ≤ C_invt` added (they are the
hypotheses of `norm_R_le'`). Words: `‖ad_{Â_{t_m}} ⋯ ad_{Â_{t_1}} F_0‖ ≤ 2^m ∏ M_{t_i} ‖F_0‖`
(`norm_nest_le`), the seed bound `‖F_0‖ ≤ M(α_0, p_0)` (`norm_sOp_le`: (J6), pinching,
`‖g^off‖ ≤ 2‖g‖`, `norm_R_le'`), the coefficient `≤ 1/m!`; then `M(α_w, p_w)` factorizes.
Residuals: `norm_R_le'`. Promotions: `‖g^d‖ ≤ ‖g‖`. Old pending records: none (`NoPending`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

namespace NormJ6

theorem norm_nest_le {X : State L} :
    ∀ (m : ℕ) (w : Fin m → Weak.AccIx P X) (F : Op L),
      ‖Weak.nest P X F w‖ ≤ 2 ^ m * (∏ i, ‖Weak.Ahat P X (w i).1.1 (w i).1.2‖) * ‖F‖ := by
  intro m
  induction m with
  | zero => intro w F; simp [Weak.nest]
  | succ m ih =>
    intro w F
    rw [WeakB.nest_cons, Fin.prod_univ_succ]
    refine (ih _ _).trans ?_
    have h := NormR.norm_comm_le' (Weak.Ahat P X (w 0).1.1 (w 0).1.2) F
    have hp : 0 ≤ ∏ i : Fin m, ‖Weak.Ahat P X (w i.succ).1.1 (w i.succ).1.2‖ :=
      prod_nonneg fun _ _ => norm_nonneg _
    calc 2 ^ m * (∏ i : Fin m, ‖Weak.Ahat P X (w i.succ).1.1 (w i.succ).1.2‖) *
          ‖comm (Weak.Ahat P X (w 0).1.1 (w 0).1.2) F‖
        ≤ 2 ^ m * (∏ i : Fin m, ‖Weak.Ahat P X (w i.succ).1.1 (w i.succ).1.2‖) *
          (2 * ‖Weak.Ahat P X (w 0).1.1 (w 0).1.2‖ * ‖F‖) := by gcongr
      _ = _ := by ring

theorem coef_le {X : State L} (s : Weak.Seed P X) (m : ℕ) :
    0 ≤ Weak.coef P X s m ∧ Weak.coef P X s m ≤ 1 / m.factorial := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hf1 : (m.factorial : ℝ) ≤ (m + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have hf2 : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [Weak.coef]
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨by positivity, le_rfl⟩
  · refine ⟨by positivity, ?_⟩
    rw [hf2, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  · refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le hf hf1
  · exact ⟨by positivity, le_rfl⟩

end NormJ6

open NormJ6

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite) (hQ : X.NoPending)
include hP hω hX hG hQ

set_option linter.unusedVariables false in
theorem norm_sOp_le (θ0 : ℝ) (hS : P.Small θ0) (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt)
    (s : Weak.Seed P X) :
    ‖Weak.sOp P X s‖ ≤ P.M (Weak.sWeight P X s) (X.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hJ := hX.j6.ord i
  cases κ <;> simp only [Weak.sOp, Weak.sWeight]
  · exact hJ
  · exact (NormR.norm_pinch_le _).trans hJ
  · refine (NormR.norm_goff_le i).trans ?_
    unfold Params.M at hJ ⊢; linarith
  · have hsel : i ∈ Weak.sel P X := (mem_filter.1 hv.2).1
    exact norm_R_le' P ω o θ0 hP hS hω hX hH hC hsel
  · exact hJ

set_option linter.unusedVariables false in
theorem norm_wOp_le (θ0 : ℝ) (hS : P.Small θ0) (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt)
    (w : Weak.Word P X) :
    ‖Weak.wOp P X w‖ ≤ P.M (Weak.wWeight P X w) (Weak.wGrade P X w) := by
  obtain ⟨m, ⟨⟨s, ws⟩, hw⟩⟩ := w
  unfold Weak.wOp Weak.wWeight Weak.wGrade
  simp only
  obtain ⟨hc0, hc1⟩ := coef_le P s m
  have hs := norm_sOp_le P ω o hP hω hX hG hQ θ0 hS hH hC s
  have hn := norm_nest_le P m ws (Weak.sOp P X s)
  have hA : ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ ≤
      ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => Weak.norm_Ahat_le P X hP (WeakB.acc_facts P (ws i)).1
        (WeakB.acc_facts P (ws i)).2 (NormR.tM_nonneg P ω o hP hX.j0 _ _))
  have hΓ := Γ_nonneg P hP
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  set p0 := (X.ord.entry s.1.1).grade
  have hfac : P.M ((2 ^ m / m.factorial : ℝ) * Weak.sWeight P X s *
        ∏ i, Weak.tWeight P X (ws i).1.1 (ws i).1.2)
        (p0 + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2) =
      (1 / m.factorial) * 2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
        P.M (Weak.sWeight P X s) p0 := by
    unfold Weak.tM Params.M
    rw [pow_add, ← prod_pow_eq_pow_sum, prod_mul_distrib]
    field_simp
  rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hp : 0 ≤ ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ := prod_nonneg fun _ _ => norm_nonneg _
  calc Weak.coef P X s m * ‖Weak.nest P X (Weak.sOp P X s) ws‖
      ≤ (1 / m.factorial) * (2 ^ m * (∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖) *
          ‖Weak.sOp P X s‖) := mul_le_mul hc1 hn (norm_nonneg _) (by positivity)
    _ ≤ (1 / m.factorial) * (2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
          P.M (Weak.sWeight P X s) p0) := by
        have : 0 ≤ ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
          prod_nonneg fun _ _ => NormR.tM_nonneg P ω o hP hX.j0 _ _
        gcongr
    _ = _ := by ring

/-- **(J6) after the weak pass.** The work order's `weak_j6` with `Hist` and `0 ≤ C_invt`. -/
theorem weak_j6' (θ0 : ℝ) (hS : P.Small θ0) (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt) :
    J6 P (Weak.out P X).st := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | w)
    · exact hX.j6.ord i.1
    · exact norm_wOp_le P ω o hP hω hX hG hQ θ0 hS hH hC w
  · rintro (q | i)
    · exact (hQ.false q).elim
    · exact norm_R_le' P ω o θ0 hP hS hω hX hH hC (mem_filter.1 i.2).1
  · rintro (j | i) p x α I0 h
    · exact hX.j6.pos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      injection h with h1 h2 h3 h4
      subst h1 h3
      exact (NormR.norm_pinch_le _).trans (hX.j6.ord i.1)
  · rintro (j | i) K ρ h
    · exact hX.j6.table j K ρ h
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
      cases h

end T1W

end PX
