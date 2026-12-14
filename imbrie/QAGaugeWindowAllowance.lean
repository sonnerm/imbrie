import imbrie.QAGaugeWindowSlack
import imbrie.QAGaugeWindowMotion

/-! # Computing the norm allowance for the partner from scalar data -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y Y' : GState L} {P P' : Params}
  (C : QUNv.PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {κ : Type} {V : Finset (Fin L)} {S : Finset κ} {dv : κ → ℝ} {φ : κ → Fin L → ℝ}
  {W W' r θ : ℝ}

/-- In a crowded shell, cap the absolute motion just once, independently
of its grade. The second estimate controls all coordinate differences. -/
structure AbsMotion (V : Finset (Fin L)) (W r θ : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  crowded : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    Weak.Crowded P Y.st a.1.1 →
    ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖ ≤
      |QULocNF.twN P Y.st (QUNv.lF P Y) a| * (1/1024 * (P.ε ^ r)^QULocNF.tgN P Y.st (QUNv.lF P Y) a)
  priced : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    testDiff P Y a ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖ ≤
      ∑ c ∈ S, QPS2.env (θ * W) P.ε r (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) 0
        (leastProfile P Y (φ c) a) * dv c

theorem AbsMotion.test (hP : P.Valid) (h4 : J4 P Y.st)
    (hB : P.B = 162) (hβ : P.β = 39 / 40) (hu : P.ε ≤ 1/32) (hr : r ≤ 159)
    (h : AbsMotion C π π' V W r θ S φ dv) :
    MotionTest C π π' V W P.ε r θ (halfFloor (P.ashell Y.st.k) * P.ε ^ r) S φ dv := by
  have hm := hP.one_le_ashell Y.st.k
  obtain ⟨h0,h1,_,_⟩ := halfFloor_bounds hm
  refine ⟨shell_reserve hP hB hu hr hm,⟨_,h0,h1,le_rfl,?_⟩,?_,h.priced⟩
  · intro a
    obtain ⟨hp,hp'⟩ := shell_grade_bounds (Y := Y) hP h4 hβ a
    exact (halfFloor_band hm hp hp').2
  · intro a ha hc
    obtain ⟨hp,hp'⟩ := shell_grade_bounds (Y := Y) hP h4 hβ a
    have hs := movement_reserve hP hB hu hr hm hp hp'
    have hg : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _
    refine (add_le_add (h.crowded a ha hc)
      (mul_le_mul_of_nonneg_right (le_abs_self (QULocNF.twN P Y.st (QUNv.lF P Y) a))
        (pow_nonneg hg (QULocNF.tgN P Y.st (QUNv.lF P Y) a)))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

theorem WordRates.of_allowance (P : Params) (hP : P.Valid)
    (hW : 0 ≤ W) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθ' : (1+θ)*W ≤ W') (k : ℕ) :
    WordRates W W' P.ε r (halfFloor (P.ashell k) * P.ε ^ r) θ := by
  have ht := halfFloor_bounds (hP.one_le_ashell k)
  have he := Real.rpow_nonneg hP.ε_pos.le r
  exact ⟨hP.ε_pos,hP.ε_lt_one.le,hr,mul_nonneg ht.1 he,
    mul_le_of_le_one_left he ht.2.1,hW,hθ,hθ'⟩

end QAGauge
