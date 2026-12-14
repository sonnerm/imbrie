import imbrie.FiniteOrderBounds

/-! # Exact short and long parts of a finite-order Lie correction -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale NormedSpace Interaction
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder

variable {L : ℕ} {ι χ κ : Type} [Fintype ι] [Fintype χ] [Fintype κ]

def shortCorrection (w n : ℕ) (A : Interaction L ι) (R : Interaction L χ) (S : Interaction L κ) :=
  (SweptPulledLie.correction A R S).hermitianPart.short (cutoff w n)

def longCorrection (w n : ℕ) (A : Interaction L ι) (R : Interaction L χ) (S : Interaction L κ) :=
  (SweptPulledLie.correction A R S).hermitianPart.long (cutoff w n)

/-- Truncation at a prescribed support width retains the output spatial
weight on the short part and gains its full exponential price on the long part. -/
theorem rotate_bounded (W : ℕ) (hw : 0 < W)
    (A : Interaction L ι) (R : Interaction L χ) (S : Interaction L κ) (D : Op L)
    (sk : star A.total = -A.total) (cancel : A.total*D-D*A.total = -S.total)
    (dHerm : D.IsHermitian) (rHerm : R.total.IsHermitian) (sHerm : S.total.IsHermitian)
    (ai : A.Intervals) (ri : R.Intervals) (si : S.Intervals)
    {μ ν a b m : ℝ} (ν0 : 0 ≤ ν) (weights : ν < μ) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ha : A.Bounded μ a) (hr : R.Bounded μ b) (hs : S.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν) < 1)
    (price : (b+2*b)*(4*Real.exp 1*a/(μ-ν))/(1-4*Real.exp 1*a/(μ-ν)) ≤ m) :
    let T := (SweptPulledLie.correction A R S).hermitianPart
    let Q := T.short W
    let E := T.long W
    inEigenbasis (ClearSweep.frame A sk) (D+R.total) = D+(R.total-S.total)+Q.total+E.total ∧
      (∀ j, (Q.term j).IsHermitian) ∧ Q.Intervals ∧
      (∀ j, Q.term j ≠ 0 → (Q.region j).card ≤ W) ∧
      Q.Bounded ν m ∧ ‖E.total‖ ≤ (L:ℝ)*(Real.exp (-(ν*W))*m) := by
  intro _ Q E
  let T := SweptPulledLie.correction A R S
  obtain ⟨form,ints,bd⟩ :=
    SweptPulledLie.eliminate A R S D cancel ai ri si ν0 weights a0 b0 b0 ha hr hs small
  have exactForm : inEigenbasis (ClearSweep.frame A sk) (D+R.total) =
      D+(R.total-S.total)+T.total := by
    simpa only [ClearSweep.frame,inEigenbasis,star_exp,sk,T] using form
  have herm : T.total.IsHermitian := by
    have rotated := isHermitian_inEigenbasis (U := ClearSweep.frame A sk) (dHerm.add rHerm)
    have changeTerms : T.total =
        inEigenbasis (ClearSweep.frame A sk) (D+R.total)-(D+(R.total-S.total)) := by
      rw [exactForm]
      abel
    rw [changeTerms]
    exact rotated.sub (dHerm.add (rHerm.sub sHerm))
  have hermTotal : T.hermitianPart.total = T.total := by
    have adj : IsSelfAdjoint T.total := herm.star_eq
    rw [Interaction.hermitianPart_total,adj.coe_selfAdjointPart_apply ℝ]
  have massBound : T.hermitianPart.Bounded ν m := fun i => (bd.hermitianPart i).trans price
  have exactSplit : T.total = Q.total+E.total := by
    rw [← hermTotal]
    exact (T.hermitianPart.split_total W)
  have qHerm (j) : (Q.term j).IsHermitian := by
    change (if (T.region j).card < W then T.hermitianPart.term j else 0).IsHermitian
    split_ifs
    · exact T.hermitianPart_term j
    · exact Matrix.isHermitian_zero
  have qWidth (j) (nz : Q.term j ≠ 0) : (Q.region j).card ≤ W := by
    have h : (T.region j).card < W := by
      by_contra tooLong
      apply nz
      change (if (T.region j).card < W then T.hermitianPart.term j else 0) = 0
      exact ite_eq_right tooLong
    exact h.le
  have longSmall := Interaction.long_bounded ν0 massBound W
  simp only [sub_zero,neg_mul] at longSmall
  have empty (j) (region : E.region j = ∅) : E.term j = 0 := by
    have size : ¬W ≤ (T.region j).card := by
      have pos : 0 < W := hw
      change T.region j = ∅ at region
      simpa only [region,Finset.card_empty,not_le] using pos
    change (if W ≤ (T.region j).card then T.hermitianPart.term j else 0) = 0
    exact ite_eq_right size
  refine ⟨?_,qHerm,Interaction.intervals_select ints.hermitianPart _,qWidth,
    Interaction.bounded_select _ massBound,
    FirstField.total_norm_of_site_bound E le_rfl longSmall empty⟩
  rw [exactForm,exactSplit]
  abel

/-- An exact physical rotation, with termwise Hermitian short correction
and an extensive bound on the discarded long correction. -/
theorem rotate_cutoff (w k n : ℕ) (t C : ℝ) (budget : Budget w k t C)
    (A : Interaction L ι) (R : Interaction L χ) (S : Interaction L κ) (D : Op L)
    (sk : star A.total = -A.total) (cancel : A.total*D-D*A.total = -S.total)
    (dHerm : D.IsHermitian) (rHerm : R.total.IsHermitian) (sHerm : S.total.IsHermitian)
    (ai : A.Intervals) (ri : R.Intervals) (si : S.Intervals)
    (ha : A.Bounded (weight w t) (genMass k t))
    (hr : R.Bounded (weight w t) (bulkMass t)) (hs : S.Bounded (weight w t) (bulkMass t)) :
    let Q := shortCorrection w n A R S
    let E := longCorrection w n A R S
    inEigenbasis (ClearSweep.frame A sk) (D+R.total) = D+(R.total-S.total)+Q.total+E.total ∧
      (∀ j, (Q.term j).IsHermitian) ∧ Q.Intervals ∧
      (∀ j, Q.term j ≠ 0 → (Q.region j).card ≤ cutoff w n) ∧
      Q.Bounded 0 (mass (k+1) t) ∧ ‖E.total‖ ≤ (L:ℝ)*Real.exp (-(((n:ℝ)+2)*t)) := by
  intro Q E
  let μ := weight w t
  let ν := μ/2
  let a := genMass k t
  let b := bulkMass t
  let q := 4*Real.exp 1*a/(μ-ν)
  have μpos : 0 < μ := by dsimp only [μ,weight]; positivity [budget.positive]
  have νpos : 0 < ν := by dsimp only [ν]; positivity
  have weights : ν < μ := by dsimp only [ν]; linarith
  have a0 : 0 ≤ a := (Real.exp_pos _).le
  have b0 : 0 ≤ b := (Real.exp_pos _).le
  have qa : q ≤ a := by
    apply (div_le_iff₀ (sub_pos.mpr weights)).mpr
    have loss : 4*Real.exp 1 ≤ μ-ν := by
      change 4*Real.exp 1 ≤ μ-μ/2
      linarith only [budget.loss]
    exact (mul_le_mul_of_nonneg_right loss a0).trans_eq (mul_comm ..)
  have half : q ≤ 1/2 := qa.trans budget.small
  have small : q < 1 := half.trans_lt (by norm_num)
  have price : (b+2*b)*q/(1-q) ≤ mass (k+1) t := by
    apply le_trans _ budget.correction
    apply (div_le_iff₀ (by linarith only [half])).mpr
    have bill := mul_le_mul_of_nonneg_left qa (show 0 ≤ 3*b by positivity)
    have room := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-q by linarith only [half])
      (show 0 ≤ 6*(b*a) by positivity)
    nlinarith only [bill,room]
  have widthpos : 0 < cutoff w n := by unfold cutoff; positivity
  obtain ⟨form,herm,intervals,widthBound,shortBound,longBound⟩ :=
    rotate_bounded (cutoff w n) widthpos A R S D sk cancel dHerm rHerm sHerm ai ri si
      νpos.le weights a0 b0 ha hr hs small price
  have one : mass (k+1) t ≤ 1 := by
    exact (mass_le budget.positive.le (k+1)).trans (Real.exp_le_one_iff.mpr (by linarith [budget.positive]))
  refine ⟨form,herm,intervals,widthBound,shortBound.weaken νpos.le,longBound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show ν*(cutoff w n:ℝ) = ((n:ℝ)+2)*t from weight_cutoff w n t]
  exact mul_le_of_le_one_right (Real.exp_pos _).le one

end ImbrieModel.Multiscale.FiniteOrder
