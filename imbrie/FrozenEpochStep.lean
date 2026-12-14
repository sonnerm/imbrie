import imbrie.FrozenEpochTrial
import imbrie.LogSquaredErrorTransport

/-! # One fixed-reference epoch rotation, including the discarded interaction -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FrozenEpoch
variable {L : ℕ} {ι κ χ ξ : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype ξ]

omit [Fintype ι] in
theorem off_herm (X : Interaction L ι) (herm : ∀ j, (X.term j).IsHermitian) (j : ι) :
    (X.offPart.term j).IsHermitian :=
  (herm j).sub (isHermitian_diagonal_of_self_adjoint _ (by funext s; simp))

omit [Fintype ι] in
theorem off_zero (X : Interaction L ι) (herm : ∀ j, (X.term j).IsHermitian) (j : ι) (s : Config L) :
    X.offPart.term j s s = 0 := by
  change (X.term j-realDiag (X.term j)) s s = 0
  rw [Matrix.sub_apply,realDiag,diagonal_apply_eq,sub_eq_zero]
  exact ((herm j).coe_re_apply_self s).symm

/-- The reserve from earlier epochs is frozen exactly. The active Lie-series
budget includes only this epoch's drift and current source. The long
correction and the preceding discarded terms remain a local interaction,
so the estimate can be used again at the next step. -/
theorem rotation (e : Config L → ℝ) {g : ℝ} (hg : 0 < g) (d W : ℕ) (hw : 0 < W) (old : Region L)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (K : Interaction L χ) (X : Interaction L ι) (E : Interaction L ξ)
    (kh : K.total.IsHermitian) (xh : ∀ j, (X.term j).IsHermitian)
    (ki : K.Intervals) (xi : X.Intervals) (ei : E.Intervals)
    (U : Frame L) (H : Op L)
    (form : inEigenbasis U H = diagonal (fun s => (e s:ℂ)) + P.total + K.total + X.total + E.total)
    {μ ν η η' a b h m : ℝ} (η'0 : 0 ≤ η') (ηstep : η' < η) (retain : η' ≤ ν)
    (inputWeight : η ≤ μ) (weights : ν < μ)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h0 : 0 ≤ h)
    (ab : (generator e g d old X.offPart loc).Bounded μ a)
    (bb : (K.append X).Bounded μ b) (sb : (accepted e g d old X.offPart).Bounded μ b)
    (eb : E.Bounded η h) (half : 4*Real.exp 1*a/(η-η') ≤ 1/2)
    (small : 4*Real.exp 1*a/(μ-ν) < 1)
    (price : (b+2*b)*(4*Real.exp 1*a/(μ-ν))/(1-4*Real.exp 1*a/(μ-ν)) ≤ m) :
    let A := generator e g d old X.offPart loc
    let V := ClearSweep.frame A (skew e g d old X.offPart loc (off_herm X xh))
    let S := accepted e g d old X.offPart
    let B := deferred e g d old X.offPart
    let T := (SweptPulledLie.correction A (K.append X) S).hermitianPart
    let Q := T.short W
    let Z := (LogSquaredSweep.errorTransport A E).append (T.long W)
    inEigenbasis (V*U) H = diagonal (fun s => (e s:ℂ)) + P.total +
      (K.total + X.diagPart.total + B.total) + Q.total + Z.total ∧
    (∀ j, (Q.term j).IsHermitian) ∧ Q.Intervals ∧ (∀ j, Q.term j ≠ 0 → (Q.region j).card ≤ W) ∧
    Q.Bounded ν m ∧ Z.Intervals ∧ Z.Bounded η' (2*h + Real.exp (-(ν-η')*W)*m) ∧
    ‖Z.total‖ ≤ ‖E.total‖ + (L:ℝ)*(Real.exp (-(ν*W))*m) := by
  intro A V S B T Q Z
  let D := diagonal (fun s => (e s:ℂ))
  let R := K.append X
  have sk := skew e g d old X.offPart loc (off_herm X xh)
  have cx := cancel e hg d old X.offPart loc (off_zero X xh)
  have ai := generator_intervals e g d old X.offPart loc (X.part_intervals xi).2
  have ri := Interaction.intervals_append ki xi
  have si : S.Intervals := Interaction.intervals_select (X.part_intervals xi).2 _
  have rh : R.total.IsHermitian := by
    rw [Interaction.append_total]
    exact kh.add (FiniteOrder.total_hermitian X xh)
  have sh : S.total.IsHermitian := by
    apply FiniteOrder.total_hermitian
    intro j
    change (if _ then X.offPart.term j else 0).IsHermitian
    split_ifs <;> first | exact off_herm X xh j | exact isHermitian_zero
  have step := FiniteOrder.rotate_bounded W hw A R S D sk cx
    (isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)) rh sh ai ri si
    (η'0.trans retain) weights a0 b0 ab bb sb small price
  have long := LogSquaredSweep.long_error W A R S D cx ai ri si (η'0.trans retain)
    weights a0 b0 ab bb sb small price retain
  have tr := LogSquaredSweep.transport_error A E sk ai ei η'0 ηstep a0 h0 (ab.weaken inputWeight) eb half
  refine ⟨?_,step.2.1,step.2.2.1,step.2.2.2.1,step.2.2.2.2.1,
    Interaction.intervals_append tr.2.1 long.1,Interaction.bounded_append tr.2.2 long.2,?_⟩
  swap
  · rw [show Z.total = _ from Interaction.append_total _ _,tr.1]
    exact (norm_add_le ..).trans (add_le_add (norm_inEigenbasis ..).le step.2.2.2.2.2)
  have comp : inEigenbasis (V*U) H = inEigenbasis V (inEigenbasis U H) := by simp [inEigenbasis,Matrix.mul_assoc]
  have lin (Y Z' : Op L) : inEigenbasis V (Y+Z') = inEigenbasis V Y + inEigenbasis V Z' := by
    simp [inEigenbasis,Matrix.add_mul,Matrix.mul_add]
  have before : inEigenbasis U H = (D+R.total) + P.total + E.total := by
    rw [form,show R.total = _ from Interaction.append_total K X]
    dsimp only [D]
    abel
  have clearOld : inEigenbasis V P.total = P.total := fixes_reserve e g d old X.offPart loc (off_herm X xh) P inside
  have parts : X.total = X.diagPart.total + (S.total + B.total) := by
    rw [← show X.offPart.total = S.total+B.total from Interaction.select_complement X.offPart _,
      X.offPart_total, X.diagPart_total]
    abel
  rw [comp,before,lin,lin,clearOld,step.1,← tr.1,show Z.total = _ from Interaction.append_total _ _,
    show R.total = _ from Interaction.append_total K X,parts]
  change D + (K.total + (X.diagPart.total + (S.total+B.total)) - S.total) + Q.total +
    (T.long W).total + P.total + _ = D + P.total + _ + Q.total + _
  abel

end ImbrieModel.Multiscale.FrozenEpoch
