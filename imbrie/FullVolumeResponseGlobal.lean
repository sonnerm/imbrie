import imbrie.InstalledResponse
import imbrie.FrozenEpochMaskResponse

/-! # Summing clear-field costs over all flip cores -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeResponse

open FiniteOrder

variable {L : ℕ}

private theorem piece_of_indexed (X : Interaction L (Region L)) (idx : X.region = id) (F : Region L) :
    X.piece F = X.term F := by
  simp [Interaction.piece,idx]

/-- The second label of a joined inverse bank is the output support.
Summation over its first label is free for numerator changes and costs
only the pivot neighborhood for changes of the reference. -/
theorem joined_secant (A B : Interaction L (Region L × Region L))
    (idxA : A.region = Prod.snd) (idxB : B.region = Prod.snd)
    (X Y : Interaction L (Region L)) (idxX : X.region = id) (idxY : Y.region = id)
    (i : Fin L) (R : ℕ) {μ C d m : ℝ} (C0 : 0 ≤ C) (d0 : 0 ≤ d) (m0 : 0 ≤ m)
    (Ymass : Y.Bounded μ m)
    (piece : ∀ F : Region L, (∑ S : Region L, Real.exp (μ*S.card)*‖A.term (F,S)-B.term (F,S)‖) ≤
      C*(Real.exp (μ*F.card)*‖X.term F-Y.term F‖+
        d*(if Disjoint (ball i R) F then 0 else Y.weight μ F))) :
    responseMass μ A B ≤ C*(responseMass μ X Y+d*((2*(R:ℝ)+1)*m)) := by
  have far : (∑ F : Region L, if Disjoint (ball i R) F then 0 else Y.weight μ F) ≤
      (2*(R:ℝ)+1)*m := by
    have b := Interaction.touch_sum Ymass (ball i R)
    simp only [idxY,id_eq] at b
    have card : ((ball i R).card:ℝ) ≤ 2*(R:ℝ)+1 := by
      exact_mod_cast MFI.card_ball_le i R
    exact b.trans (mul_le_mul_of_nonneg_right card m0)
  calc
    _ ≤ ∑ p : Region L × Region L, Real.exp (μ*(A.region p).card)*‖A.term p-B.term p‖ :=
      responseMass_le_sum_terms _ _ (idxA.trans idxB.symm)
    _ = ∑ F : Region L, ∑ S : Region L, Real.exp (μ*S.card)*‖A.term (F,S)-B.term (F,S)‖ := by
      simp only [idxA,Fintype.sum_prod_type]
    _ ≤ ∑ F : Region L, C*(Real.exp (μ*F.card)*‖X.term F-Y.term F‖+
          d*(if Disjoint (ball i R) F then 0 else Y.weight μ F)) :=
      Finset.sum_le_sum fun F _ => piece F
    _ = C*(responseMass μ X Y+d*(∑ F : Region L,
          if Disjoint (ball i R) F then 0 else Y.weight μ F)) := by
      simp only [responseMass,piece_of_indexed X idxX,piece_of_indexed Y idxY]
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left far d0)) C0

open ClearDiagonalField in
/-- The joined physical bank inherits a single clear-field response.
Only the near and far diagonal changes are charged a pivot footprint. -/
theorem joined_bankResponse {o : ℤ} {paid : Disorder → Hulls L}
    (G : Disorder → Interaction L (Region L × Region L)) (X : Disorder → Interaction L (Region L))
    (idxG : ∀ ω, (G ω).region = Prod.snd) (idxX : ∀ ω, (X ω).region = id)
    (meas : MeasurableBank G) (R : ℕ) {μ C d m s : ℝ} (C0 : 0 ≤ C) (d0 : 0 ≤ d) (m0 : 0 ≤ m)
    (input : BankResponse o paid X μ s) (Ymass : ∀ ω i, Clear (paid ω) i → (X ω).Bounded μ m)
    (piece : ∀ (ω : Disorder) (i : Fin L) (x y : ℝ),
      let f := vary ω (o+(i.val:ℤ))
      Clear (paid (f x)) i → Clear (paid (f y)) i → ∀ F : Region L,
      (∑ S : Region L, Real.exp (μ*S.card)*‖(G (f x)).term (F,S)-(G (f y)).term (F,S)‖) ≤
        C*(Real.exp (μ*F.card)*‖(X (f x)).term F-(X (f y)).term F‖+
          (d*|x-y|)*(if Disjoint (ball i R) F then 0 else (X (f y)).weight μ F))) :
    BankResponse o paid G μ (C*(s+d*((2*(R:ℝ)+1)*m))) := by
  refine ⟨meas,?_⟩
  intro ω i x y f hx hy
  have first := joined_secant (G (f x)) (G (f y)) (idxG _) (idxG _) (X (f x)) (X (f y))
    (idxX _) (idxX _) i R C0 (mul_nonneg d0 (abs_nonneg _)) m0 (Ymass _ i hy) (piece ω i x y hx hy)
  refine first.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (input.secant ω i x y hx hy) le_rfl) C0).trans_eq ?_)
  ring

end ImbrieModel.Multiscale.FullVolumeResponse
