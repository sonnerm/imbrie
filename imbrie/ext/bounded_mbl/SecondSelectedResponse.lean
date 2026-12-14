import imbrie.ext.bounded_mbl.SecondSourceResponse

/-! # Passing and rejected source responses on the paid history -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

private theorem off_change (X Y : Op L) :
    ‖(X-realDiag X)-(Y-realDiag Y)‖≤2*‖X-Y‖ := by
  have diag : realDiag (X-Y)=realDiag X-realDiag Y := by
    simp only [realDiag,Matrix.sub_apply,Complex.sub_re,Complex.ofReal_sub,← diagonal_sub]
  rw [show X-realDiag X-(Y-realDiag Y)=X-Y-realDiag (X-Y) by rw [diag]; abel]
  calc
    _ ≤ ‖X-Y‖+‖realDiag (X-Y)‖ := norm_sub_le _ _
    _ ≤ 2*‖X-Y‖ := by linarith only [norm_realDiag (X-Y)]

/-- Both selections are contractions of each off-diagonal row difference.
In boxes too short for a paid core, all rows at a failed endpoint vanish. -/
theorem second_selected_change {J Δ g d : ℝ} (hd : d≤g) (H : Disorder → Hulls L)
    (paid : ∀ ω, secondBoxCores (failedMask J Δ g L ω) (secondBoxMask J Δ d L 27 ω) 28⊆H ω)
    (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I∈H (Function.update ω i.val x), ¬NearHull i I)
    (hy : ∀ I∈H (Function.update ω i.val y), ¬NearHull i I) (j : Fin L) :
    let u := fun z => Function.update ω i.val z
    let F := fun z => failedMask J Δ g L (u z)
    let Q := fun z => secondSource (F z) J Δ g (u z)
    let V := fun z => secondPassingSource (F z) J Δ g d (u z)
    let B := fun z => secondRejected (Q z) J Δ d (u z) 11
    ‖(V x).term j-(V y).term j‖≤2*‖(Q x).term j-(Q y).term j‖ ∧
      ‖(B x).term j-(B y).term j‖≤2*‖(Q x).term j-(Q y).term j‖ := by
  classical
  intro u F Q V B
  have h := off_change ((Q x).term j) ((Q y).term j)
  let P := fun z => secondPass J Δ d (u z) 11 j
  have v (z) : (V z).term j = if P z then ((Q z).term j-realDiag ((Q z).term j)) else 0 := rfl
  have b (z) : (B z).term j = if ¬P z then ((Q z).term j-realDiag ((Q z).term j)) else 0 := rfl
  by_cases big : 3≤L
  · have eq := secondBoxMask_eq_on_clear J Δ d 27 28 big (by decide) (by decide) (failedMask J Δ g L) i ω x y
      (fun I h => hx I (paid _ h)) (fun I h => hy I (paid _ h))
    have pred : P x ↔ P y := by
      have mem := congrArg (fun m : Region L => j∈m) eq
      simpa [secondBoxMask,P,secondPass,u] using (not_congr (Iff.of_eq mem))
    rw [v,v,b,b]
    by_cases hh : P x
    · simp [hh,pred.mp hh,h]
    · have no := mt pred.mpr hh; simp [hh,no,h]
  · have zero (z) (bad : ¬P z) : (Q z).term j=0 := by
      change inEigenbasis _ ((sweepQuadratic J Δ g (u z)).term j)=0
      rw [small_second_failure_zero hd (by omega) (u z) bad j]; simp [inEigenbasis]
    have same (z) : (V z).term j=(Q z).term j-realDiag ((Q z).term j) := by
      rw [v]; by_cases yes : P z <;> simp [yes,zero,realDiag]
    rw [same,same,secondRejected_small_zero hd (by omega) (F x) (u x) j,secondRejected_small_zero hd (by omega) (F y) (u y) j]
    simp [h]

theorem selected_second_response {J Δ g d μ : ℝ} (hg : 0<g) (cut : 1056*|J|≤g) (hd : d≤g) (hμ : 0≤μ)
    (H : Disorder → Hulls L) (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω)
    (paid : ∀ ω, secondBoxCores (failedMask J Δ g L ω) (secondBoxMask J Δ d L 27 ω) 28⊆H ω) :
    let F := failedMask J Δ g L
    let Q := fun ω => secondSource (F ω) J Δ g ω
    let V := fun ω => secondPassingSource (F ω) J Δ g d ω
    let B := fun ω => secondRejected (Q ω) J Δ d ω 11
    let k := 4*Real.exp (μ*23)*quadraticRowSlope g*|J|^2
    RemainderResponse H V μ k ∧ RemainderResponse H B μ k := by
  classical
  intro F Q V B k
  have bm (j : Fin L) (s t : Config L) : Measurable fun ω => (B ω).term j s t := by
    have me := (RemainderResponse.offPart (secondSource_response hg cut hμ H old)).term_measurable j s t
    have bad : MeasurableSet {ω | ¬secondPass J Δ d ω 11 j} :=
      measurable_not_boxSep J Δ d (residualStart j 27) (residualLength j 27)
    have m : Measurable fun ω => if ¬secondPass J Δ d ω 11 j then (Q ω).offPart.term j s t else 0 :=
      Measurable.ite bad me (measurable_const (a := (0:ℂ)))
    convert m using 1; funext ω
    by_cases h : secondPass J Δ d ω 11 j <;> simp [B,secondRejected,select,h]
  have both (i : Fin L) (ω : Disorder) (x y : ℝ)
      (hx : ∀ I∈H (Function.update ω i.val x), ¬NearHull i I)
      (hy : ∀ I∈H (Function.update ω i.val y), ¬NearHull i I) :
      let u := fun z => Function.update ω i.val z
      responseMass μ (V (u x)) (V (u y))≤k*(|x-y|/2) ∧ responseMass μ (B (u x)) (B (u y))≤k*(|x-y|/2) := by
    intro u
    have sum := (secondSource_rows_secant hg cut i ω x y (fun I h => hx I (old _ h)) (fun I h => hy I (old _ h))).1
    have chg := second_selected_change hd H paid i ω x y hx hy
    have bound (W : Disorder → Interaction L (Fin L)) (reg : ∀ ω j, (W ω).region j=ball j 11)
        (le : ∀ j, ‖(W (u x)).term j-(W (u y)).term j‖≤2*‖(Q (u x)).term j-(Q (u y)).term j‖) :
        responseMass μ (W (u x)) (W (u y))≤k*(|x-y|/2) := by
      apply (ball_response_le 11 (reg _) (reg _) hμ).trans
      have sm := Finset.sum_le_sum fun j (_ : j∈Finset.univ) => le j
      rw [← Finset.mul_sum] at sm
      apply (mul_le_mul_of_nonneg_left (sm.trans (mul_le_mul_of_nonneg_left sum (by norm_num))) (Real.exp_pos _).le).trans_eq
      dsimp [k]; norm_num; ring
    exact ⟨bound V (fun _ _ => rfl) (fun j => (chg j).1),bound B (fun _ _ => rfl) (fun j => (chg j).2)⟩
  exact ⟨⟨fun j S => MeasurableSet.const (ball j 11=S),secondPassingSource_measurable J Δ g d,fun i ω x y hx hy => (both i ω x y hx hy).1⟩,
    ⟨fun j S => MeasurableSet.const (ball j 11=S),bm,fun i ω x y hx hy => (both i ω x y hx hy).2⟩⟩

end BoundedMBL
