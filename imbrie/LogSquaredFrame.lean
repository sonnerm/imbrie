import imbrie.ext.bounded_mbl.FrameProduct
import imbrie.FiniteOrderState

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogSquaredSweep

/-- A product of the first `k` rotations transports any anchored expansion,
spending at most one unit of spatial weight over the entire run. -/
def Transport {L : ℕ} (n k : ℕ) (U : Frame L) : Prop :=
  ∀ {i : Fin L} {v b : ℝ} {X : Op L}, (k:ℝ)/((n:ℝ)+1) ≤ v → v ≤ 2 →
    Interaction.ObservableExpansion i v b X →
    Interaction.ObservableExpansion i (v-(k:ℝ)/((n:ℝ)+1)) b (star (U:Op L)*X*(U:Op L))

theorem transport_one {L : ℕ} (n : ℕ) : Transport n 0 (1 : Frame L) := by
  intro i v b X _ _ hx
  simpa using hx

theorem transport_step {L : ℕ} {ι : Type} [Fintype ι] {U V : Frame L} {n k : ℕ}
    (old : Transport n k U) (A : Interaction L ι) (ints : A.Intervals)
    (frame : (V:Op L) = exp A.total) (skew : star A.total = -A.total)
    {a : ℝ} (ha : 0 ≤ a) (bank : A.Bounded 2 a) (small : 2*a ≤ 1/((n:ℝ)+1)) :
    Transport n (k+1) (V*U) := by
  intro i v b X lo hi hx
  let G := Interaction.scaled (-1) A
  have gn : G.total = -A.total := by simp [G,Interaction.scaled_total]
  have hG : G.Bounded v a := by
    intro j
    calc
      _ = Interaction.siteMass A v j := by simp [G,Interaction.siteMass,Interaction.weight,Interaction.scaled]
      _ ≤ _ := (bank.weaken hi) j
  have hk : 0 ≤ (k:ℝ)/((n:ℝ)+1) := by positivity
  have split : ((k+1:ℕ):ℝ)/((n:ℝ)+1) = (k:ℝ)/((n:ℝ)+1)+1/((n:ℝ)+1) := by push_cast; ring
  rw [split] at lo ⊢
  have step := hx.rotate G (Interaction.intervals_scaled ints _) ha (by linarith) hG
  rw [gn,neg_neg,← frame,← skew,← star_exp,← frame] at step
  have spend := old (v := v-1/((n:ℝ)+1)) (by linarith)
    (by have h : 0 ≤ 1/((n:ℝ)+1) := by positivity
        linarith) (step.weaken (by linarith))
  convert spend using 1
  · ring
  · simp [Matrix.mul_assoc]

theorem transport_tail {L : ℕ} {n : ℕ} {U : Frame L} (trans : Transport n n U)
    (i : Fin L) (s : Fin 3) (r : ℕ) : tail U i s r ≤ (2*Real.exp 2)*Real.exp (-(r:ℝ)) := by
  have h : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx := Interaction.observableExpansion_ball i 0 (X:=siteOp i (pauli s))
    (by intro j hj P; apply Anderson.siteOp_commute _ P (pauli s); rintro rfl; simp [ball] at hj) 2
  have lift := trans (by linarith : (n:ℝ)/((n:ℝ)+1) ≤ 2) le_rfl hx
  have a := (lift.weaken (by linarith : (1:ℝ) ≤ 2-(n:ℝ)/((n:ℝ)+1)))
  have z : Interaction.ObservableExpansion i 1 (Real.exp (2*(ball i 0).card)*‖siteOp i (pauli s)‖) (lbit U i s) := a
  have q := z.lbit_tail zero_lt_one r
  have card : ((ball i 0).card:ℝ) ≤ 1 := by exact_mod_cast MFI.card_ball_le i 0
  have pref := mul_le_mul (Real.exp_le_exp.mpr (show 2*((ball i 0).card:ℝ) ≤ 2 by linarith))
    (Anderson.norm_siteOp_pauli_le i s) (norm_nonneg _) (Real.exp_pos _).le
  simp only [neg_mul,one_mul,mul_one] at q pref
  exact q.trans ((mul_le_mul_of_nonneg_left pref (by positivity)).trans_eq (by ring))

end ImbrieModel.Multiscale.LogSquaredSweep
