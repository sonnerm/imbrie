import imbrie.FrozenEpochTerminal

/-! # Exterior locality of the two perturbative epochs -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch
open LogSquaredSweep

/-- The older frame spends at most one unit of Pauli weight and the
second one spends at most one half. Their physical product therefore
has an exponential exterior estimate at rate one half. -/
theorem transport_product_tail {L n N j : ℕ} {U₀ V : Frame L}
    (first : Transport n n U₀) (second : Transport (2*N+1) j V) (level : j ≤ N)
    (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail (V*U₀) i a r ≤ (2*Real.exp 2)*Real.exp (-(1/2)*(r:ℝ)) := by
  let v := (j:ℝ)/(((2*N+1:ℕ):ℝ)+1)
  let u := (n:ℝ)/((n:ℝ)+1)
  have v₀ : 0 ≤ v := by unfold v; positivity
  have vmax : v ≤ 1/2 := by
    unfold v
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (j:ℝ) ≤ N := by exact_mod_cast level
    push_cast
    linarith only [h]
  have umax : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let X := siteOp i (pauli a)
  let c := Real.exp (2*(ball i 0).card)*‖X‖
  have base : Interaction.ObservableExpansion i 2 c X := Interaction.observableExpansion_ball i 0
    (by
      intro k hk P
      apply Anderson.siteOp_commute _ P (pauli a)
      rintro rfl
      simp [ball] at hk) 2
  have mid := second (by change v ≤ (2:ℝ); linarith only [vmax]) le_rfl base
  have finish := first (by change u ≤ 2-v; linarith only [umax, vmax])
    (by change 2-v ≤ (2:ℝ); linarith only [v₀]) mid
  have expan : Interaction.ObservableExpansion i (1/2) c (lbit (V*U₀) i a) := by
    have weakened := finish.weaken (by change (1/2:ℝ) ≤ 2-v-u; linarith only [umax, vmax])
    simpa only [lbit, Submonoid.coe_mul, star_mul, Matrix.mul_assoc] using weakened
  have tailBound := expan.lbit_tail (by norm_num) r
  have card : ((ball i 0).card:ℝ) ≤ 1 := by exact_mod_cast MFI.card_ball_le i 0
  have pref : c ≤ Real.exp 2 := by
    exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [card]))
      (Anderson.norm_siteOp_pauli_le i a) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  calc
    _ ≤ 2*Real.exp (-(1/2)*(r:ℝ))*c := tailBound
    _ ≤ 2*Real.exp (-(1/2)*(r:ℝ))*Real.exp 2 :=
      mul_le_mul_of_nonneg_left pref (by positivity)
    _ = _ := by ring

end ImbrieModel.Multiscale.FrozenEpoch
