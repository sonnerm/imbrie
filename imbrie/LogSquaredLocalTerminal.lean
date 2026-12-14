import imbrie.FiniteOrderEndgame
import imbrie.ext.bounded_mbl.DressedTransition

/-! # Local conservation after terminal settlement -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder

variable {L : ℕ}

/-- Only terms meeting the observable's support enter the commutator.
Summing the site mass over that support bounds their contribution. -/
theorem interaction_commutator_bound {ι : Type*} [Fintype ι] {A : Interaction L ι}
    {b : ℝ} (bound : A.Bounded 0 b) {S : Region L} {X : Op L}
    (supp : MFI.SupportedOn S X) :
    ‖A.total*X-X*A.total‖ ≤ 2*(S.card:ℝ)*b*‖X‖ := by
  refine (norm_commutator_sum_touching A.term A.region A.supported supp).trans ?_
  rw [mul_assoc 2 (S.card:ℝ) b]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Interaction.touching_norm le_rfl bound S) (by norm_num))
    (norm_nonneg X)

/-- The exact diagonal cancels the Pauli-z commutator. Pull the spin through
the terminal rotation alone to compute the remaining commutator. -/
theorem norm_commutator_lbit_of_repair {U V : Frame L} {H D R : Op L}
    (diag : D.IsDiag) (form : inEigenbasis (V*U) H = D + inEigenbasis V R)
    (i : Fin L) :
    ‖H*lbit (V*U) i 2-lbit (V*U) i 2*H‖ = ‖R*lbit V i 2-lbit V i 2*R‖ := by
  let Z := siteOp i (pauli 2)
  have bare (W : Frame L) : inEigenbasis W (lbit W i 2) = Z :=
    (Unitary.conjStarAlgAut ℂ (Op L) W).apply_symm_apply _
  have commute : D*Z = Z*D := by
    rw [← diag.diagonal_diag, show Z = _ from Anderson.siteOp_pauli_two i]
    exact (Matrix.commute_diagonal ..).eq
  rw [← norm_inEigenbasis (V*U) (_-_), ← norm_inEigenbasis V (_-_)]
  simp only [inEigenbasis_sub, inEigenbasis_mul, bare, form, add_mul, mul_add]
  rw [commute, add_sub_add_left_eq_sub]

/-- The same terminal frame gives the extensive approximation and
a volume-independent commutator bound controlled by the local error and
the size of the terminal support. -/
theorem settle_state_local {γ t : ℝ} {o : ℤ} {ω : Disorder} {n w : ℕ}
    (x : State γ t o ω L n n w) {e : ℝ} (he : 0 ≤ e)
    (localError : ∀ (S : Region L) (X : Op L), MFI.SupportedOn S X →
      ‖x.E*X-X*x.E‖ ≤ 2*(S.card:ℝ)*e*‖X‖) :
    ∃ V : Frame L, RepairLocal (FiniteOrderHull.paid w (w+max w 2) t o L ω) V ∧
      (∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*x.U) (boxHam γ ω o L)-D‖ ≤
        (L:ℝ)*(mass n t+(n:ℝ)*Real.exp (-((n:ℝ)+2)*t))) ∧
      (∀ (i : Fin L) (m : ℕ),
        (∀ I ∈ FiniteOrderHull.paid w (w+max w 2) t o L ω, i ∈ I → I.card ≤ m) →
        ‖boxHam γ ω o L*lbit (V*x.U) i 2-lbit (V*x.U) i 2*boxHam γ ω o L‖ ≤
          2*(2*(m:ℝ)+1)*(mass n t+e)) ∧
      (∀ i : Fin L, (∀ I ∈ FiniteOrderHull.paid w (w+max w 2) t o L ω, i ∉ I) →
        lbit V i 2 = siteOp i (pauli 2)) := by
  obtain ⟨V,loc,fixed,D,diag,form,err⟩ := settle_state_with_remainder x
  refine ⟨V,loc,err,?_,fixed⟩
  intro i m size
  let S := ball i m
  let X := lbit V i 2
  have supp : MFI.SupportedOn S X := loc i 2 m size
  have card : (S.card:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i m
  have rate : 0 ≤ mass n t+e := add_nonneg (Real.exp_pos _).le he
  rw [norm_commutator_lbit_of_repair diag form i]
  change ‖(x.R.total+x.E)*X-X*(x.R.total+x.E)‖ ≤ _
  rw [add_mul,mul_add,show x.R.total*X+x.E*X-(X*x.R.total+X*x.E) =
    (x.R.total*X-X*x.R.total)+(x.E*X-X*x.E) by abel]
  calc
    _ ≤ 2*(S.card:ℝ)*mass n t*‖X‖+2*(S.card:ℝ)*e*‖X‖ :=
      (norm_add_le ..).trans (add_le_add (interaction_commutator_bound x.rb supp)
        (localError S X supp))
    _ = 2*(S.card:ℝ)*(mass n t+e)*‖X‖ := by ring
    _ ≤ 2*(S.card:ℝ)*(mass n t+e)*1 :=
      mul_le_mul_of_nonneg_left (WeakLink.norm_lbit_le_one V i 2) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card (by norm_num)) rate

end ImbrieModel.Multiscale.FiniteOrder
