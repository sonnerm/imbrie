import imbrie.ext.bounded_mbl.EndpointResampling
import imbrie.ext.bounded_mbl.PhysicalElimination

/-! # Field sensitivity of common frames built from local rotations -/

open MBL Matrix NormedSpace MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

theorem matrix_exp_smul_unit {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (skew : star A= -A) (r : ℝ) :
    exp (r • A) ∈ unitary (Matrix n n ℂ) := by
  rw [Unitary.mem_iff,star_exp,star_smul,star_trivial,skew,smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (r • A)).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (r • A)).neg_right,neg_add_cancel,add_neg_cancel,exp_zero]
  exact ⟨rfl,rfl⟩

/-- Comparing two anti-Hermitian rotations costs only their intertwining
defect. Both sides of the interpolating operator evolve unitarily. -/
theorem matrix_exp_intertwining_le {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n ℂ) (sa : star A= -A) (sb : star B= -B) :
    ‖exp A*X-X*exp B‖ ≤ ‖A*X-X*B‖ := by
  let f (r : ℝ) := exp (r • A)*X*exp (r • (-B))
  let v (r : ℝ) := exp (r • A)*(A*X-X*B)*exp (r • (-B))
  have deriv (r : ℝ) : HasDerivAt f (v r) r := by
    have h := ((hasDerivAt_exp_smul_const A r).mul_const X).mul (hasDerivAt_exp_smul_const' (-B) r)
    convert h using 1
    dsimp only [v]
    noncomm_ring
  have sn : star (-B)= -(-B) := by rw [star_neg,sb]
  have bound (r : ℝ) : ‖v r‖ ≤ ‖A*X-X*B‖ := by
    let U : unitaryGroup n ℂ := ⟨_,matrix_exp_smul_unit A sa r⟩
    let V : unitaryGroup n ℂ := ⟨_,matrix_exp_smul_unit (-B) sn r⟩
    change ‖(U : Matrix n n ℂ)*(A*X-X*B)*(V : Matrix n n ℂ)‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.univ) (x := (0:ℝ)) (y := 1)
    (fun r _ => (deriv r).hasDerivWithinAt) (fun r _ => bound r) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simp only [f,one_smul,zero_smul,exp_zero,mul_one,one_mul,sub_zero,norm_one] at h
  let V : unitaryGroup n ℂ := ⟨_,by simpa using matrix_exp_smul_unit B sb 1⟩
  have eq : (exp A*X*exp (-B)-X)*(V : Matrix n n ℂ) = exp A*X-X*exp B := by
    change (exp A*X*exp (-B)-X)*exp B=_
    rw [sub_mul,mul_assoc (exp A*X),← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,neg_add_cancel,exp_zero,mul_one]
  rwa [← eq,CStarRing.norm_mul_coe_unitary]

theorem exp_intertwining_le (A B X : Op L) (sa : star A= -A) (sb : star B= -B) :
    ‖exp A*X-X*exp B‖ ≤ ‖A*X-X*B‖ := matrix_exp_intertwining_le A B X sa sb

/-- The product comparison sums the stagewise defects without a growth
factor in the number of rotations. -/
theorem frameProduct_intertwining_le (A B : ℕ → Op L)
    (U V : ℕ → unitaryGroup (Config L) ℂ) (n : ℕ) (X : Op L)
    (sa : ∀ j < n,star (A j)= -(A j)) (sb : ∀ j < n,star (B j)= -(B j))
    (ua : ∀ j < n,(U j : Op L)=exp (A j)) (vb : ∀ j < n,(V j : Op L)=exp (B j)) :
    ‖(frameProduct U n : Op L)*X-X*(frameProduct V n : Op L)‖ ≤
      ∑ j ∈ Finset.range n,‖A j*X-X*B j‖ := by
  induction n with
  | zero => simp [frameProduct]
  | succ n ih =>
    have prev := ih (fun j hj => sa j (Nat.lt_succ_of_lt hj)) (fun j hj => sb j (Nat.lt_succ_of_lt hj))
      (fun j hj => ua j (Nat.lt_succ_of_lt hj)) (fun j hj => vb j (Nat.lt_succ_of_lt hj))
    have step : ‖(U n : Op L)*X-X*(V n : Op L)‖ ≤ ‖A n*X-X*B n‖ := by
      rw [ua n (Nat.lt_succ_self _),vb n (Nat.lt_succ_self _)]
      exact exp_intertwining_le _ _ _ (sa n (Nat.lt_succ_self _)) (sb n (Nat.lt_succ_self _))
    let P := (frameProduct U n : Op L)
    let Q := frameProduct V n
    have eq : ((U n : Op L)*P)*X-X*((V n : Op L)*(Q : Op L)) =
        (U n : Op L)*(P*X-X*(Q : Op L))+((U n : Op L)*X-X*(V n : Op L))*(Q : Op L) := by
      noncomm_ring
    rw [frameProduct,frameProduct,Submonoid.coe_mul,Submonoid.coe_mul,eq,Finset.sum_range_succ]
    refine (norm_add_le ..).trans ?_
    rw [CStarRing.norm_coe_unitary_mul,CStarRing.norm_mul_coe_unitary]
    exact add_le_add prev step

/-- Spatially small rotations almost preserve the spin at a given site
even in volumes where their common frame is far from the identity. -/
theorem frameProduct_spin_change {κ : ℕ → Type} [∀ j,Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (n : ℕ) (i : Fin L) (a : ℕ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hA : ∀ j < n,(A j).Bounded μ (a j)) (sk : ∀ j < n,star (A j).total= -(A j).total)
    (unit : ∀ j < n,(U j : Op L)=exp (A j).total) :
    let Z := siteOp i (pauli 2)
    ‖(frameProduct U n : Op L)*Z-Z*(frameProduct U n : Op L)‖ ≤ 2*∑ j ∈ Finset.range n,a j := by
  let Z := siteOp i (pauli 2)
  have supp : MFI.SupportedOn {i} Z := by
    intro k hk P
    apply Anderson.siteOp_commute _ P (pauli 2)
    simpa using hk
  refine (frameProduct_intertwining_le (fun j => (A j).total) (fun j => (A j).total) U U n Z sk sk unit unit).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have touch := Interaction.touching_norm hμ (hA j (Finset.mem_range.mp hj)) {i}
  simp only [Finset.card_singleton,Nat.cast_one,one_mul] at touch
  have bound := norm_commutator_sum_touching (A j).term (A j).region (A j).supported supp
  refine bound.trans ?_
  calc
    _ ≤ (2*∑ x ∈ Finset.univ.filter (fun x => ¬ Disjoint ((A j).region x) {i}),‖(A j).term x‖)*1 := by
      gcongr
      exact Anderson.norm_siteOp_pauli_le i 2
    _ ≤ _ := by rw [mul_one]; gcongr

end BoundedMBL
