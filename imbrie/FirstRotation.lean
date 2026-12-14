import imbrie.ext.bounded_mbl.RatioOperator
import imbrie.FlipGap
import imbrie.ext.bounded_mbl.SweptPulledLie
import imbrie.ext.bounded_mbl.Stage
import imbrie.ext.bounded_mbl.CutRotation

/-! # The first ratio-tested spin rotation

A transverse Pauli term has one destination per row. The bound for its
homological generator therefore costs exactly one ratio threshold. Summing
these generators cancels all accepted sites against the same bare diagonal.
-/

open MBL Matrix BoundedMBL NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel.FirstRotation

variable {L : ℕ}

/-- There is exactly one possible final configuration for this matrix entry.
The formula also fixes the normalization of the transverse Pauli matrix. -/
theorem transverse_entry (a : ℝ) (i : Fin L) (s t : Config L) :
    ((a : ℂ) • siteOp i (pauli 0)) s t =
      if t = Function.update s i (1 - s i) then (a : ℂ) else 0 := by
  classical
  have entry (b c : Fin 2) :
      pauli 0 b c = if c = 1 - b then (1 : ℂ) else 0 := by
    fin_cases b <;> fin_cases c <;> rfl
  by_cases h : ∀ j, j ≠ i → s j = t j
  · have eq : t = Function.update s i (1 - s i) ↔ t i = 1 - s i := by
      constructor
      · rintro rfl; simp
      · intro v; funext j
        by_cases ji : j = i
        · subst j; simpa using v
        · simpa [Function.update_of_ne ji] using (h j ji).symm
    simp only [Matrix.smul_apply, smul_eq_mul, siteOp, Matrix.of_apply, ite_eq_left h, entry, eq]
    split_ifs <;> simp
  · have ne : t ≠ Function.update s i (1 - s i) := by
      rintro rfl; exact h (fun j hj => by simp [Function.update_of_ne hj])
    simp only [Matrix.smul_apply, smul_eq_mul, siteOp, Matrix.of_apply, ite_eq_right h, ite_eq_right ne, mul_zero]

/-- Site acceptance tests the amplitude against every attainable flip gap.
A zero amplitude passes even when the corresponding gap vanishes. -/
def Pass (e : Config L → ℝ) (a : ℝ) (i : Fin L) (ρ : ℝ) : Prop :=
  ∀ s, |a| ≤ ρ * |e s - e (Function.update s i (1 - s i))|

/-- Single-site generator, with a dimension-independent sharp ratio bound. -/
theorem spin_generator (e : Config L → ℝ) (a : ℝ) (i : Fin L) {ρ : ℝ}
    (hr : 0 ≤ ρ) (pass : Pass e a i ρ) :
    let V := (a : ℂ) • siteOp i (pauli 0)
    let A := swGenerator e V
    let D := diagonal (fun s => (e s : ℂ))
    star A = -A ∧ ‖A‖ ≤ ρ ∧ A * D - D * A = -V := by
  classical
  intro V A D
  have herm : V.IsHermitian := isHermitian_real_smul a (isHermitian_siteOp_pauli i 0)
  let dest (s : Config L) := Function.update s i (1 - s i)
  have entry (s t : Config L) : V s t = if t = dest s then (a : ℂ) else 0 :=
    transverse_entry a i s t
  have ratios (s t : Config L) : ‖V s t‖ ≤ ρ * |e s - e t| := by
    by_cases hit : t = dest s
    · subst t; simpa [entry, Complex.norm_real] using pass s
    · simp only [entry, ite_eq_right hit, norm_zero]
      exact mul_nonneg hr (abs_nonneg _)
  refine ⟨swGenerator_skew e herm, ?_, ?_⟩
  · have h := swGenerator_ratio_menu e V herm (fun s => {dest s})
        (fun s t out => by simpa [entry] using (ite_eq_right (by simpa using out) :
          (if t = dest s then (a : ℂ) else 0) = 0)) 1
        (fun _ => by simp) hr (fun s t _ => ratios s t)
    simpa using h
  · ext s t
    simp only [A, D, Matrix.sub_apply, mul_diagonal, diagonal_mul, swGenerator,
      Matrix.of_apply, Matrix.neg_apply]
    by_cases eq : e s = e t
    · have z : V s t = 0 := norm_le_zero_iff.mp (by simpa [eq] using ratios s t)
      simp [z]
    · push_cast
      field_simp [show (e s : ℂ) - e t ≠ 0 by exact_mod_cast sub_ne_zero.mpr eq]
      ring

/-- The same exponential rotates every passing site simultaneously. The
first-order terms on the complement may have arbitrary size. -/
theorem simultaneous_rotation (e : Config L → ℝ) (a : Fin L → ℝ)
    (good : Finset (Fin L)) {ρ : ℝ} (hr : 0 ≤ ρ)
    (pass : ∀ i ∈ good, Pass e (a i) i ρ) :
    let V (i : Fin L) := (a i : ℂ) • siteOp i (pauli 0)
    let D := diagonal (fun s => (e s : ℂ))
    let T := ∑ i ∈ good, V i
    let K := ∑ i ∈ goodᶜ, V i
    let A := ∑ i ∈ good, swGenerator e (V i)
    star A = -A ∧ A * D - D * A = -T ∧ ‖A‖ ≤ good.card * ρ ∧
      ∃ W : unitaryGroup (Config L) ℂ, W.val = exp A ∧ ‖W.val - 1‖ ≤ ‖A‖ ∧
        ‖W.val * (D + ∑ i, V i) * star W.val - (D + K)‖ ≤
          2 * ‖A‖ * (‖T‖ + ‖K‖) := by
  classical
  intro V D T K A
  have cert (i) (hi : i ∈ good) := spin_generator e (a i) i hr (pass i hi)
  have sk : star A = -A := by
    dsimp only [A]; rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => (cert i hi).1
  have can : A * D - D * A = -T := by
    dsimp only [A,T]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => (cert i hi).2.2
  have an : ‖A‖ ≤ good.card * ρ :=
    (norm_sum_le ..).trans ((Finset.sum_le_sum fun i hi => (cert i hi).2.1).trans_eq (by simp))
  let W : unitaryGroup (Config L) ℂ := ⟨exp A, WeakLink.Approx.matrix_exp_skew_unitary A sk⟩
  have move : ‖W.val - 1‖ ≤ ‖A‖ := WeakLink.Approx.matrix_rotation_distance A sk
  have hs : star W.val = exp (-A) := by simp [W, star_exp, sk]
  have base : ‖W.val * (D + T) * star W.val - D‖ ≤ 2 * ‖A‖ * ‖T‖ := by
    rw [hs]
    simpa only [add_zero] using WeakLink.Approx.matrix_rotation_error D T 0 A sk
      (by simpa using can) (by simp)
  have rest := norm_conj_sub_le W K
  have decomp : (∑ i, V i) = T + K := (Finset.sum_add_sum_compl good V).symm
  refine ⟨sk, can, an, W, rfl, move, ?_⟩
  rw [decomp, ← add_assoc, mul_add, add_mul, show W.val * (D + T) * star W.val +
    W.val * K * star W.val - (D + K) =
      (W.val * (D + T) * star W.val - D) + (W.val * K * star W.val - K) by abel]
  apply (norm_add_le ..).trans
  nlinarith only [base, rest, mul_le_mul_of_nonneg_right move (norm_nonneg K)]

private theorem supported_flipTerm (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (i : Fin L) (r : ℕ) : MFI.SupportedOn (ball i r) (flipTerm γ ω o i) := by
  intro j hj P
  have ne : j ≠ i := fun eq => hj (eq ▸ (by simp [ball]))
  exact Commute.smul_right (Anderson.siteOp_commute ne P (pauli 0)) _

/-- The full box diagonal in the denominator can be replaced by a frozen
radius-one diagonal at this site, including at either boundary. -/
theorem generator_supported (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ) (i : Fin L) :
    MFI.SupportedOn (ball i 1) (swGenerator (bareEnergy ω o) (flipTerm γ ω o i)) := by
  let B := ball i 1
  let V := flipTerm γ ω o i
  have hc : i ∈ B := by simp [B, ball]
  have commuteFlip (s : Config L) : splice B (flip s i) 0 = flip (splice B s 0) i := by
    funext j
    by_cases ji : j = i
    · subst j; simp [splice, hc]
    · simp [splice, flip_other _ ji]
  have frozen : swGenerator (bareEnergy ω o) V =
      swGenerator (fun s => bareEnergy ω o (splice B s 0)) V := by
    ext s t
    by_cases hit : t = flip s i
    · subst t
      simp only [swGenerator, Matrix.of_apply, commuteFlip]
      rw [show bareEnergy ω o (splice B s 0) - bareEnergy ω o (flip (splice B s 0) i) =
        bareEnergy ω o s - bareEnergy ω o (flip s i) from bareEnergy_flip_sub_splice ω o s 0 i]
    · have van : V s t = 0 := (transverse_entry _ i s t).trans (ite_eq_right hit)
      simp [swGenerator, van]
  change MFI.SupportedOn B (swGenerator _ V)
  rw [frozen]
  exact swGenerator_frozen_support B _ (supported_flipTerm γ ω o i 1)

theorem centered_bound (P : Interaction L (Fin L)) (r : ℕ)
    (region : ∀ i, P.region i = ball i r) {μ b : ℝ} (hm : 0 ≤ μ) (hb : 0 ≤ b)
    (amp : ∀ i, ‖P.term i‖ ≤ b) :
    P.Bounded μ (((2*r+1 : ℕ) : ℝ) * Real.exp (μ * (2*r+1 : ℕ)) * b) := by
  intro x
  let w := Real.exp (μ * (2*r+1 : ℕ)) * b
  have cost (i : Fin L) : P.weight μ i ≤ w := by
    apply mul_le_mul _ (amp i) (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [region]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast MFI.card_ball_le i r) hm
  have symm (i : Fin L) : x ∈ P.region i ↔ i ∈ ball x r := by
    rw [region]; simp [ball, and_comm]
  simp_rw [symm]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine (Finset.sum_le_sum fun i _ => cost i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have card : ((ball x r).card : ℝ) ≤ ((2*r+1 : ℕ) : ℝ) := by exact_mod_cast MFI.card_ball_le x r
  exact (mul_le_mul_of_nonneg_right card
    (show 0 ≤ w from mul_nonneg (Real.exp_pos _).le hb)).trans_eq (by dsimp [w]; ring)

/-- Weighted simultaneous first rotation of the physical Hamiltonian. Only
the rejected spin flips survive linearly. The local mass of the full
nonlinear correction is uniform in the chain length. -/
theorem weighted_first_rotation (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (good : Finset (Fin L)) {g ρ μ ν : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ ρ)
    (hn : 0 ≤ ν) (loss : ν < μ)
    (amp : ∀ i : Fin L, |γ * transverse ω (o + (i.val : ℤ))| ≤ g)
    (pass : ∀ i ∈ good, Pass (bareEnergy ω o) (γ * transverse ω (o + (i.val : ℤ))) i ρ) :
    let a := 3 * Real.exp (3*μ) * ρ
    let b := Real.exp μ * g
    let q := 4 * Real.exp 1 * a / (μ - ν)
    q < 1 → ∃ (A : Interaction L (Fin L)) (W : unitaryGroup (Config L) ℂ)
        (F : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
      (∀ i, A.region i = ball i 1) ∧
      (∀ i, A.term i = if i ∈ good then swGenerator (bareEnergy ω o) (flipTerm γ ω o i) else 0) ∧
      W.val = exp A.total ∧ A.Bounded μ a ∧
      MBL.Imbrie.inEigenbasis W (boxHam γ ω o L) =
        bareDiagonal ω o L + (∑ i ∈ goodᶜ, flipTerm γ ω o i) + F.total ∧
      F.Intervals ∧ F.Bounded ν (3*b*q/(1-q)) := by
  classical
  intro a b q small
  let e : Config L → ℝ := bareEnergy ω o
  let v (i : Fin L) := flipTerm γ ω o i
  let E : Interaction L (Fin L) := ⟨fun i => ball i 0, v, fun i => supported_flipTerm γ ω o i 0⟩
  let T := E.select (· ∈ good)
  let A : Interaction L (Fin L) :=
    ⟨fun i => ball i 1, fun i => if i ∈ good then swGenerator e (v i) else 0, by
      intro i
      split_ifs
      · exact generator_supported γ ω o i
      · exact fun _ _ _ => Commute.zero_right _⟩
  let D := bareDiagonal ω o L
  have hm := hn.trans loss.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le hg
  have input (i : Fin L) : ‖E.term i‖ ≤ g := by
    change ‖(_ : ℂ) • siteOp i (pauli 0)‖ ≤ g
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le i 0)).trans (amp i)
  have eb : E.Bounded μ b := by
    simpa [b] using centered_bound E 0 (fun _ => rfl) hm hg input
  have hcert (i) (hi : i ∈ good) := spin_generator e _ i hr (pass i hi)
  have ab : A.Bounded μ a := by
    have gen (i : Fin L) : ‖A.term i‖ ≤ ρ := by
      by_cases hi : i ∈ good
      · simpa only [A, v, flipTerm, hi, ite_true] using (hcert i hi).2.1
      · simpa [A, hi] using hr
    simpa [a, mul_comm μ] using centered_bound A 1 (fun _ => rfl) hm hr gen
  have skew : star A.total = -A.total := by
    simp only [Interaction.total, star_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ good
    · simpa only [A, v, flipTerm, hi, ite_true] using (hcert i hi).1
    · simp [A, hi]
  have can : A.total * D - D * A.total = -T.total := by
    simp only [Interaction.total, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ good
    · simpa only [A, T, E, D, bareDiagonal, e, v, flipTerm, Interaction.select, hi, ite_true] using (hcert i hi).2.2
    · simp [A, T, Interaction.select, hi]
  have intsA := Interaction.intervals_of_balls id (fun _ => 1) (V := A) (fun _ => rfl)
  have intsE := Interaction.intervals_of_balls id (fun _ => 0) (V := E) (fun _ => rfl)
  obtain ⟨form, fi, fb⟩ := SweptPulledLie.eliminate A E T D can intsA intsE
    (Interaction.intervals_select intsE _) hn loss ha hb hb ab eb (Interaction.bounded_select _ eb) small
  let W : unitaryGroup (Config L) ℂ := ⟨exp A.total, WeakLink.Approx.matrix_exp_skew_unitary _ skew⟩
  have kept : E.total - T.total = ∑ i ∈ goodᶜ, v i := by
    have te : T.total = ∑ i ∈ good, v i := by
      change (∑ i : Fin L, if i ∈ good then v i else 0) = _
      rw [← Finset.sum_filter]
      simp
    rw [te]
    exact sub_eq_of_eq_add ((Finset.sum_add_sum_compl good v).symm.trans (add_comm ..))
  refine ⟨A, W, SweptPulledLie.correction A E T, fun _ => rfl, fun _ => rfl, rfl, ab, ?_, fi, ?_⟩
  · rw [kept] at form
    change exp A.total * boxHam γ ω o L * star (exp A.total) = _
    rw [star_exp, skew]
    simpa only [boxHam, E, D, v, Interaction.total] using form
  · convert fb using 1; ring

end ImbrieModel.FirstRotation
