import imbrie.ext.bounded_rg.RepeatedPivot

/-! A fixed-pattern estimate for arbitrary interleavings of regularized
Jacobi rotations, including disorder-dependent choices of the earlier pairs. -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG
open BoundedMBL
variable {L : ℕ}

theorem real_pair_mix_le (x a b B : ℝ) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.cos x*a+Real.sin x*b| ≤ Real.sqrt 2*B := by
  have norm : |Real.cos x|+|Real.sin x| ≤ Real.sqrt 2 := by
    nlinarith only [Real.sin_sq_add_cos_sq x,sq_abs (Real.cos x),sq_abs (Real.sin x),
      sq_nonneg (|Real.cos x|-|Real.sin x|),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_nonneg 2,abs_nonneg (Real.cos x),abs_nonneg (Real.sin x)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right norm ((abs_nonneg _).trans ha))

private theorem step_bounds (H : Op L) (herm : H.IsHermitian) (p : Config L → Config L)
    (inv : Function.Involutive p) {g B : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (bd : ∀ s t, s ≠ t → |(H s t).re| ≤ B) :
    let X := hopSweep (fun _ => p) (fun _ => g) H 1
    (∀ s t, s ≠ t → |(X s t).re| ≤ 2*B) ∧ (∀ s, |(X s s).re-(H s s).re| ≤ 2*B) := by
  intro X
  let e (s : Config L) := (H s s).re
  let v (s : Config L) := if p s=s then 0 else (H s (p s)).re
  let θ := angle H p g
  have amp (s) : |v s| ≤ B := by
    dsimp only [v]
    split_ifs with fixed
    · simpa using hB
    · exact bd _ _ (Ne.symm fixed)
  have wd (s) : |(e s-e (p s))*θ s| ≤ |v s| := by
    change |(e s-e (p s))*(v s*softInverse g (e s-e (p s)))| ≤ _
    rw [abs_mul,abs_mul,mul_left_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (softInverse_bounds hg _).2
  constructor
  · intro s t ne
    by_cases same : p s=t
    · subst t
      have h := (pivot_step H herm p inv s (Ne.symm ne) g).2
      change 2*(X s (p s)).re = 2*(H s (p s)).re*Real.cos (2*θ s)-
        (e s-e (p s))*Real.sin (2*θ s) at h
      have a := abs_sub (2*(H s (p s)).re*Real.cos (2*θ s)) ((e s-e (p s))*Real.sin (2*θ s))
      rw [← h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul] at a
      have c : |Real.cos (2*θ s)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
      have d : |(e s-e (p s))*Real.sin (2*θ s)| ≤ 2*B := by
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)).trans
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_left_comm,← abs_mul]
        exact mul_le_mul_of_nonneg_left ((wd s).trans (amp s)) (by norm_num)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
      linarith only [a,d,mul_le_of_le_one_right (by positivity : 0 ≤ 2*|(H s (p s)).re|) c,bd _ _ ne]
    · have other : s ≠ p t := fun h => same ((congrArg p h).trans (inv t))
      have entry : (X s t).re =
          Real.cos (θ t)*(Real.cos (θ s)*(H s t).re+Real.sin (θ s)*(H (p s) t).re)+
          Real.sin (θ t)*(Real.cos (θ s)*(H s (p t)).re+Real.sin (θ s)*(H (p s) (p t)).re) := by
        change ((pairRows p θ*H*star (pairRows p θ)) s t).re=_
        simp only [mul_star_pairRows,pairRows_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
        ring
      rw [entry]
      exact (real_pair_mix_le _ _ _ _ (real_pair_mix_le _ _ _ _ (bd _ _ ne) (bd _ _ same))
        (real_pair_mix_le _ _ _ _ (bd _ _ other) (bd _ _ (inv.injective.ne ne)))).trans_eq
          (by rw [← mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  · intro s
    have diag := pair_rotation_diagonal H herm p g e v (fun _ => rfl)
      (fun u hu => by simp [v,hu]) s
    change (X s s).re=e s+hopShift g (v s) (e s-e (p s)) at diag
    change |(X s s).re-e s| ≤ _
    rw [diag,add_sub_cancel_left]
    change |v s*Real.sin (2*θ s)-(e s-e (p s))*Real.sin (θ s)^2| ≤ _
    have first : |v s*Real.sin (2*θ s)| ≤ B := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
        ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)).trans (amp s)
    have second : |(e s-e (p s))*Real.sin (θ s)^2| ≤ B := by
      rw [sq,← mul_assoc,abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
        ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)).trans
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)).trans
        ((by simpa only [abs_mul] using wd s : |e s-e (p s)| * |θ s| ≤ |v s|).trans (amp s))
    exact (abs_sub ..).trans ((add_le_add first second).trans_eq (two_mul B).symm)

/-- Volume-independent propagation for a finite sequence of regularized pair
rotations. The linear cost in the running hopping avoids the norm of the
extensive diagonal Hamiltonian. -/
theorem mixed_pivot_bounds (H : Op L) (herm : H.IsHermitian) (p : ℕ → Config L → Config L)
    (inv : ∀ j, Function.Involutive (p j)) (g : ℕ → ℝ) (hg : ∀ j,0 < g j)
    (B : ℝ) (hB : 0 ≤ B) (bd : ∀ s t, s≠t → |(H s t).re| ≤ B) (n : ℕ) :
    let X := hopSweep p g H n
    (∀ s t, s≠t → |(X s t).re| ≤ 2^n*B) ∧
      (∀ s, |(X s s).re-(H s s).re| ≤ 2*(2^n-1)*B) := by
  induction n with
  | zero => simpa [hopSweep] using bd
  | succ n ih =>
    obtain ⟨U,frame,_⟩ := hopSweep_frame p g H herm n (fun j _ => inv j)
    have hX : (hopSweep p g H n).IsHermitian := by rw [frame]; exact isHermitian_inEigenbasis herm
    have step := step_bounds _ hX (p n) (inv n) (hg n) (by positivity) ih.1
    let X := hopSweep p g H
    change (∀ s t,s ≠ t → |(X (n+1) s t).re| ≤ 2*(2^n*B)) ∧
        (∀ s, |(X (n+1) s s).re-(X n s s).re| ≤ 2*(2^n*B)) at step
    constructor
    · intro s t ne
      exact (step.1 s t ne).trans_eq (by rw [pow_succ]; ring)
    · intro s
      change |(X (n+1) s s).re-(H s s).re| ≤ _
      have tri := abs_sub_le (X (n+1) s s).re (X n s s).re (H s s).re
      exact tri.trans ((add_le_add (step.2 s) (ih.2 s)).trans_eq (by rw [pow_succ]; ring))

/-- At an arbitrary prescribed depth, previous gates may revisit the tested
cut and their involutions and cutoffs may depend on the entire sample. The
factor 2^n limits this estimate to finite depth at fixed hopping. -/
theorem law_mixed_return_angle (J Δ : ℝ) (o : ℕ) (i : Fin L) (s t : Config L)
    (flip : s i ≠ t i) (p : Disorder → ℕ → Config L → Config L)
    (inv : ∀ ω j, Function.Involutive (p ω j)) (g : Disorder → ℕ → ℝ)
    (hg : ∀ ω j, 0 < g ω j) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    law {ω | p ω n s=t ∧ θ ≤ |angle (hopSweep (p ω) (g ω) (boxHam J Δ ω o L) n) (p ω n) (g ω n) s|} ≤
      ENNReal.ofReal ((2^n/θ+4*(2^n-1))*(6*|J|)/2) := by
  let B := 6*|J|
  let ε := (2^n/θ+4*(2^n-1))*B
  let gap (ω : Disorder) := (boxHam J Δ ω o L s s).re-(boxHam J Δ ω o L t t).re
  have nonneg : (0:ℝ) ≤ 2^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have eps : 0 ≤ ε := by dsimp [ε,B]; positivity
  have charge : |blockCharge {i} s-blockCharge {i} t|=2 := by
    simp only [blockCharge,Finset.sum_singleton]
    generalize s i = a at flip ⊢
    generalize t i = b at flip ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  have neq : blockCharge {i} s≠blockCharge {i} t := by intro h; simp [h] at charge
  have law0 := law_blockCharge_sweep_gap (fun _ => id) (fun _ => 1) J Δ o 0 {i}
    (fun _ _ u => rfl) (fun _ _ _ => rfl) s t neq 0 ε eps
  simp only [sweepGap,hopSweep,sub_zero,Finset.card_singleton,Nat.cast_one,one_mul,charge] at law0
  apply (measure_mono (t := {ω | |gap ω| ≤ ε}) ?_).trans law0
  rintro ω ⟨pair,big⟩
  let H := boxHam J Δ ω o L
  let X := hopSweep (p ω) (g ω) H n
  have bare (u v : Config L) (ne : u≠v) : |(H u v).re| ≤ B := by
    have eq : H u v=(Interaction.hopping J L).total u v := by
      simp [H,boxHam_eq_zero_add_hopping J Δ ω o,boxHam_zero_diagonal,diagonal_apply_ne _ ne,
        Interaction.hopping,Interaction.total,Matrix.sum_apply]
    rw [eq]
    exact physical_hop_amplitude_bound J u v
  have est := mixed_pivot_bounds H (boxHam_isHermitian ..) (p ω) (inv ω) (g ω) (hg ω)
    B (by dsimp [B]; positivity) bare n
  let d := (X s s).re-(X t t).re
  have ne : s ≠ t := fun h => flip (congrFun h i)
  change θ ≤ |angle X (p ω n) (g ω n) s| at big
  simp only [angle,pair,Ne.symm ne,ite_false,abs_mul] at big
  have near : |d| ≤ 2^n*B/θ := by
    apply (le_div_iff₀ hθ).mpr
    apply (mul_le_mul_of_nonneg_left big (abs_nonneg d)).trans
    rw [mul_left_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (softInverse_bounds (hg ω n) d).2).trans (est.1 s t ne)
  have tr : |gap ω| ≤ |d| + (|(X s s).re-(H s s).re|+|(X t t).re-(H t t).re|) := by
    have id : gap ω=d-(((X s s).re-(H s s).re)-((X t t).re-(H t t).re)) := by
      dsimp only [gap,d,H]; ring
    rw [id]
    exact (abs_sub ..).trans (add_le_add le_rfl (abs_sub ..))
  exact tr.trans ((add_le_add near (add_le_add (est.2 s) (est.2 t))).trans_eq (by dsimp only [ε]; ring))

end BoundedRG
