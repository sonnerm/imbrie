import imbrie.ext.bounded_mbl.OrbitalJacobi

/-! # Sensitivity of the physical orbital gap to distant spectator spins -/

open Matrix MBL Anderson MeasureTheory BoundedRG.Jacobi
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

private def weightTail (J : ℝ) (column : Bool) (x : Fin L) (r : ℕ) (ω : Disorder) :=
  ∑ y∈outside x r, if column then (freeRows J ω L y x)^2 else (freeRows J ω L x y)^2

private theorem tail_integrable (J : ℝ) (b : Bool) (x : Fin L) (r : ℕ) : Integrable (weightTail J b x r) law := by
  apply integrable_finsetSum
  intro y _
  split <;> apply freeRows_sq_integrable

private theorem tail_measurable (J : ℝ) (b : Bool) (x : Fin L) (r : ℕ) : Measurable (weightTail J b x r) := by
  apply Finset.measurable_fun_sum
  intro y _
  split <;> apply freeRows_sq_measurable

private theorem tail_nonneg (J : ℝ) (b : Bool) (x : Fin L) (r : ℕ) (ω : Disorder) :
    0≤weightTail J b x r ω := Finset.sum_nonneg fun _ _ => by split <;> positivity

private def tailScale (J : ℝ) (r : ℕ) :=
  64*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J*(1/2:ℝ)^r

private theorem mean_weightTail (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (b : Bool) (x : Fin L) (r : ℕ) :
    (∫ ω,weightTail J b x r ω ∂law) ≤ tailScale J r := by
  let A := 16*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J
  have nn : 0≤A := by dsimp [A,spinPrefactor,spinRate]; positivity
  unfold weightTail
  rw [integral_finsetSum _ (fun y _ => by split <;> apply freeRows_sq_integrable)]
  have h := Finset.sum_le_sum (s := outside x r) (f := fun y => ∫ ω, (if b then (freeRows J ω L y x)^2 else (freeRows J ω L x y)^2) ∂law) (g := fun y => A*(1/2:ℝ)^Nat.dist x.val y.val)
    fun y hy => by
      have far := (Finset.mem_filter.mp hy).2
      have ne : y≠x := by rintro rfl; simp at far
      cases b
      · exact mean_freeRows_sq_off J hJ small x y ne
      · simpa only [Bool.true_eq,ite_true,Nat.dist_comm y.val x.val] using mean_freeRows_sq_off J hJ small y x ne.symm
  rw [← Finset.mul_sum] at h
  have sub : outside x r ⊆ Finset.univ.filter (fun y : Fin L => r≤Nat.dist x.val y.val) :=
    fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2.le⟩
  refine h.trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => by positivity)).trans (geometric_far (by norm_num) (by norm_num) x r)) nn).trans_eq ?_)
  unfold A tailScale
  ring

private def tailGuard (J : ℝ) (x : Fin L) (r : ℕ) (ω : Disorder) :=
  weightTail J false x r ω + ∑ i∈ball x (r+1),weightTail J true i r ω

private theorem guard_nonneg (J : ℝ) (x : Fin L) (r : ℕ) (ω : Disorder) : 0≤tailGuard J x r ω :=
  add_nonneg (tail_nonneg ..) (Finset.sum_nonneg fun _ _ => tail_nonneg ..)

private theorem guard_integrable' (J : ℝ) (x : Fin L) (r : ℕ) : Integrable (tailGuard J x r) law :=
  (tail_integrable ..).add (integrable_finsetSum _ (fun _ _ => tail_integrable ..))

private theorem mean_tailGuard (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin L) (r : ℕ) :
    (∫ ω,tailGuard J x r ω ∂law) ≤ (2*(r:ℝ)+4)*tailScale J r := by
  unfold tailGuard
  rw [integral_add (tail_integrable ..) (integrable_finsetSum _ (fun _ _ => tail_integrable ..)),
      integral_finsetSum _ (fun _ _ => tail_integrable ..)]
  have h := Finset.sum_le_sum (s := ball x (r+1)) fun i _ => mean_weightTail J hJ small true i r
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have cnt : ((ball x (r+1)).card:ℝ) ≤ 2*(r:ℝ)+3 := by exact_mod_cast (MFI.card_ball_le x (r+1)).trans (by omega)
  have pos : 0≤tailScale J r := by unfold tailScale spinRate spinPrefactor; positivity
  linarith only [mean_weightTail J hJ small false x r,h.trans (mul_le_mul_of_nonneg_right cnt pos)]

private theorem remote_weights (J : ℝ) (ω : Disorder) (x : Fin (n+1)) (r : ℕ) :
    let V := freeRows J ω (n+1)
    ∑ e : Fin n, ∑ y∈outside x (2*r+1),bondWeight (V.col e.castSucc) (V.col e.succ) x y ≤ 8*tailGuard J x r ω := by
  intro V
  apply local_diagonal_bond_tail V x r (guard_nonneg ..) (freeRows_norm J ω x)
    (fun i => by simpa only [← sq,ite_true] using freeRows_columns J ω i i)
  · have h : weightTail J false x r ω≤tailGuard J x r ω := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => tail_nonneg ..)
    simpa [weightTail,V] using h
  · intro i hi
    have mem : i∈ball x (r+1) := by simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist] at hi ⊢; omega
    have h := Finset.single_le_sum (f := fun k => weightTail J true k r ω) (fun k _ => tail_nonneg ..) mem
    have h' : weightTail J true i r ω≤tailGuard J x r ω := h.trans (le_add_of_nonneg_left (tail_nonneg ..))
    simpa [weightTail,V] using h'

/-- For one changed occupation and fixed disorder, compare the actual gap
between two backgrounds agreeing on the collar of that occupation. -/
private theorem single_background (J Δ : ℝ) (ω : Disorder) (r : ℕ) (x : Fin (n+1))
    (s t u v : Config (n+1))
    (st : ∀ k,k≠x → s k=t k) (uv : ∀ k,k≠x → u k=v k)
    (su : ∀ k,Nat.dist x.val k.val≤2*r+1 → s k=u k)
    (tv : ∀ k,Nat.dist x.val k.val≤2*r+1 → t k=v k) :
    |(orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω t)-
      (orbitalEnergyAt J Δ ω u-orbitalEnergyAt J Δ ω v)| ≤ 32*|Δ| *tailGuard J x r ω := by
  let V := freeRows J ω (n+1)
  let W (e : Fin n) := bondWeight (V.col e.castSucc) (V.col e.succ)
  let z := spinSign (s x)-spinSign (t x)
  let f k := (spinSign (s k)+spinSign (t k))-(spinSign (u k)+spinSign (v k))
  have two (a b : Fin 2) : |spinSign a+spinSign b|≤2 := (abs_add_le ..).trans (by norm_num [sign_abs])
  have fub k : |f k|≤4 := (abs_sub ..).trans (by linarith only [two (s k) (t k),two (u k) (v k)])
  have row (e : Fin n) : |∑ k,W e x k*f k|≤4*∑ k∈outside x (2*r+1),W e x k := by
    have restrict : ∑ k∈outside x (2*r+1),W e x k*f k=∑ k,W e x k*f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have near : Nat.dist x.val k.val≤2*r+1 := by simpa [outside] using hk
      simp [f,su k near,tv k near]
    rw [← restrict,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (show 0≤W e x k from sq_nonneg _),mul_comm 4]
    exact mul_le_mul_of_nonneg_left (fub k) (sq_nonneg _)
  have sum := (Finset.abs_sum_le_sum_abs (fun e : Fin n => ∑ k,W e x k*f k) Finset.univ).trans
    (Finset.sum_le_sum fun e _ => row e)
  rw [← Finset.mul_sum] at sum
  have zub : |z|≤2 := (abs_sub ..).trans (by norm_num [sign_abs])
  simp only [orbitalEnergyAt_eq]
  rw [single_gap _ W (fun _ a b => bondWeight_symm _ _ a b) Δ s t x st,
      single_gap _ W (fun _ a b => bondWeight_symm _ _ a b) Δ u v x uv]
  rw [← su x (by simp),← tv x (by simp),←mul_sub,add_sub_add_left_eq_sub,←mul_sub]
  simp only [← Finset.sum_sub_distrib,←mul_sub]
  change |z*(Δ/2*∑ e,∑ k,W e x k*f k)|≤_
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have bnd := sum.trans (mul_le_mul_of_nonneg_left (remote_weights J ω x r) (by norm_num))
  calc
    _ ≤ 2*(|Δ|/2*(4*(8*tailGuard J x r ω))) := by gcongr
    _ = _ := by ring


private theorem changed_background (J Δ : ℝ) (ω : Disorder) (r : ℕ) (S : Finset (Fin (n+1)))
    (s t u v : Config (n+1)) (st : ∀ k,k∉S → s k=t k) (uv : ∀ k,k∉S → u k=v k)
    (su : ∀ x∈S,∀ k,Nat.dist x.val k.val≤2*r+1 → s k=u k)
    (tv : ∀ x∈S,∀ k,Nat.dist x.val k.val≤2*r+1 → t k=v k) :
    |(orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω t)-
      (orbitalEnergyAt J Δ ω u-orbitalEnergyAt J Δ ω v)| ≤
      ∑ x∈S,32*|Δ| *tailGuard J x r ω := by
  induction S using Finset.induction_on generalizing s u with
  | empty =>
    have a : s=t := funext fun k => st k (by simp)
    have b : u=v := funext fun k => uv k (by simp)
    simp [a,b]
  | @insert x S xs ih =>
    let s' := Function.update s x (t x)
    let u' := Function.update u x (v x)
    have upd (y : Fin (n+1)) (hy : y∈insert x S) (k : Fin (n+1)) (near : Nat.dist y.val k.val≤2*r+1) :
        s' k=u' k := by
      by_cases eq : k=x
      · subst k; simp [s',u',tv x (Finset.mem_insert_self ..) x (by simp)]
      · simpa [s',u',Function.update_of_ne eq] using su y hy k near
    have one := single_background J Δ ω r x s s' u u' (fun k ne => (Function.update_of_ne ne ..).symm)
      (fun k ne => (Function.update_of_ne ne ..).symm) (su x (Finset.mem_insert_self ..)) (upd x (Finset.mem_insert_self ..))
    have rest := ih s' u' (fun k hk => by
      by_cases eq : k=x
      · subst k; simp [s']
      · simpa [s',Function.update_of_ne eq] using st k (by simp [eq,hk]))
      (fun k hk => by
        by_cases eq : k=x
        · subst k; simp [u']
        · simpa [u',Function.update_of_ne eq] using uv k (by simp [eq,hk]))
      (fun y hy => upd y (Finset.mem_insert_of_mem hy)) (fun y hy => tv y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert xs]
    refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add one rest))
    apply le_of_eq; congr 1; ring

/-- One error covers all transitions supported on S and every pair of
backgrounds agreeing throughout its collar. -/
theorem block_gap_spectator_tail (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (S : Finset (Fin (n+1))) (r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧ (∀ ω,0≤E ω) ∧
      (∀ ω (s t u v : Config (n+1)),
        (∀ k,k∉S → s k=t k) → (∀ k,k∉S → u k=v k) →
        (∀ x∈S,∀ k,Nat.dist x.val k.val≤2*r+1 → s k=u k) →
        (∀ x∈S,∀ k,Nat.dist x.val k.val≤2*r+1 → t k=v k) →
        let X := (orbitalStart J Δ ω (n+1)).matrix
        |BoundedRG.pivotGap X s t-BoundedRG.pivotGap X u v|≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ S.card*(32*|Δ|)*((2*(r:ℝ)+4)*
        (64*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J*(1/2:ℝ)^r)) := by
  let c := 32*|Δ|
  have cn : 0≤c := by dsimp [c]; positivity
  have me (x : Fin (n+1)) : Measurable (tailGuard J x r) :=
    (tail_measurable ..).add (Finset.measurable_fun_sum _ fun _ _ => tail_measurable ..)
  refine ⟨fun ω => ∑ x∈S,c*tailGuard J x r ω,
    Finset.measurable_fun_sum _ (fun x _ => measurable_const.mul (me x)),
    integrable_finsetSum _ (fun x _ => (guard_integrable' ..).const_mul c),fun ω => Finset.sum_nonneg
      (fun x _ => mul_nonneg cn (guard_nonneg ..)),?_,?_⟩
  · exact fun ω => changed_background J Δ ω r S
  · rw [integral_finsetSum _ (fun x _ => (guard_integrable' ..).const_mul c)]
    simp_rw [integral_const_mul]
    have h := Finset.sum_le_sum (s := S) fun x _ => mul_le_mul_of_nonneg_left (mean_tailGuard J hJ small x r) cn
    refine h.trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]; dsimp only [c,tailScale]; ring

/-- One integrable error bounds the change of a prescribed mask's diagonal
gap for every pair of rows agreeing on the collar of its changed orbitals. -/
theorem orbital_gap_spectator_tail (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (m : Mask (n+1)) (r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω,0≤E ω) ∧
      (∀ ω (s u : Config (n+1)), (∀ x∈maskSites m,∀ k,Nat.dist x.val k.val≤2*r+1 → s k=u k) →
        let X := (orbitalStart J Δ ω (n+1)).matrix
        |BoundedRG.pivotGap X s (m.swap s)-BoundedRG.pivotGap X u (m.swap u)|≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ (maskSites m).card*(32*|Δ|)*((2*(r:ℝ)+4)*
        (64*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J*(1/2:ℝ)^r)) := by
  let S := maskSites m
  obtain ⟨E,me,integ,nn,gap,mean⟩ := block_gap_spectator_tail J Δ hJ small S r
  refine ⟨E,me,integ,nn,?_,mean⟩
  intro ω s u agree
  have same (v : Config (n+1)) (k : Fin (n+1)) (out : k∉S) : v k=m.swap v k := by
    have nz : m.bits k≠1 := fun eq => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    have zero : m.bits k=0 := by omega
    simp [Mask.swap,zero]
  exact gap ω s (m.swap s) u (m.swap u) (same s) (same u) agree
    (fun x hx k hk => by simp [Mask.swap,agree x hx k hk])

end BoundedMBL.FreeRotation
