import imbrie.ext.bounded_mbl.OrbitalHartreeDrift

/-! # Comparing interacting orbital energy gaps with bare field gaps -/

open MBL Matrix Anderson MBL.Imbrie
noncomputable section
namespace BoundedMBL.FreeRotation

variable {n : ℕ}

def spinSign (b : Fin 2) : ℝ := if b=1 then -1 else 1

private theorem sign_coe (b : Fin 2) : (spinSign b : ℂ)=zsign b := by
  fin_cases b <;> norm_num [spinSign,zsign]

theorem sign_abs (b : Fin 2) : |spinSign b|=1 := by unfold spinSign; split <;> norm_num

def pairEnergy (d : Fin (n+1) → ℝ) (W : Fin n → Fin (n+1) → Fin (n+1) → ℝ)
    (Δ : ℝ) (s : Config (n+1)) :=
  (∑ x, d x*spinSign (s x)) + Δ/2*∑ e,∑ x,∑ y,W e x y*spinSign (s x)*spinSign (s y)

def diagonalField (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (J : ℝ) (ω : Disorder) (x : Fin (n+1)) :=
  (V * chainMatrix J ω (n+1) * Vᵀ) x x

def orbitalEnergyAt (J Δ : ℝ) (ω : Disorder) (s : Config (n+1)) : ℝ :=
  (inEigenbasis (spinDressing (n+1) (fun k => -J⁻¹*ω k)) (BoundedMBL.hamiltonian J Δ (n+1) ω) s s).re

theorem orbitalEnergyAt_eq (J Δ : ℝ) (ω : Disorder) (s : Config (n+1)) :
    let V := freeRows J ω (n+1)
    orbitalEnergyAt J Δ ω s = pairEnergy (diagonalField V J ω)
      (fun e => bondWeight (V.col e.castSucc) (V.col e.succ)) Δ s := by
  intro V
  let U := spinDressing (n+1) (fun k => -J⁻¹*ω k)
  have rot : Rotation (U:Op (n+1)) V := rotation_dressing _
  have z (e : Fin n) : (orbitalZ (V.col e.castSucc)*orbitalZ (V.col e.succ)) s s =
      (1/2:ℂ)*∑ x,∑ y, (bondWeight (V.col e.castSucc) (V.col e.succ) x y:ℂ)*zsign (s x)*zsign (s y) := by
    rw [orbital_product_diag]
    have ne : e.castSucc≠e.succ := by intro eq; have := congrArg Fin.val eq; simp at this
    have o : ∑ i, (V.col e.castSucc) i*(V.col e.succ) i=0 := by
      change ∑ k,freeRows J ω (n+1) k e.castSucc*freeRows J ω (n+1) k e.succ=0
      simpa only [ite_eq_right ne] using freeRows_columns J ω e.castSucc e.succ
    rw [o]; norm_num
  have comp : inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω) s s =
      ((pairEnergy (diagonalField V J ω) (fun e => bondWeight (V.col e.castSucc) (V.col e.succ)) Δ s:ℝ):ℂ) := by
    rw [rotated_xxz rot,Matrix.add_apply,quadratic_diag,Matrix.sum_apply]
    conv_lhs => rhs; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,lt_irrefl,dite_false,Matrix.zero_apply,add_zero,Fin.val_castSucc,
      Nat.succ_lt_succ_iff,Fin.is_lt,dite_true,Matrix.smul_apply,smul_eq_mul]
    change (∑ x,(diagonalField V J ω x:ℂ)*zsign (s x)) +
      (∑ e : Fin n,(Δ:ℂ)*(orbitalZ (V.col e.castSucc)*orbitalZ (V.col e.succ)) s s) = _
    simp only [z,pairEnergy,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_ofNat,sign_coe,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  exact congrArg Complex.re comp

private theorem diagonalField_formula (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (J : ℝ) (ω : Disorder) (x : Fin (n+1)) :
    diagonalField V J ω x = (∑ k,ω k.val*(V x k)^2) -
      2*J*∑ e : Fin n, V x e.castSucc * V x e.succ := by
  have single (i j : Fin (n+1)) (a : ℝ) : (V * Matrix.single i j a * Vᵀ) x x = a*V x i*V x j := by
    simp [Matrix.mul_apply,Matrix.single,mul_ite,ite_and,mul_comm,mul_left_comm]
  unfold diagonalField chainMatrix
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,single,Finset.sum_add_distrib]
  rw [sub_eq_add_neg]
  congr 1
  · simp [sq,mul_assoc]
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,lt_irrefl,dite_false,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,add_zero,
      Fin.val_castSucc,Nat.succ_lt_succ_iff,Fin.is_lt,dite_true,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,single]
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change (-J)*V x e.castSucc*V x e.succ + (-J)*V x e.succ*V x e.castSucc= _
    ring

theorem field_drift {J : ℝ} {ω : Disorder} (bounded : ∀ k, |ω k|≤1) (x : Fin (n+1)) :
    |diagonalField (freeRows J ω (n+1)) J ω x-ω x.val| ≤ 2*siteLeak J ω x+2*|J| := by
  let V := freeRows J ω (n+1)
  have row : ∑ k,(V x k)^2=1 := freeRows_norm ..
  have outside : ∑ k ∈ Finset.univ.erase x,(V x k)^2=siteLeak J ω x := by
    have h := Finset.sum_erase_add (s := Finset.univ) (fun k => (V x k)^2) (Finset.mem_univ x)
    rw [row] at h; dsimp only [siteLeak,V] at *; linarith
  have diag : |(∑ k,ω k.val*(V x k)^2)-ω x.val| ≤ 2*siteLeak J ω x := by
    have eq : (∑ k,ω k.val*(V x k)^2)-ω x.val = ∑ k,(ω k.val-ω x.val)*(V x k)^2 := by
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,row,mul_one]
    rw [eq,← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ x),sub_self,zero_mul,add_zero]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [← outside,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul,abs_of_nonneg (sq_nonneg (V x k))]
    exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans (by linarith only [bounded k.val,bounded x.val])) (sq_nonneg _)
  have side (p : Fin n ↪ Fin (n+1)) : (∑ e,(V x (p e))^2) ≤ 1 := by
    let f (k : Fin (n+1)) := (V x k)^2
    change ∑ e,f (p e) ≤ 1
    rw [← row,← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
  have hops : |∑ e : Fin n,V x e.castSucc*V x e.succ| ≤ 1 := by
    have b := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun e _ =>
      show |V x e.castSucc*V x e.succ| ≤ ((V x e.castSucc)^2+(V x e.succ)^2)/2 by
        rw [abs_mul]; nlinarith only [sq_nonneg (|V x e.castSucc|-|V x e.succ|),sq_abs (V x e.castSucc),sq_abs (V x e.succ)])
    rw [← Finset.sum_div,Finset.sum_add_distrib] at b
    have l : ∑ e : Fin n,(V x e.castSucc)^2 ≤ 1 := side Fin.castSuccEmb
    have r : ∑ e : Fin n,(V x e.succ)^2 ≤ 1 := side (Fin.succEmb n)
    exact (Finset.abs_sum_le_sum_abs ..).trans (by linarith only [l,r,b])
  rw [diagonalField_formula]
  change |(_-2*J*_)-ω x.val| ≤ _
  rw [sub_right_comm]
  refine (abs_sub ..).trans (add_le_add diag ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) hops

def bareOrbitalEnergy (Δ : ℝ) (ω : Disorder) (s : Config (n+1)) :=
  pairEnergy (fun k => ω k.val) (fun e => barePair e.castSucc e.succ) Δ s

theorem single_gap (d : Fin (n+1) → ℝ) (W : Fin n → Fin (n+1) → Fin (n+1) → ℝ)
    (sym : ∀ e a b,W e a b=W e b a) (Δ : ℝ) (s t : Config (n+1)) (x : Fin (n+1))
    (same : ∀ k,k≠x → s k=t k) :
    let z := spinSign (s x)-spinSign (t x)
    pairEnergy d W Δ s-pairEnergy d W Δ t =
      z*(d x+Δ/2*∑ e,∑ k,W e x k*(spinSign (s k)+spinSign (t k))) := by
  intro z
  have signDiff (k : Fin (n+1)) : spinSign (s k)-spinSign (t k)=(if k=x then z else 0) := by
    by_cases eq : k=x <;> simp [eq,z,same]
  have field : (∑ k,d k*spinSign (s k))-(∑ k,d k*spinSign (t k))=d x*z := by
    simp only [← Finset.sum_sub_distrib,← mul_sub,signDiff,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have pair (e : Fin n) (a b : Fin (n+1)) :
      W e a b*spinSign (s a)*spinSign (s b)-W e a b*spinSign (t a)*spinSign (t b)=
        (if a=x then z*(W e a b*spinSign (s b)) else 0) +
        (if b=x then z*(W e a b*spinSign (t a)) else 0) := by
    calc
      _ = (spinSign (s a)-spinSign (t a))*(W e a b*spinSign (s b))+
          (spinSign (s b)-spinSign (t b))*(W e a b*spinSign (t a)) := by ring
      _ = _ := by rw [signDiff,signDiff]; simp only [ite_mul,zero_mul]
  have row (e : Fin n) :
      (∑ a,∑ b,W e a b*spinSign (s a)*spinSign (s b))-
      (∑ a,∑ b,W e a b*spinSign (t a)*spinSign (t b))=
      z*(∑ k,W e x k*(spinSign (s k)+spinSign (t k))) := by
    simp only [← Finset.sum_sub_distrib,pair,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      ← Finset.ite_sum_zero]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [sym e k x]
    ring
  unfold pairEnergy
  rw [show ∀ a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) by intros;ring,field,← mul_sub,
    ← Finset.sum_sub_distrib]
  simp only [row,← Finset.mul_sum]
  ring

/-- Bounds the change in the interacting gap for a flip of x, uniformly over
the occupations of all the other orbitals. -/
def gapGuard {n : ℕ} (J Δ : ℝ) (ω : Disorder) (x : Fin (n+1)) :=
  2*(2*siteLeak J ω x+2*|J|)+2*|Δ| * hartreeGuard J ω x

private theorem single_gap_drift (J Δ : ℝ) (ω : Disorder) (bounded : ∀ k,|ω k|≤1)
    (s t : Config (n+1)) (x : Fin (n+1)) (same : ∀ k,k≠x → s k=t k) :
    |(orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω t)-
      (bareOrbitalEnergy Δ ω s-bareOrbitalEnergy Δ ω t)| ≤ gapGuard J Δ ω x := by
  let V := freeRows J ω (n+1)
  let W (e : Fin n) := bondWeight (V.col e.castSucc) (V.col e.succ)
  let B (e : Fin n) := barePair e.castSucc e.succ
  let z := spinSign (s x)-spinSign (t x)
  let q (k : Fin (n+1)) := spinSign (s k)+spinSign (t k)
  have qq k : |q k| ≤ 2 := (abs_add_le ..).trans (by norm_num [sign_abs])
  have zz : |z| ≤ 2 := (abs_sub ..).trans (by norm_num [sign_abs])
  have hrow : |∑ e,∑ k,(W e x k-B e x k)*q k| ≤ 2*hartreeGuard J ω x := by
    calc
      _ ≤ ∑ e : Fin n,∑ k, 2*|W e x k-B e x k| := by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun e _ => ?_)
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul,mul_comm 2]
        exact mul_le_mul_of_nonneg_left (qq k) (abs_nonneg _)
      _ ≤ _ := by simp only [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (physical_hartree_guard J ω x) (by norm_num)
  rw [orbitalEnergyAt_eq,orbitalEnergyAt_eq,bareOrbitalEnergy,bareOrbitalEnergy,
    single_gap _ W (fun _ a b => bondWeight_symm _ _ a b) Δ s t x same,
    single_gap _ B (fun _ a b => barePair_symm _ _ a b) Δ s t x same]
  change |z*(_+Δ/2*∑ e,∑ k,W e x k*q k)-z*(_+Δ/2*∑ e,∑ k,B e x k*q k)| ≤ _
  rw [← mul_sub,show ∀ a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) by intros;ring,← mul_sub]
  simp only [← Finset.sum_sub_distrib,← sub_mul]
  rw [abs_mul]
  refine (mul_le_mul zz (abs_add_le ..) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left hrow (show 0≤|Δ|/2 by positivity)
  unfold gapGuard
  linarith only [field_drift (J := J) bounded x,h]

theorem mask_gap_drift (J Δ : ℝ) (ω : Disorder) (bounded : ∀ k,|ω k|≤1)
    (S : Finset (Fin (n+1))) (s t : Config (n+1)) (same : ∀ k,k∉S → s k=t k) :
    |(orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω t)-
      (bareOrbitalEnergy Δ ω s-bareOrbitalEnergy Δ ω t)| ≤ ∑ x ∈ S,gapGuard J Δ ω x := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have eq : s=t := funext (fun k => same k (by simp))
    simp [eq]
  | @insert x S xs ih =>
    let u := Function.update s x (t x)
    have one := single_gap_drift J Δ ω bounded s u x (fun k ne => (Function.update_of_ne ne ..).symm)
    have rest := ih u (by
      intro k hk
      by_cases eq : k=x
      · subst k; simp [u]
      · rw [show u k=s k from Function.update_of_ne eq ..]
        exact same k (by simp [eq,hk]))
    rw [Finset.sum_insert xs]
    refine (abs_add_le ((orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω u)-
      (bareOrbitalEnergy Δ ω s-bareOrbitalEnergy Δ ω u)) ((orbitalEnergyAt J Δ ω u-orbitalEnergyAt J Δ ω t)-
      (bareOrbitalEnergy Δ ω u-bareOrbitalEnergy Δ ω t))).trans (add_le_add one rest) |> le_trans ?_
    apply le_of_eq; congr 1; ring

end BoundedMBL.FreeRotation
