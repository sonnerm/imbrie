import imbrie.ext.bounded_mbl.OrbitalModes

/-! # Leakage of an orbital through a nonresonant stretch in the free chain -/

open Matrix MBL Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

theorem chainMatrix_apply (J : ℝ) (ω : Disorder) (x y : Fin L) :
    chainMatrix J ω L x y = (if x=y then ω x.val else 0) +
      (if x.val+1=y.val then -J else 0) + (if y.val+1=x.val then -J else 0) := by
  have bond (z : Fin L) :
      (if h : z.val+1<L then
        Matrix.single z (⟨z.val+1,h⟩ : Fin L) (-J) + Matrix.single (⟨z.val+1,h⟩ : Fin L) z (-J)
        else 0) x y =
      (if z=x then if z.val+1=y.val then -J else 0 else 0) +
      (if z=y then if z.val+1=x.val then -J else 0 else 0) := by
    by_cases h : z.val+1<L
    · simp [h,Matrix.single,Fin.ext_iff,ite_and,and_comm]
    · have hy : z.val+1≠y.val := by have := y.isLt; omega
      have hx : z.val+1≠x.val := by have := x.isLt; omega
      simp [h,hx,hy]
  simp only [chainMatrix,Matrix.sum_apply,Matrix.add_apply,bond,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Matrix.single,ite_and,add_assoc]

theorem chainMatrix_symmetric (J : ℝ) (ω : Disorder) (L : ℕ) :
    (chainMatrix J ω L)ᵀ = chainMatrix J ω L := by
  ext x y
  simp only [Matrix.transpose_apply,chainMatrix_apply]
  by_cases h : x=y
  · subst y; rfl
  · simp [h,Ne.symm h,add_comm]

/-- Extension by zero past the right end of a finite orbital. -/
def extendOrbital {N : ℕ} (f : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j<N then f ⟨j,h⟩ else 0

theorem chainMatrix_action (J : ℝ) (ω : Disorder) (f : Fin L → ℝ) (x : Fin L) :
    (chainMatrix J ω L *ᵥ f) x = ω x.val*f x - J*(extendOrbital f (x.val+1) +
      if 0<x.val then extendOrbital f (x.val-1) else 0) := by
  have right : (∑ y : Fin L, if x.val+1=y.val then -J*f y else 0) = -J*extendOrbital f (x.val+1) := by
    by_cases h : x.val+1<L
    · have eq (y : Fin L) : x.val+1=y.val ↔ y=⟨x.val+1,h⟩ := by rw [Fin.ext_iff]; exact Eq.comm
      simp [eq,extendOrbital,h]
    · have eq (y : Fin L) : x.val+1≠y.val := by have := y.isLt; omega
      simp [eq,extendOrbital,h]
  have left : (∑ y : Fin L, if y.val+1=x.val then -J*f y else 0) =
      -J*(if 0<x.val then extendOrbital f (x.val-1) else 0) := by
    by_cases h : 0<x.val
    · have inside : x.val-1<L := by have := x.isLt; omega
      have eq (y : Fin L) : y.val+1=x.val ↔ y=⟨x.val-1,inside⟩ := by rw [Fin.ext_iff]; dsimp; omega
      simp [eq,extendOrbital,h,inside]
    · have eq (y : Fin L) : y.val+1≠x.val := by omega
      simp [eq,h]
  simp only [Matrix.mulVec,dotProduct,chainMatrix_apply,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,right,left]
  ring

/-- A normalized Dirichlet eigenvector has exponentially small amplitude
at its right endpoint if the last m site fields stay g away from its energy.
The ratio 2|J|/g does not depend on m or the volume. -/
theorem endpoint_decay {N m : ℕ} {J E g : ℝ} (ω : Disorder) (hg : 0<g)
    (f : Fin N → ℝ) (unit : ∑ x, (f x)^2=1)
    (eigen : chainMatrix J ω N *ᵥ f = E • f)
    (clean : ∀ x : Fin N, N ≤ x.val+m → g ≤ |ω x.val-E|) (x : Fin N) (last : x.val+1=N) :
    |f x| ≤ (2*|J|/g)^m := by
  let q := 2*|J|/g
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have bound (k : ℕ) : ∀ j : ℕ, N+k ≤ j+m+1 → |extendOrbital f j| ≤ q^k := by
    induction k with
    | zero =>
      intro j _
      by_cases h : j<N
      · have term := Finset.single_le_sum (f := fun z : Fin N => (f z)^2)
          (fun z _ => sq_nonneg _) (Finset.mem_univ (⟨j,h⟩ : Fin N))
        rw [unit] at term
        simpa [extendOrbital,h] using (show |f ⟨j,h⟩| ≤ 1 by nlinarith [sq_abs (f ⟨j,h⟩)])
      · simp [extendOrbital,h]
    | succ k ih =>
      intro j hj
      by_cases inside : j<N
      · let z : Fin N := ⟨j,inside⟩
        have eq := congrFun eigen z
        rw [chainMatrix_action] at eq
        change ω j*f z-J*(extendOrbital f (j+1)+(if 0<j then extendOrbital f (j-1) else 0))=E*f z at eq
        let l := if 0<j then extendOrbital f (j-1) else 0
        have neighbor : |l| ≤ q^k := by
          dsimp [l]; split_ifs with hj0
          · exact ih _ (by omega)
          · simpa only [abs_zero] using pow_nonneg q0 k
        have eq' : (ω j-E)*f z = J*(extendOrbital f (j+1)+l) := by dsimp [l]; linarith only [eq]
        have mass : g*|f z| ≤ |J| * (2*q^k) := calc
          _ ≤ |ω j-E| * |f z| := mul_le_mul_of_nonneg_right (clean z (by dsimp [z]; omega)) (abs_nonneg _)
          _ = |J| * |extendOrbital f (j+1)+l| := by rw [← abs_mul,eq',abs_mul]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg J)
            exact (abs_add_le ..).trans ((add_le_add (ih (j+1) (by omega)) neighbor).trans_eq (two_mul _).symm)
        simp only [extendOrbital,inside,↓reduceDIte,pow_succ,q]
        change |f z| ≤ (2*|J|/g)^k*(2*|J|/g)
        rw [← mul_div_assoc,le_div_iff₀ hg]
        dsimp only [q] at mass
        linarith only [mass]
      · simp only [extendOrbital,inside,↓reduceDIte,abs_zero]
        positivity
  simpa [extendOrbital,x.isLt,q] using bound m x.val (by omega)

/-- Extending a Dirichlet eigenvector of a prefix by zero produces a
single residual at the first site beyond the cut. -/
theorem prefix_residual {N L : ℕ} {J E : ℝ} (ω : Disorder) (hNL : N<L)
    (f : Fin N → ℝ) (eigen : chainMatrix J ω N *ᵥ f = E • f)
    (last : Fin N) (hLast : last.val+1=N) (i : Fin L) :
    (chainMatrix J ω L *ᵥ (fun j : Fin L => extendOrbital f j.val)) i -
      E*extendOrbital f i.val = if i.val=N then -J*f last else 0 := by
  have nested (k : ℕ) : extendOrbital (fun j : Fin L => extendOrbital f j.val) k = extendOrbital f k := by
    unfold extendOrbital
    by_cases hk : k<L <;> simp [hk]
    intro hn
    omega
  rw [chainMatrix_action,nested,nested]
  by_cases inside : i.val<N
  · let z : Fin N := ⟨i.val,inside⟩
    have eq := congrFun eigen z
    rw [chainMatrix_action] at eq
    change ω i.val*f z - J*(extendOrbital f (i.val+1) +
      (if 0 < i.val then extendOrbital f (i.val-1) else 0)) = E*f z at eq
    rw [ite_eq_right (Nat.ne_of_lt inside)]
    change _ - E*extendOrbital f i.val = 0
    simpa only [extendOrbital,inside,↓reduceDIte,sub_eq_zero] using eq
  · have after : ¬i.val+1<N := by omega
    by_cases boundary : i.val=N
    · have pos : 0 < N := by omega
      simp [extendOrbital,boundary,pos,show N-1=last.val by omega,last.isLt]
    · have back : ¬i.val-1<N := by omega
      simp [extendOrbital,inside,after,back,boundary]

theorem prefix_unit {N L : ℕ} (h : N ≤ L) (f : Fin N → ℝ) (unit : ∑ x, (f x)^2=1) :
    ∑ i : Fin L, (extendOrbital f i.val)^2 = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simpa [extendOrbital] using unit

/-- At every stretch length m, a Dirichlet orbital with a g-detuned
right collar gives a spin observable of the full physical free chain with
error of order |J|^(m+1). -/
theorem free_stretch_spin_error {N L m : ℕ} {J E g : ℝ} (ω : Disorder) (hNL : N<L)
    (hg : 0<g) (f : Fin N → ℝ) (unit : ∑ x, (f x)^2=1)
    (eigen : chainMatrix J ω N *ᵥ f = E • f)
    (clean : ∀ x : Fin N, N ≤ x.val+m → g ≤ |ω x.val-E|)
    (last : Fin N) (hLast : last.val+1=N) :
    ‖Anderson.comm (BoundedMBL.hamiltonian J 0 L ω)
      (orbitalZ (fun i : Fin L => extendOrbital f i.val))‖ ≤ 4*|J| * (2*|J|/g)^m := by
  let v (i : Fin L) := extendOrbital f i.val
  have hr (i : Fin L) := prefix_residual ω hNL f eigen last hLast i
  have sumSq : ∑ i : Fin L, ((chainMatrix J ω L *ᵥ v) i-E*v i)^2 = (-J*f last)^2 := by
    have eq (i : Fin L) : i.val=N ↔ i=⟨N,hNL⟩ := by rw [Fin.ext_iff]
    simp only [v,hr,eq,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← quadratic_chainMatrix]
  have err := orbital_error (chainMatrix J ω L) (chainMatrix_symmetric ..) v (prefix_unit hNL.le f unit) E
  rw [sumSq,Real.sqrt_sq_eq_abs,abs_mul,abs_neg] at err
  rw [← mul_assoc] at err
  exact err.trans (mul_le_mul_of_nonneg_left (endpoint_decay ω hg f unit eigen clean last hLast) (by positivity))

end BoundedMBL.FreeRotation
