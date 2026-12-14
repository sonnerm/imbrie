import imbrie.ext.bounded_mbl.OneSpinMatching

/-! # The Jacobi matrix of the one-down-spin sector of the physical XXZ box -/
open MBL Matrix
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

theorem oneDown_injective : Function.Injective (oneDown (L := L)) := by
  intro i j eq
  by_contra ne
  have := congrFun eq i
  simp [oneDown,ne] at this

theorem hop_oneDown (a b : Fin L) (ab : a ≠ b) (x y : Fin L) :
    hop a b (oneDown x) (oneDown y) =
      (if x=a ∧ y=b then 2 else 0)+(if x=b ∧ y=a then 2 else 0) := by
  classical
  have fwd (a b : Fin L) (ab : a≠b) : hop a b (oneDown a) (oneDown b)=2 := by
    have out : ∀ k, k≠a → k≠b → oneDown a k=oneDown b k := by
      intro k ka kb; simp [oneDown,ka,kb]
    simp only [hop,Matrix.add_apply,Anderson.siteOp_mul_siteOp_apply ab,ite_eq_left out]
    norm_num [oneDown,ab,ab.symm,pauli]
  by_cases f : x=a ∧ y=b
  · obtain ⟨rfl,rfl⟩ := f
    simp [fwd,ab]
  by_cases r : x=b ∧ y=a
  · have eq : hop a b=hop b a := by unfold hop; rw [Anderson.siteOp_commute ab (pauli 0) _,Anderson.siteOp_commute ab (pauli 1) _]
    rw [r.1,r.2,eq,fwd b a ab.symm]; simp [ab.symm]
  simp only [ite_eq_right f,ite_eq_right r,add_zero]
  by_contra nz
  obtain ⟨flip,swap⟩ := hop_labels a b ab _ _ nz
  have ends : x=a ∨ x=b := by
    by_contra! out
    simp [oneDown,out.1.symm,out.2.symm] at flip
  rcases ends with rfl|rfl
  · have h := congrFun swap b
    have neq : b≠y := fun eq => f ⟨rfl,eq.symm⟩
    simp [oneDown,neq] at h
  · have h := congrFun swap a
    have neq : a≠y := fun eq => r ⟨rfl,eq.symm⟩
    simp [oneDown,neq] at h

/-- Coordination number in the open box. -/
def spinDegree (L n : ℕ) : ℝ := (if 0<n then 1 else 0)+(if n+1<L then 1 else 0)

theorem spinDegree_abs_le (L n : ℕ) : |spinDegree L n| ≤ 2 := by
  unfold spinDegree; split_ifs <;> norm_num

def spinBackground (Δ : ℝ) (ω : Disorder) (o L : ℕ) : ℝ :=
  ∑ k : Fin L,(ω (o+k.val)+if k.val+1<L then Δ else 0)

def spinPotential (J Δ : ℝ) (ω : Disorder) (o L n : ℕ) : ℝ :=
  -J⁻¹*ω (o+n) + (-J⁻¹*Δ)*spinDegree L n

private theorem bonds_at (x : Fin L) (w : ℕ → ℂ) :
    (∑ k : Fin L, if k.val+1<L ∧ x.val=k.val+1 then w k.val else 0) =
      if 0<x.val then w (x.val-1) else 0 := by
  by_cases h : 0<x.val
  · let k : Fin L := ⟨x.val-1,by have := x.isLt; omega⟩
    rw [Finset.sum_eq_single k,ite_eq_left h,ite_eq_left]
    · exact ⟨by have := x.isLt; dsimp [k]; omega,by dsimp [k]; omega⟩
    · intro j _ ne; apply ite_eq_right; rintro ⟨_,eq⟩; apply ne; apply Fin.ext; dsimp [k]; omega
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _; apply ite_eq_right; omega

private theorem left_bond (x : Fin L) (w : ℕ → ℂ) :
    (∑ k : Fin L, if k.val+1<L ∧ x.val=k.val then w k.val else 0) =
      if x.val+1<L then w x.val else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ ne; apply ite_eq_right; rintro ⟨_,eq⟩; exact ne (Fin.ext eq.symm)
  · simp

/-- Exact entries, including the field and interaction shifts at chain ends. -/
theorem oneDown_matrix (J Δ : ℝ) (hJ : J≠0) (ω : Disorder) (o : ℕ) (x y : Fin L) :
    boxHam J Δ ω o L (oneDown x) (oneDown y) =
      (2*J:ℂ)*(Anderson.oneParticle (fun i : Fin L => spinPotential J Δ ω o L i.val) x y:ℂ) +
        (if x=y then (spinBackground Δ ω o L:ℂ) else 0) := by
  have hn (k : Fin L) (hk : k.val+1<L) : k ≠ (⟨k.val+1,hk⟩ : Fin L) := by
    intro eq; have := congrArg Fin.val eq; simp at this
  have z (x k : Fin L) : Anderson.zsign (oneDown x k) = if x.val=k.val then (-1:ℂ) else 1 := by
    by_cases eq : x=k
    · subst k; simp [oneDown,Anderson.zsign]
    · simp [oneDown,Anderson.zsign,Ne.symm eq,Fin.val_ne_of_ne eq]
  have hd (i j : Fin L) : zz i j = diagonal (fun s : Config L => Anderson.zsign (s i)*Anderson.zsign (s j)) := by
    rw [zz,Anderson.siteOp_pauli_two,Anderson.siteOp_pauli_two,diagonal_mul_diagonal]
  by_cases eq : x=y
  · subst y
    simp only [boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have term (k : Fin L) :
        (ω (o+k.val):ℂ)*siteOp k (pauli 2) (oneDown x) (oneDown x) +
          (if hk : k.val+1<L then (J:ℂ) • hop k ⟨k.val+1,hk⟩ + (Δ:ℂ) • zz k ⟨k.val+1,hk⟩ else 0) (oneDown x) (oneDown x) =
        ((ω (o+k.val):ℂ)+if k.val+1<L then (Δ:ℂ) else 0) -
          (if k=x then 2*(ω (o+k.val):ℂ) else 0) -
          (if k.val+1<L ∧ x.val=k.val then 2*(Δ:ℂ) else 0) -
          (if k.val+1<L ∧ x.val=k.val+1 then 2*(Δ:ℂ) else 0) := by
      rw [Anderson.siteOp_pauli_two,diagonal_apply_eq,z]
      by_cases hk : k.val+1<L
      · simp only [hk,↓reduceDIte,↓reduceIte,true_and,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          hop_oneDown _ _ (hn k hk),hd,diagonal_apply_eq,z,Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring
      · simp only [hk,↓reduceDIte,↓reduceIte,false_and,Matrix.zero_apply,Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [term]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,left_bond x (fun _ => 2*(Δ:ℂ)),bonds_at x (fun _ => 2*(Δ:ℂ))]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Anderson.oneParticle,Matrix.of_apply,spinPotential,spinDegree,
      spinBackground,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv]
    simp only [apply_ite Complex.ofReal,Complex.ofReal_zero]
    push_cast
    have hj : (J:ℂ)≠0 := by exact_mod_cast hJ
    split_ifs <;> field_simp [hj] <;> ring
  · have diff := oneDown_injective.ne eq
    simp only [boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Anderson.siteOp_pauli_two,diagonal_apply_ne _ diff,mul_zero,zero_add,ite_eq_right eq,add_zero,
      Anderson.oneParticle,Matrix.of_apply]
    have term (k : Fin L) :
        (if hk : k.val+1<L then (J:ℂ) • hop k ⟨k.val+1,hk⟩ + (Δ:ℂ) • zz k ⟨k.val+1,hk⟩ else 0) (oneDown x) (oneDown y) =
          (if k.val+1<L ∧ x.val=k.val then (if y.val=k.val+1 then 2*(J:ℂ) else 0) else 0)+
          (if k.val+1<L ∧ x.val=k.val+1 then (if y.val=k.val then 2*(J:ℂ) else 0) else 0) := by
      by_cases hk : k.val+1<L
      · simp only [hk,↓reduceDIte,true_and,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hop_oneDown _ _ (hn k hk),
          hd,diagonal_apply_ne _ diff,mul_zero,add_zero,Fin.ext_iff]
        split_ifs <;> first | (exfalso; omega) | ring
      · simp [hk]
    simp_rw [term]
    rw [Finset.sum_add_distrib,left_bond x (fun k => if y.val=k+1 then 2*(J:ℂ) else 0),bonds_at x (fun k => if y.val=k then 2*(J:ℂ) else 0)]
    rcases lt_or_gt_of_ne eq with lt|gt
    · have dist := Nat.dist_eq_sub_of_le (show x.val ≤ y.val from lt.le)
      have hx : x.val+1<L := by have := y.isLt; change x.val < y.val at lt; omega
      rw [ite_eq_left hx,dist]
      change x.val < y.val at lt
      split_ifs <;> push_cast <;> first | solve | ring | exact False.elim (by omega)
    · have dist := Nat.dist_eq_sub_of_le_right (show y.val ≤ x.val from gt.le)
      have hx : 0<x.val := by change y.val < x.val at gt; omega
      rw [ite_eq_left hx,dist]
      change y.val < x.val at gt
      split_ifs <;> push_cast <;> first | solve | ring | exact False.elim (by omega)

private theorem sum_oneDown {A : Type*} [AddCommMonoid A] (F : Config L → A)
    (off : ∀ s, s ∉ Set.range (oneDown (L := L)) → F s=0) :
    ∑ s,F s = ∑ i : Fin L,F (oneDown i) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := oneDown) (f := F) oneDown_injective.injOn]
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro s _ absent
  exact off s (fun ⟨i,eq⟩ => absent (eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Each orbital lifts to a normalized exact spin eigenstate. At a chosen
site its squared overlap is the orbital weight, and its charge moment is
four times the remaining mass. -/
theorem oneDown_orbital (J Δ : ℝ) (hJ : J≠0) (ω : Disorder) (o : ℕ) (i k : Fin L) :
    let v := fun x : Fin L => spinPotential J Δ ω o L x.val
    let w := (Anderson.weightsOfBasis (Anderson.eigenbasis v)).weight k i
    ∃ E ψ, MatchedState (boxHam J Δ ω o L) {i} (oneDown i) w (4*(1-w)) E ψ := by
  classical
  intro v w
  let U := Anderson.eigenbasis v
  let eigval := (Anderson.oneParticle_isHermitian v).eigenvalues k
  let H := boxHam J Δ ω o L
  let ψ (s : Config L) : ℂ := ∑ x : Fin L, if oneDown x=s then (U.val x k:ℂ) else 0
  have atSite x : ψ (oneDown x)=(U.val x k:ℂ) := by simp [ψ,oneDown_injective.eq_iff]
  have off (s) (h : s∉Set.range (oneDown (L := L))) : ψ s=0 :=
    Finset.sum_eq_zero fun x _ => ite_eq_right (fun eq => h ⟨x,eq⟩)
  have q (x : Fin L) : blockCharge Finset.univ (oneDown x)=blockCharge Finset.univ (oneDown i) := by
    simp only [blockCharge_eq_count,oneDown_down_sites,Finset.card_singleton]
  have row (s : Config L) : (H *ᵥ ψ) s=∑ x : Fin L,H s (oneDown x)*(U.val x k:ℂ) := by
    change ∑ t,H s t*ψ t=_
    rw [sum_oneDown _ (fun t ht => by simp [off t ht])]
    simp only [atSite]
  have nrm (x : Fin L) : ‖ψ (oneDown x)‖^2=(U.val x k)^2 := by rw [atSite,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have mass : ∑ x : Fin L,(U.val x k)^2=1 := (Anderson.weightsOfBasis U).row k
  refine ⟨2*J*eigval+spinBackground Δ ω o L,ψ,?_,?_,?_,?_,?_⟩
  · funext s
    rw [row,Pi.smul_apply,smul_eq_mul]
    by_cases inside : s∈Set.range (oneDown (L := L))
    · obtain ⟨x,rfl⟩ := inside
      have eig := congrFun ((Anderson.oneParticle_isHermitian v).mulVec_eigenvectorBasis k) x
      change ∑ y, Anderson.oneParticle v x y * U.val y k = eigval*U.val x k at eig
      have ec := congrArg ((↑) : ℝ → ℂ) eig
      push_cast at ec
      simp only [H,oneDown_matrix J Δ hJ,add_mul,Finset.sum_add_distrib,atSite]
      change (∑ y,2*(J:ℂ)*(Anderson.oneParticle v x y:ℂ)*(U.val y k:ℂ)) +
        (∑ y,(if x=y then (spinBackground Δ ω o L:ℂ) else 0)*(U.val y k:ℂ)) = _
      simp only [mul_assoc,← Finset.mul_sum,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      push_cast
      linear_combination 2*(J:ℂ)*ec
    · rw [off s inside,mul_zero]
      apply Finset.sum_eq_zero
      intro x _
      have diff : blockCharge Finset.univ s≠blockCharge Finset.univ (oneDown x) := by
        intro eq
        have mem : s ∈ otherStates (oneDown x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,fun e => inside ⟨x,e.symm⟩⟩
        obtain ⟨j,_,e⟩ := eq_oneDown_of_mem_otherStates x s mem
        exact inside ⟨j,e.symm⟩
      have ent := congrFun (congrFun (chargePinch_univ J Δ ω o L) s) (oneDown x)
      have zero : H s (oneDown x)=0 := by simpa only [chargePinch,Matrix.of_apply,ite_eq_right diff] using ent.symm
      rw [zero,zero_mul]
  · intro s ne; exact off s (fun ⟨x,eq⟩ => ne (eq ▸ q x))
  · rw [sum_oneDown _ (fun s hs => by simp [off s hs])]; simpa only [nrm] using mass
  · exact (nrm i).ge
  · rw [sum_oneDown _ (fun s hs => by simp [off s hs])]
    have charge x : (blockCharge {i} (oneDown x)-blockCharge {i} (oneDown i))^2 =
        if x=i then 0 else 4 := by
      by_cases eq : x=i
      · simp [eq]
      · norm_num [blockCharge,Anderson.zsign,oneDown,eq,Ne.symm eq]
    simp only [nrm,charge,mul_ite,mul_zero]
    have decomp x : (if x=i then 0 else (U.val x k)^2*4)=
        (U.val x k)^2*4 - (if x=i then (U.val x k)^2*4 else 0) := by split_ifs <;> ring
    simp only [decomp,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change _ ≤ 4*(1-(U.val i k)^2)
    linarith

end BoundedMBL
