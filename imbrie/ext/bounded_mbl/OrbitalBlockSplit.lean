import imbrie.ext.bounded_mbl.OrbitalBlockRepair

/-! # Splitting the full orbital Hamiltonian across a spectator collar -/

open MBL Matrix MeasureTheory Anderson MBL.Imbrie MBL.LightCone BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

private theorem mem_ball_dist {x y : Fin L} {r : ℕ} : y∈ball x r ↔ Nat.dist x.val y.val≤r := by
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist]; omega

private theorem sum_radii (x : Fin L) (r : ℕ) :
    ∑ i : Fin L,(3/4:ℝ)^(max r (Nat.dist x.val i.val-2)) ≤ (2*(r:ℝ)+11)*(3/4:ℝ)^r := by
  let q := (3/4:ℝ)
  let d (i : Fin L) := Nat.dist x.val i.val
  let F := Finset.univ.filter (fun i : Fin L => r+2≤d i)
  let N := ball x (r+1)
  have term (i : Fin L) : q^(max r (d i-2)) =
      (if i∈N then q^r else 0)+(if i∈F then q^(d i)/q^2 else 0) := by
    by_cases h : d i≤r+1
    · have ni : i∈N := mem_ball_dist.mpr h
      have fi : i∉F := fun ht => by have := (Finset.mem_filter.mp ht).2; omega
      simp [ni,fi,max_eq_left (show d i-2≤r by omega)]
    · have ni : i∉N := fun ht => h (mem_ball_dist.mp ht)
      have di : r+2≤d i := by omega
      have fi : i∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,di⟩
      simp only [ni,fi,ite_false,ite_true,zero_add,max_eq_right (show r≤d i-2 by omega)]
      apply (eq_div_iff (by norm_num [q])).mpr
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
  change ∑ i,q^(max r (d i-2))≤_
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    ← Finset.sum_div]
  have h := geometric_far (by norm_num : (0:ℝ)≤3/4) (by norm_num) x (r+2)
  change ∑ i∈F,q^(d i)≤2*q^(r+2)*(1-q)⁻¹ at h
  have card : (N.card:ℝ)≤2*(r:ℝ)+3 := by exact_mod_cast (MFI.card_ball_le x (r+1)).trans (by omega)
  calc
    _ ≤ (2*(r:ℝ)+3)*q^r+ (2*q^(r+2)*(1-q)⁻¹)/q^2 :=
      add_le_add (mul_le_mul_of_nonneg_right card (by dsimp [q]; positivity)) (div_le_div_of_nonneg_right h (sq_nonneg _))
    _ = _ := by dsimp [q]; rw [pow_add]; ring

private theorem free_as_sites (J : ℝ) (hJ : J≠0) (ω : Disorder) :
    let V := freeRows J ω (n+1)
    (orbitalStart J 0 ω (n+1)).matrix =
      ∑ i,(diagonalField V J ω i:ℂ) • siteOp i (pauli 2) := by
  intro V
  ext s t
  by_cases st : s=t
  · subst t
    have h := congrArg (fun A : Op (n+1) => A s s)
      (rotated_xxz (U := (orbitalStart J 0 ω (n+1)).frame) (V := V) (rotation_dressing _) J 0 ω)
    change (orbitalStart J 0 ω (n+1)).matrix s s=(_ : Op (n+1)) s s at h
    simp only [Complex.ofReal_zero,zero_smul,dite_eq_ite,ite_self,Finset.sum_const_zero,add_zero,quadratic_diag] at h
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,siteOp_pauli_two,diagonal_apply_eq,diagonalField] using h
  · rw [show (orbitalStart J 0 ω (n+1)).matrix s t=0 from free_diagonal J hJ ω st]
    simp [Matrix.sum_apply,Matrix.smul_apply,siteOp_pauli_two,diagonal_apply_ne _ st]

private theorem bond_approx (J : ℝ) (ω : Disorder) (e : Fin n) (r : ℕ)
    (T : Finset (Fin (n+1))) (left : ball e.castSucc r ⊆ T) (right : ball e.succ r ⊆ T) :
    let Q (i : Fin (n+1)) := orbitalZ ((freeRows J ω (n+1)).col i)
    let B := Q e.castSucc * Q e.succ
    ‖B-localize T B‖ ≤ 2*(‖Q e.castSucc-localize (ball e.castSucc r) (Q e.castSucc)‖+
      ‖Q e.succ-localize (ball e.succ r) (Q e.succ)‖) := by
  intro Q B
  let P (i : Fin (n+1)) := localize (ball i r) (Q i)
  let A := P e.castSucc*P e.succ
  have supp : MFI.SupportedOn T A := fun k hk M =>
    ((MFI.supportedOn_localize _ _).mono left k hk M).mul_right ((MFI.supportedOn_localize _ _).mono right k hk M)
  have fixed := WeakLink.localize_eq_of_commute A T fun k hk M => (supp k hk M).symm
  have qn i : ‖Q i‖≤1 := norm_orbitalZ _ (by change ∑ k,(freeRows J ω (n+1) k i)^2=1; simpa only [← sq,ite_true] using freeRows_columns J ω i i)
  have eq : B-A=(Q e.castSucc-P e.castSucc)*Q e.succ+P e.castSucc*(Q e.succ-P e.succ) := by
    dsimp only [B,A]; noncomm_ring
  have prod : ‖B-A‖≤‖Q e.castSucc-P e.castSucc‖+‖Q e.succ-P e.succ‖ := by
    rw [eq]
    exact (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (qn _)))
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) ((WeakLink.norm_localize_le ..).trans (qn _)))))
  have h := WeakLink.norm_sub_localize_le T (B-A)
  rw [Anderson.localize_sub,fixed,show B-A-(localize T B-A)=B-localize T B by abel] at h
  exact h.trans (mul_le_mul_of_nonneg_left prod (by norm_num))

/-- A Hermitian near term on W and an exterior term supported off S
approximate the full many-body Hamiltonian in operator norm. -/
theorem orbital_block_split (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (S W : Finset (Fin (n+1))) (nonempty : S.Nonempty) (r : ℕ)
    (collar : ∀ x∈S,ball x (2*r+2) ⊆ W) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, ∃ A B : Op (n+1), A.IsHermitian ∧ MFI.SupportedOn W A ∧ MFI.SupportedOn Sᶜ B ∧
        ‖(orbitalStart J Δ ω (n+1)).matrix-(A+B)‖≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ 2048*|Δ| *Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*
        S.card*(2*(r:ℝ)+11)*(3/4:ℝ)^r := by
  classical
  choose center mem closest using fun i : Fin (n+1) => Finset.exists_min_image S (fun x => Nat.dist x.val i.val) nonempty
  let d (i : Fin (n+1)) := Nat.dist (center i).val i.val
  let R (i : Fin (n+1)) := max r (d i-2)
  let near (e : Fin n) := d e.castSucc≤r+1
  let T (e : Fin n) := if near e then W else Sᶜ
  have covers (e : Fin n) {i : Fin (n+1)} (endpoint : i=e.castSucc ∨ i=e.succ) :
      ball i (R e.castSucc) ⊆ T e := by
    intro k hk
    have rad := mem_ball_dist.mp hk
    have step : Nat.dist e.castSucc.val i.val≤1 := by rcases endpoint with rfl|rfl <;> simp [Nat.dist]
    have path := Nat.dist.triangle_inequality e.castSucc.val i.val k.val
    unfold T
    split_ifs with h
    · apply collar (center e.castSucc) (mem _) (mem_ball_dist.mpr ?_)
      have tr := Nat.dist.triangle_inequality (center e.castSucc).val e.castSucc.val k.val
      change d e.castSucc≤r+1 at h
      change Nat.dist (center e.castSucc).val k.val≤d e.castSucc+_ at tr
      dsimp only [R] at rad
      omega
    · apply Finset.mem_compl.mpr
      intro hit
      have bound := closest e.castSucc k hit
      change d e.castSucc≤Nat.dist k.val e.castSucc.val at bound
      rw [Nat.dist_comm] at bound
      change ¬ d e.castSucc≤r+1 at h
      dsimp only [R] at rad
      omega
  choose err me integ occ avg using orbital_occupation_collar_law (n := n) J hJ small
  let g (e : Fin n) (ω : Disorder) := 2*|Δ| *(err e.castSucc (R e.castSucc) ω+err e.succ (R e.castSucc) ω)
  have gi e : Integrable (g e) law := ((integ ..).add (integ ..)).const_mul _
  refine ⟨fun ω => ∑ e,g e ω,Finset.measurable_fun_sum _ (fun e _ => measurable_const.mul ((me ..).add (me ..))),
    integrable_finsetSum _ (fun e _ => gi e),?_,?_⟩
  · intro ω
    let V := freeRows J ω (n+1)
    let U := (orbitalStart J Δ ω (n+1)).frame
    let Z (i : Fin (n+1)) := (diagonalField V J ω i:ℂ) • siteOp i (pauli 2)
    let Q (i : Fin (n+1)) := orbitalZ (V.col i)
    let B (e : Fin n) := Q e.castSucc*Q e.succ
    let C (e : Fin n) := (Δ:ℂ) • localize (T e) (B e)
    have unit : Rotation (U:Op (n+1)) V := rotation_dressing _
    have bh e : (B e).IsHermitian := by
      have eq : inEigenbasis U (zz e.castSucc e.succ)=B e := by
        change (Unitary.conjStarAlgAut ℂ (Op _) U) (_*_)=_
        rw [map_mul,rotate_site_z unit,rotate_site_z unit]
      rw [← eq]; apply isHermitian_inEigenbasis
      apply zz_isHermitian
      intro h; have := congrArg Fin.val h; simp at this
    have ch e : (C e).IsHermitian := isHermitian_real_smul Δ (MBL.IsHermitian.localize (bh e) _)
    have zh i : (Z i).IsHermitian := isHermitian_real_smul _ (isHermitian_siteOp_pauli i 2)
    have zs i (F : Finset (Fin (n+1))) (hi : i∈F) : MFI.SupportedOn F (Z i) := fun k hk P =>
      (show Commute (siteOp k P) (siteOp i (pauli 2)) from Anderson.siteOp_commute (show k≠i from fun h => hk (h.symm ▸ hi)) _ _).smul_right _
    have cs e : MFI.SupportedOn (T e) (C e) := fun k hk P => (MFI.supportedOn_localize _ _ k hk P).smul_right _
    let N := Finset.univ.filter near
    let A := (∑ i∈S,Z i)+∑ e∈N,C e
    let O := (∑ i∈Sᶜ,Z i)+∑ e∈Nᶜ,C e
    refine ⟨A,O,?_,?_,?_,?_⟩
    · apply IsHermitian.add <;> unfold IsHermitian <;> rw [conjTranspose_sum]
      · exact Finset.sum_congr rfl fun i _ => (zh i).eq
      · exact Finset.sum_congr rfl fun e _ => (ch e).eq
    · intro k hk P
      apply Commute.add_right
      · exact Commute.sum_right _ _ _ fun i hi => zs i W (collar i hi (by simp [ball])) k hk P
      · apply Commute.sum_right; intro e he
        exact cs e k (by simpa only [T,ite_eq_left (Finset.mem_filter.mp he).2] using hk) P
    · intro k hk P
      apply Commute.add_right
      · exact Commute.sum_right _ _ _ fun i hi => zs i Sᶜ hi k hk P
      · apply Commute.sum_right; intro e he
        have far : ¬near e := fun h => (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact cs e k (by simpa only [T,ite_eq_right far] using hk) P
    · have eq : A+O=(∑ i,Z i)+∑ e,C e := by
        dsimp only [A,O]
        rw [add_add_add_comm,Finset.sum_add_sum_compl,Finset.sum_add_sum_compl]
      have X := rotated_ising J Δ ω U V unit
      have D := free_as_sites (n := n) J hJ ω
      change inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)=∑ i,Z i at D
      change inEigenbasis U _-inEigenbasis U _=∑ e,(Δ:ℂ) • B e at X
      rw [eq,show (orbitalStart J Δ ω (n+1)).matrix=(∑ i,Z i)+∑ e,(Δ:ℂ) • B e by
        rw [← D,← X]; change inEigenbasis U _=_; abel,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun e _ => ?_)
      change ‖(Δ:ℂ) • B e-(Δ:ℂ) • localize (T e) (B e)‖≤_
      rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      have b := bond_approx J ω e _ _ (covers e (Or.inl rfl)) (covers e (Or.inr rfl))
      have h := b.trans (mul_le_mul_of_nonneg_left (add_le_add (occ _ _ ω) (occ _ _ ω)) (by norm_num))
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg Δ)).trans_eq (by dsimp [g]; ring)
  · let K := Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)
    let q := (3/4:ℝ)
    have budget : ∑ e : Fin n,q^(R e.castSucc)≤S.card*((2*(r:ℝ)+11)*q^r) := by
      have cnt : ∑ e : Fin n,q^(R e.castSucc) ≤ ∑ i,q^(R i) := by
        rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (by dsimp [q]; positivity)
      refine cnt.trans ((Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (s := S) (f := fun x : Fin (n+1) => q^max r (Nat.dist x.val i.val-2)) (fun _ _ => by dsimp [q]; positivity) (mem i)).trans ?_)
      rw [Finset.sum_comm]
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun x _ => sum_radii x r)
    rw [integral_finsetSum _ (fun e _ => gi e)]
    have one (e : Fin n) : (∫ ω,g e ω ∂law)≤(2048*|Δ| *K)*q^(R e.castSucc) := by
      dsimp only [g]
      rw [integral_const_mul,integral_add (integ ..) (integ ..)]
      have h := mul_le_mul_of_nonneg_left (add_le_add (avg e.castSucc (R e.castSucc)) (avg e.succ (R e.castSucc))) (show 0≤2*|Δ| by positivity)
      exact h.trans_eq (by dsimp [K,q]; ring)
    refine (Finset.sum_le_sum (s := Finset.univ) (fun e _ => one e)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left budget (by dsimp [K]; positivity)).trans_eq (by dsimp [K,q]; ring)

end BoundedMBL.FreeRotation
