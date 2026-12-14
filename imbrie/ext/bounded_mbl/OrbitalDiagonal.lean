import imbrie.ext.bounded_mbl.OrbitalFrame

/-! # Spectator dependence of the Ising energy after an orbital rotation -/

open Matrix MBL Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

private theorem site_comm_majorana {a : Fin 3} (ha : a≠2) (x k : Fin L) :
    siteOp k (pauli 2)*majorana a x =
      (if x=k then (-1:ℂ) else 1) • (majorana a x * siteOp k (pauli 2)) := by
  by_cases same : x=k
  · subst k
    have anti : pauli 2 * pauli a = -(pauli a * pauli 2) := by
      ext j l; fin_cases a <;> fin_cases j <;> fin_cases l <;> simp_all [pauli,Matrix.mul_apply,Fin.sum_univ_two]
    have move : Commute (siteOp x (pauli 2)) (jw x.val) := (jw_commute_siteOp le_rfl _).symm
    simp only [ite_true,neg_smul,one_smul,majorana,← mul_assoc]
    rw [move.eq,mul_assoc,mul_assoc,MFI.siteOp_mul_siteOp,MFI.siteOp_mul_siteOp,anti]
    rw [← neg_one_smul ℂ (pauli a * pauli 2),siteOp_smul,mul_smul_comm,neg_one_smul]
  · have strings : Commute (siteOp k (pauli 2)) (jw x.val) := by
      rw [siteOp_pauli_two,jw]; exact Matrix.commute_diagonal _ _
    simpa only [ite_eq_right same,one_smul,majorana] using (strings.mul_right
      (show Commute (siteOp k (pauli 2)) (siteOp x (pauli a)) from siteOp_commute (Ne.symm same) _ _)).eq

private theorem odd_diag {M : Op L} (k : Fin L)
    (odd : siteOp k (pauli 2)*M = -(M*siteOp k (pauli 2))) (s : Config L) : M s s=0 := by
  have h := congrArg (fun A : Op L => A s s) odd
  simp only [siteOp_pauli_two,diagonal_mul,mul_diagonal,Matrix.neg_apply] at h
  have nz : zsign (s k) ≠ 0 := by unfold zsign; split_ifs <;> norm_num
  exact (mul_eq_zero.mp (show zsign (s k)*M s s=0 by linear_combination (norm := ring_nf) h/2)).resolve_left nz

private theorem distinct_diag (a b : Fin 3) (ha : a≠2) (hb : b≠2) {x y : Fin L} (ne : x≠y) (s : Config L) :
    (majorana a x * majorana b y) s s=0 := by
  apply odd_diag x
  rw [← mul_assoc,site_comm_majorana ha x x,ite_eq_left rfl,neg_one_smul,neg_mul,
    mul_assoc,site_comm_majorana hb y x,ite_eq_right (Ne.symm ne),one_smul,mul_assoc]

private def word (x y u v : Fin L) : Op L :=
  majorana 0 x * majorana 0 y * majorana 1 u * majorana 1 v

private theorem word_odd (x y u v k : Fin L)
    (parity : (if x=k then (-1:ℂ) else 1)*(if y=k then (-1:ℂ) else 1)*
      (if u=k then (-1:ℂ) else 1)*(if v=k then (-1:ℂ) else 1) = -1) (s : Config L) :
    word x y u v s s=0 := by
  let Z := siteOp k (pauli 2)
  apply odd_diag k
  change Z*word x y u v = _
  unfold word Z
  simp only [← mul_assoc (siteOp k (pauli 2)),site_comm_majorana (by decide : (0:Fin 3)≠2),
    site_comm_majorana (by decide : (1:Fin 3)≠2),smul_mul_assoc,mul_assoc, mul_smul_comm,smul_smul]
  -- Move the on-site Z through the four factors in their written order.
  simp only [← mul_assoc,parity,neg_one_smul]

private theorem paired_eq (x y : Fin L) : word x y x y = siteOp x (pauli 2)*siteOp y (pauli 2) := by
  have ac := majorana_anticomm (by decide : (0:Fin 3)≠2) (by decide : (1:Fin 3)≠2) y x (Or.inl (by decide))
  rw [word,siteOp_pauli_two_eq,siteOp_pauli_two_eq,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp only [neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  rw [mul_assoc (majorana 0 x) (majorana 0 y),ac,mul_neg,neg_mul]
  simp only [mul_assoc]

private theorem word_diag (x y u v : Fin L) (s : Config L) :
    word x y u v s s =
      if x=y then (if u=v then 1 else 0)
      else (if x=u ∧ y=v then zsign (s x)*zsign (s y) else 0) -
           (if x=v ∧ y=u then zsign (s x)*zsign (s y) else 0) := by
  by_cases xy : x=y
  · subst y
    simp only [ite_true,word,majorana_mul_self,one_mul]
    by_cases uv : u=v
    · subst v; simp [majorana_mul_self]
    · simp [uv,distinct_diag 1 1 (by decide) (by decide) uv]
  rw [ite_eq_right xy]
  have pairDiag (x y : Fin L) : word x y x y s s=zsign (s x)*zsign (s y) := by
    simp [paired_eq,siteOp_pauli_two]
  by_cases direct : x=u ∧ y=v
  · obtain ⟨rfl,rfl⟩ := direct
    simp [xy,pairDiag]
  by_cases rev : x=v ∧ y=u
  · obtain ⟨hv,hu⟩ := rev
    subst v; subst u
    have ac := majorana_anticomm (by decide : (1:Fin 3)≠2) (by decide : (1:Fin 3)≠2) y x (Or.inr (Ne.symm xy))
    have swap : word x y y x = -word x y x y := by
      unfold word
      rw [mul_assoc _ (majorana 1 y),ac,mul_neg,← mul_assoc]
    simp [swap,pairDiag,xy]
  rw [ite_eq_right direct,ite_eq_right rev,sub_zero]
  by_cases hu : x=u ∨ x=v
  · have yu : y≠u := by rcases hu with h|h <;> grind
    have yv : y≠v := by rcases hu with h|h <;> grind
    apply word_odd x y u v y _ s
    simp [xy,Ne.symm yu,Ne.symm yv]
  · apply word_odd x y u v x _ s
    obtain ⟨xu,xv⟩ := not_or.mp hu
    simp [Ne.symm xy,Ne.symm xu,Ne.symm xv]

private theorem orbital_product (f g : Fin L → ℝ) :
    orbitalZ f * orbitalZ g = ∑ x, ∑ y, ∑ u, ∑ v,
      (((f x*g y)*(f u*g v):ℝ):ℂ) • word x y u v := by
  have ac : mode 1 f * mode 0 g = -(mode 0 g * mode 1 f) := by
    change mode 1 f * (∑ x, (g x:ℂ) • majorana 0 x) = -((∑ x, (g x:ℂ) • majorana 0 x)*mode 1 f)
    simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h := mode_anticomm 1 0 (by decide) (by decide) f x
    rw [ite_eq_right (by decide : (1:Fin 3) ≠ 0)] at h
    rw [eq_neg_of_add_eq_zero_left h,smul_neg]
  have prod : orbitalZ f * orbitalZ g = mode 0 f * mode 0 g * mode 1 f * mode 1 g := by
    rw [orbitalZ,orbitalZ,smul_mul_assoc,mul_smul_comm,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,
      ← mul_assoc _ _ (mode 1 g),mul_assoc (mode 0 f), ac,mul_neg,neg_mul,neg_neg]
    simp only [mul_assoc]
  rw [prod]
  unfold mode
  have reverseFour (F : Fin L → Fin L → Fin L → Fin L → Op L) :
      (∑ v,∑ u,∑ y,∑ x,F x y u v) = ∑ x,∑ y,∑ u,∑ v,F x y u v := by
    have inside (u v : Fin L) : (∑ y,∑ x,F x y u v) = ∑ x,∑ y,F x y u v := Finset.sum_comm
    simp only [inside]
    conv_lhs => rw [Finset.sum_comm]
    let G (p q : Fin L × Fin L) := F q.1 q.2 p.1 p.2
    simpa only [Fintype.sum_prod_type,G] using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := G))
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,Complex.ofReal_mul,word]
  rw [reverseFour]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ring

/-- Squared two-by-two minor of the two orbital columns. -/
def bondWeight (f g : Fin L → ℝ) (x y : Fin L) : ℝ := (f x*g y-f y*g x)^2

/-- The diagonal Ising energy in an orbital frame is a classical pair
interaction, with nonnegative couplings given by squared orbital minors.
Summing both pair orientations accounts for the factor one half. -/
theorem orbital_product_diag (f g : Fin L → ℝ) (s : Config L) :
    (orbitalZ f * orbitalZ g) s s = ((∑ x, f x*g x : ℝ):ℂ)^2 +
      (1/2:ℂ)*∑ x, ∑ y, (bondWeight f g x y:ℂ)*zsign (s x)*zsign (s y) := by
  let c (x y : Fin L) : ℂ := (f x:ℂ)*(g y:ℂ)
  let z (x : Fin L) := zsign (s x)
  let D := ∑ x, c x x
  let w (x y : Fin L) := c x y*(c x y-c y x)*z x*z y
  have innerSum (x y : Fin L) :
      (∑ u, ∑ v, (c x y*c u v)*word x y u v s s) = (if x=y then c x x*D else 0) + w x y := by
    by_cases xy : x=y
    · subst y; simp [word_diag,w,D,Finset.mul_sum,mul_ite]
    · simp only [word_diag,xy,ite_false,zero_add,mul_sub,Finset.sum_sub_distrib,mul_ite,
        ite_and,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_irrel,Finset.sum_const_zero,
        Finset.mem_univ,ite_true]
      dsimp only [w,z]
      ring
  have diag : (orbitalZ f * orbitalZ g) s s = D^2 + ∑ x, ∑ y, w x y := by
    rw [orbital_product]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    change (∑ x,∑ y,∑ u,∑ v,(c x y*c u v)*word x y u v s s) = _
    simp only [innerSum,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← Finset.sum_mul,pow_two]
  have pairSum (x y : Fin L) :
      w x y+w y x = (bondWeight f g x y:ℂ)*z x*z y := by
    dsimp [w,bondWeight,c]
    push_cast
    ring
  have sym : (∑ x,∑ y,w x y) + (∑ x,∑ y,w x y) =
      ∑ x,∑ y,(bondWeight f g x y:ℂ)*z x*z y := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,pairSum]
  rw [diag]
  have hD : D = ((∑ x, f x*g x : ℝ):ℂ) := by simp [D,c]
  rw [hD]
  change _ + _ = _ + (1/2:ℂ)*∑ x,∑ y,(bondWeight f g x y:ℂ)*z x*z y
  linear_combination sym/2

/-- The total coupling at one orbital generated by a single Ising bond. -/
theorem bondWeight_row (f g : Fin L → ℝ) (hf : ∑ i,(f i)^2=1) (hg : ∑ i,(g i)^2=1)
    (perp : ∑ i,f i*g i=0) (x : Fin L) :
    ∑ y, bondWeight f g x y = (f x)^2+(g x)^2 := by
  have expand (y : Fin L) : bondWeight f g x y = (f x)^2*(g y)^2 +
      (g x)^2*(f y)^2 - (2*f x*g x)*(f y*g y) := by unfold bondWeight; ring
  simp only [expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hf,hg,perp,
    mul_one,mul_zero,sub_zero]

theorem quadratic_diag (K : Matrix (Fin L) (Fin L) ℝ) (s : Config L) :
    quadratic K s s = ∑ x, (K x x:ℂ)*zsign (s x) := by
  have diag (x y : Fin L) : majoranaPair x y s s = if x=y then zsign (s x) else 0 := by
    by_cases eq : x=y
    · subst y
      rw [majoranaPair,← siteOp_pauli_two_eq,siteOp_pauli_two,diagonal_apply_eq,ite_eq_left rfl]
    · simp [majoranaPair,distinct_diag 0 1 (by decide) (by decide) eq,eq]
  simp [quadratic,Matrix.sum_apply,diag]

private theorem orthogonal_columns (T : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L))
    (i j : Fin L) (ne : i≠j) : ∑ x, orbitalColumns T x i * orbitalColumns T x j = 0 := by
  have h := T.inner_map_map (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j (1:ℝ))
  rw [EuclideanSpace.inner_single_left,PiLp.single_apply] at h
  simpa only [orbitalColumns,Matrix.of_apply,PiLp.inner_apply,Real.inner_apply,ite_eq_right ne,map_one,mul_zero] using h

/-- Exact diagonal energy on every spin configuration of the interacting
chain. Each spatial Ising bond contributes a pair interaction in orbital
labels with squared-minor weights. -/
theorem rotated_xxz_diag {U : unitaryGroup (Config L) ℂ}
    (T : EuclideanSpace ℝ (Fin L) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L))
    (rot : Rotation (U:Op L) (orbitalColumns T)) (J Δ : ℝ) (ω : Disorder) (s : Config L) :
    let V := orbitalColumns T
    let K := V*chainMatrix J ω L*Vᵀ
    MBL.Imbrie.inEigenbasis U (BoundedMBL.hamiltonian J Δ L ω) s s =
      (∑ x, (K x x:ℂ)*zsign (s x)) + (Δ:ℂ)/2 *
        ∑ i : Fin L, if h : i.val+1<L then
          ∑ x,∑ y,(bondWeight (V.col i) (V.col ⟨i.val+1,h⟩) x y:ℂ)*zsign (s x)*zsign (s y)
        else 0 := by
  dsimp only
  rw [rotated_xxz rot,Matrix.add_apply,quadratic_diag,Matrix.sum_apply,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · let j : Fin L := ⟨i.val+1,h⟩
    have ne : i≠j := by intro eq; have := congrArg Fin.val eq; dsimp [j] at this; omega
    rw [Matrix.smul_apply,smul_eq_mul,orbital_product_diag]
    have orth : (∑ x, (orbitalColumns T).col i x * (orbitalColumns T).col j x) = 0 :=
      orthogonal_columns T i j ne
    change (Δ:ℂ) * (((∑ x, (orbitalColumns T).col i x * (orbitalColumns T).col j x : ℝ):ℂ)^2 + _) = _
    rw [orth,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
    ring
  · simp

/-- Orbital labels farther than r from a fixed label. -/
def outside (x : Fin L) (r : ℕ) := Finset.univ.filter (fun y : Fin L => r < Nat.dist x.val y.val)

private theorem oriented_tail {n : ℕ} (V : Matrix (Fin L) (Fin L) ℝ)
    (p q : Fin n ↪ Fin L) (adj : ∀ e, Nat.dist (p e).val (q e).val ≤ 1)
    (x : Fin L) (r : ℕ) {ε : ℝ} (he : 0≤ε)
    (row : ∑ i, (V x i)^2 = 1) (col : ∀ i, ∑ y, (V y i)^2 = 1)
    (rowTail : ∑ i ∈ outside x r, (V x i)^2 ≤ ε)
    (colTail : ∀ i, Nat.dist x.val i.val ≤ r+1 → ∑ y ∈ outside i r, (V y i)^2 ≤ ε) :
    ∑ e, (V x (p e))^2 * (∑ y ∈ outside x (2*r+1), (V y (q e))^2) ≤ 2*ε := by
  classical
  have sub (F : Fin L → ℝ) (nn : ∀ i,0≤F i) : ∑ e, F (p e) ≤ ∑ i, F i := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => nn _)
  let a (i : Fin L) := (V x i)^2
  let b (i : Fin L) := if i ∈ outside x r then a i else 0
  have localBound (e : Fin n) :
      a (p e)*(∑ y ∈ outside x (2*r+1), (V y (q e))^2) ≤ ε*a (p e)+b (p e) := by
    by_cases far : p e ∈ outside x r
    · have full := Finset.sum_le_sum_of_subset_of_nonneg (s := outside x (2*r+1)) (Finset.subset_univ _)
          (f := fun y => (V y (q e))^2) (by intros; positivity)
      rw [col] at full
      have ha : 0 ≤ a (p e) := sq_nonneg _
      simp only [b,far,ite_true]
      linarith only [mul_le_of_le_one_right ha full,mul_nonneg he ha]
    · have near : Nat.dist x.val (p e).val ≤ r := by simpa [outside] using far
      have incl : outside x (2*r+1) ⊆ outside (q e) r := by
        intro y hy
        simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
        have t := Nat.dist.triangle_inequality x.val (p e).val (q e).val
        have s := Nat.dist.triangle_inequality x.val (q e).val y.val
        have := adj e
        omega
      have tailBound := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => (V y (q e))^2) incl
        (by intros; positivity)).trans (colTail (q e) (by have := Nat.dist.triangle_inequality x.val (p e).val (q e).val; have := adj e; omega))
      simpa only [b,far,ite_false,add_zero,mul_comm ε] using mul_le_mul_of_nonneg_left tailBound (sq_nonneg _)
  have boundA : ∑ e, a (p e) ≤ 1 := (sub a fun _ => sq_nonneg _).trans row.le
  have boundB : ∑ e, b (p e) ≤ ε := (sub b (by intro i; dsimp [b,a]; split_ifs <;> positivity)).trans
    (by simpa only [b,a,Finset.sum_ite_mem,Finset.univ_inter] using rowTail)
  calc
    _ ≤ ∑ e, (ε*a (p e)+b (p e)) := Finset.sum_le_sum fun e _ => localBound e
    _ = ε*(∑ e,a (p e))+∑ e,b (p e) := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ 2*ε := by linarith only [mul_le_of_le_one_right he boundA,boundB]

/-- Only the columns near the marked orbital enter the bound for the
long-range Ising couplings incident to that orbital. -/
theorem local_diagonal_bond_tail {n : ℕ} (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (x : Fin (n+1)) (r : ℕ) {ε : ℝ} (he : 0≤ε)
    (row : ∑ i,(V x i)^2=1) (col : ∀ i, ∑ y,(V y i)^2=1)
    (rowTail : ∑ i ∈ outside x r,(V x i)^2≤ε)
    (colTail : ∀ i,Nat.dist x.val i.val≤r+1 → ∑ y ∈ outside i r,(V y i)^2≤ε) :
    ∑ e : Fin n, ∑ y ∈ outside x (2*r+1), bondWeight (V.col e.castSucc) (V.col e.succ) x y ≤ 8*ε := by
  have fwd := oriented_tail V Fin.castSuccEmb (Fin.succEmb n) (by intro e; simp [Nat.dist]) x r he row
    col rowTail colTail
  have back := oriented_tail V (Fin.succEmb n) Fin.castSuccEmb (by intro e; simp [Nat.dist]) x r he row
    col rowTail colTail
  let S := outside x (2*r+1)
  have perBond (e : Fin n) : (∑ y ∈ S, bondWeight (V.col e.castSucc) (V.col e.succ) x y) ≤
      2*((V x e.castSucc)^2 * (∑ y ∈ S, (V y e.succ)^2)) +
      2*((V x e.succ)^2 * (∑ y ∈ S, (V y e.castSucc)^2)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    dsimp [bondWeight,Matrix.col]
    nlinarith only [sq_nonneg (V x e.castSucc*V y e.succ + V y e.castSucc*V x e.succ)]
  refine (Finset.sum_le_sum fun e _ => perBond e).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change (∑ e : Fin n, V x e.castSucc ^ 2 * ∑ y ∈ S, V y e.succ ^ 2) ≤ 2*ε at fwd
  change (∑ e : Fin n, V x e.succ ^ 2 * ∑ y ∈ S, V y e.castSucc ^ 2) ≤ 2*ε at back
  linarith only [fwd,back]

/-- The long-range part of the induced diagonal Ising couplings costs at
most eight times the orbital probability tail, uniformly in chain length.
The bound uses both directions of the orbital rotation. -/
theorem diagonal_bond_tail {n : ℕ}
    (T : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)))
    (x : Fin (n+1)) (r : ℕ) {ε : ℝ} (he : 0≤ε)
    (rowTail : ∑ i ∈ outside x r, (orbitalColumns T x i)^2 ≤ ε)
    (colTail : ∀ i, ∑ y ∈ outside i r, (orbitalColumns T y i)^2 ≤ ε) :
    let V := orbitalColumns T
    ∑ e : Fin n, ∑ y ∈ outside x (2*r+1), bondWeight (V.col e.castSucc) (V.col e.succ) x y ≤ 8*ε := by
  let V := orbitalColumns T
  have normCol (S : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1))) (i : Fin (n+1)) :
      ∑ y, (orbitalColumns S y i)^2 = 1 := by
    change ∑ y, (S (EuclideanSpace.single i 1) y)^2 = 1
    rw [← EuclideanSpace.real_norm_sq_eq,S.norm_map]
    simp
  have row : ∑ i, (V x i)^2 = 1 := by simpa [inverse_columns,V] using normCol T.symm x
  exact local_diagonal_bond_tail V x r he row (normCol T) rowTail (fun i _ => colTail i)

end BoundedMBL.FreeRotation
