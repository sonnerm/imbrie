import imbrie.ext.bounded_mbl.SecondScale
import imbrie.ext.bounded_mbl.IslandSweep

/-! # Exact diagonalization of all second-sweep defects -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

def guardCut (bad : Finset (Fin L)) (r j : ℕ) : Prop :=
  ∀ a ∈ bad, a.val+r < j ∨ j+r < a.val

def guardPartition (bad : Finset (Fin L)) (r : ℕ) : Composition L :=
  (WeakLink.exists_composition_of_cuts L (guardCut bad r)).choose

theorem guardPartition_cuts (bad : Finset (Fin L)) (r j : ℕ) (hj : j+1 < L) :
    (guardPartition bad r).index ⟨j,by omega⟩ ≠ (guardPartition bad r).index ⟨j+1,hj⟩ ↔
      guardCut bad r j := (WeakLink.exists_composition_of_cuts L (guardCut bad r)).choose_spec.1 j hj

theorem guard_inside (bad : Finset (Fin L)) (r : ℕ) {a : Fin L} (ha : a ∈ bad) :
    let c := guardPartition bad r
    ∀ x ∈ ball a r, ∀ y ∈ ball a r, c.index x = c.index y := by
  let c := guardPartition bad r
  have ordered (x y : Fin L) (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hxy : x.val ≤ y.val) :
      c.index x = c.index y := by
    simp [ball] at hx hy
    have reach (m : ℕ) (hm : x.val+m ≤ y.val) : c.index x = c.index ⟨x.val+m,by omega⟩ := by
      induction m with
      | zero => rfl
      | succ m ih =>
        apply (ih (by omega)).trans
        by_contra h
        have cut := ((guardPartition_cuts bad r (x.val+m) (by omega)).mp h) a ha
        omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hxy
    exact (Fin.ext hm : y = ⟨x.val+m,by omega⟩) ▸ reach m (by omega)
  dsimp only
  intro x hx y hy
  rcases le_total x.val y.val with h | h
  · exact ordered x y hx hy h
  · exact (ordered y x hy hx h).symm

/-- For range-`r` interactions, isolate the nondiagonal centers with a
distance-`3r` guard. A term touching a mobile site fits in one island.
All other terms are diagonal and stay fixed across the cuts. -/
theorem guarded_interaction_basis (bad : Finset (Fin L)) (r : ℕ) (X : Fin L → Op L)
    (hs : ∀ k, MFI.SupportedOn (ball k r) (X k)) (hh : ∀ k, (X k).IsHermitian)
    (hd : ∀ k ∉ bad, (X k).IsDiag) :
    let c := guardPartition bad (3*r)
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (∑ k, X k)).IsDiag ∧
      ∀ Z, BlockClosed c Z → ∀ Y, MFI.SupportedOn Z Y → MFI.SupportedOn Z (inEigenbasis V Y) := by
  classical
  let c := guardPartition bad (3*r)
  let F := bad.biUnion fun a => ball a r
  let near := Finset.univ.filter fun k : Fin L => ¬ Disjoint (ball k r) F
  have cover (k : Fin L) (hk : k ∈ near) : ball k r ⊆ HeavyTail.blockSites c (c.index k) := by
    obtain ⟨y,hy,hm⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
    obtain ⟨a,ha,hay⟩ := Finset.mem_biUnion.mp hm
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_inside bad (3*r) ha x ?_ k ?_⟩
    all_goals simp [ball] at hx hy hay ⊢; omega
  have bad_near (k : Fin L) (hk : k ∈ bad) : k ∈ near :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff.mpr
      ⟨k,by simp [ball],Finset.mem_biUnion.mpr ⟨k,hk,by simp [ball]⟩⟩⟩
  have flips (k : Fin L) : FlipsIn F (X k) := by
    by_cases hk : k ∈ bad
    · rintro s t ⟨j,hj,hst⟩
      exact HeavyTail.apply_eq_zero_of_commute_z _ j ((hs k j
        (fun hm => hj (Finset.mem_biUnion.mpr ⟨k,hk,hm⟩)) (pauli 2)).symm) s t hst
    · rw [← (hd k hk).diagonal_diag]; exact flipsIn_diagonal F _
  let A (b : Fin c.length) := ∑ k ∈ near.filter (fun k => c.index k = b), X k
  let D := ∑ k ∈ Finset.univ \ near, X k
  have split : ∑ k, X k = (∑ b, A b)+D := by
    simp only [A,Finset.sum_fiberwise,D,add_comm (∑ k ∈ near, X k)]
    exact (Finset.sum_sdiff (Finset.subset_univ near)).symm
  rw [split]
  apply rotate_blocks c A D F
  · intro b
    constructor
    · intro s t h
      dsimp only [A]; rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun k _ => flips k s t h
    · intro j hj P
      apply Commute.sum_right
      intro k hk
      obtain ⟨hn,hb⟩ := Finset.mem_filter.mp hk
      exact (hs k).mono (hb ▸ cover k hn) j hj P
  · intro b
    unfold IsHermitian
    dsimp only [A]; rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (hh k).eq
  · intro s t h
    dsimp only [D]; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k hk => hd k (fun hb => (Finset.mem_sdiff.mp hk).2 (bad_near k hb)) h
  · intro S hS
    apply Commute.sum_right
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    have dis : Disjoint (ball k r) F := by simpa only [near,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hn
    have hX : ControlledOn ∅ (ball k r) (X k) :=
      ⟨(hd k (fun hb => hn (bad_near k hb))).diagonal_diag ▸ flipsIn_diagonal ∅ _, hs k⟩
    have ctrl : ControlledOn F Finset.univ (S : Op L) := ⟨hS,fun j hj _ => False.elim (hj (Finset.mem_univ j))⟩
    exact ctrl.commute hX dis.symm (by simp)

private theorem masked_sum (P : Finset (Fin L)) (X : Fin L → Op L) :
    ∑ k, (if k ∈ P then X k else 0) = ∑ k ∈ P, X k := by
  rw [← Finset.sum_filter]; simp

/-- Every surviving linear and quadratic defect is diagonalized exactly.
The full physical Hamiltonian has one quartic Hermitian remainder per center,
supported in the islands meeting its radius-2629 ball. Each diagonal energy
is a sum of functions of the spins in the islands meeting radius-27 balls. -/
theorem physical_second_island_transition_form {J Δ δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : |J| ≤ secondHopping δ γ) (ω : Disorder) (o L : ℕ) :
    let c := guardPartition (Finset.univ \ secondGood J Δ ω o L δ γ) 81
    ∃ (W : unitaryGroup (Config L) ℂ) (D : Op L) (R : Fin L → Op L),
      inEigenbasis W (boxHam J Δ ω o L) = D+∑ k, R k ∧ D.IsDiag ∧ D.IsHermitian ∧
      (∃ d : Fin L → Config L → ℝ, (∀ s, (D s s).re = ∑ k, d k s) ∧
        ∀ k s t, (∀ j ∈ islandClosure c (ball k 27), s j = t j) → d k s = d k t) ∧
      (∀ k, MFI.SupportedOn (islandClosure c (ball k 2629)) (R k) ∧
        ‖R k‖ ≤ secondError J δ γ ∧ (R k).IsHermitian) ∧
      (∀ (i : Fin L) (w p : ℕ), islandClosure c (ball i w) ⊆ ball i p →
        ∀ X, MFI.SupportedOn (ball i w) X → MFI.SupportedOn (ball i (p+2629))
          ((Unitary.conjStarAlgAut ℂ (Op L) W).symm X)) ∧
      ∀ i r, HeavyTail.blockSites c (c.index i) ⊆ ball i r →
        (∀ a, MFI.SupportedOn (ball i (r+2629)) (lbit W i a)) ∧
        ‖boxHam J Δ ω o L*lbit W i 2-lbit W i 2*boxHam J Δ ω o L‖ ≤
          2*((2*(r+2629)+1 : ℕ) : ℝ)*secondError J δ γ := by
  classical
  obtain ⟨h1,h2,h3,h4⟩ := second_small hδ hγ hJ
  obtain ⟨U,D,E,R,he,_,⟨d,hd,hdj⟩,hU,hE,hR⟩ := physical_second_sweep (Δ := Δ) hδ h1 hγ h2 h3 h4 ω o L
  let P := secondGood J Δ ω o L δ γ
  let G := goodHoppings J Δ ω o L δ
  let bad := Finset.univ \ P
  let keep := Finset.univ \ G
  let c := guardPartition bad 81
  let A (k : Fin L) := (ω (o+k.val) : ℂ) • siteOp k (pauli 2) + cutBond 0 Δ k
  let X (k : Fin L) := A k + (if k ∈ P then d k else 0) +
    (if k ∈ keep then cutBond J 0 k else 0) + (if k ∈ bad then E k else 0)
  have split : inEigenbasis U (boxHam J Δ ω o L) = (∑ k, X k)+∑ k, R k := by
    rw [he,hd]
    simp only [X,Finset.sum_add_distrib,masked_sum]
    rfl
  have hermA (k) : (A k).IsHermitian :=
    (isHermitian_real_smul _ (isHermitian_siteOp_pauli k 2)).add (cutBond_isHermitian ..)
  have hX (k) : (X k).IsHermitian := by
    have mask (p : Prop) [Decidable p] {T : Op L} (hT : T.IsHermitian) : (if p then T else 0).IsHermitian := by
      split_ifs; exact hT; exact isHermitian_zero
    exact (((hermA k).add (mask _ (hdj k).2.2.1)).add (mask _ (cutBond_isHermitian J 0 k))).add (mask _ (hE k).2.2)
  have diagA (k) : (A k).IsDiag := by
    dsimp [A,cutBond]
    split_ifs <;> simp only [zero_smul,zero_add,zz,Anderson.siteOp_pauli_two,diagonal_mul_diagonal]
    all_goals intro s t hst; simp [Matrix.diagonal_apply_ne _ hst]
  have suppA (k) : MFI.SupportedOn (ball k 27) (A k) := by
    intro j hj Q
    have hne : j ≠ k := by rintro rfl; simp [ball] at hj
    exact (Commute.smul_right (Anderson.siteOp_commute hne Q (pauli 2)) _).add_right
      (((supported_cut k 0 Δ).mono (ball_subset_ball (by rw [Nat.dist_self]; decide))) j hj Q)
  have suppX (k) : MFI.SupportedOn (ball k 27) (X k) := by
    have ht := (supported_cut k J 0).mono (show ball k 1 ⊆ ball k 27 from ball_subset_ball (by rw [Nat.dist_self]; decide))
    have herr := (hE k).1.mono (show ball k 24 ⊆ ball k 27 from ball_subset_ball (by rw [Nat.dist_self]; decide))
    intro j hj Q
    have mask (p : Prop) [Decidable p] {T : Op L} (hc : Commute (siteOp j Q) T) :
        Commute (siteOp j Q) (if p then T else 0) := by split_ifs; exact hc; exact Commute.zero_right _
    exact (((suppA k j hj Q).add_right (mask _ ((hdj k).1 j hj Q))).add_right (mask _ (ht j hj Q))).add_right (mask _ (herr j hj Q))
  have diagX (k) (hk : k ∉ bad) : (X k).IsDiag := by
    have hp : k ∈ P := by simpa [bad] using hk
    have ht : (if k ∈ keep then cutBond J 0 k else 0) = 0 := by
      by_cases phys : k.val+1 < L
      · have hg := (Finset.mem_filter.mp hp).2.1 k (by simp [ball]) phys
        simp [keep,G,hg]
      · simp [cutBond,phys]
    simpa only [X,hk,hp,ite_true,ite_false,ht,add_zero] using (diagA k).add (hdj k).2.1
  obtain ⟨V,hV,hs⟩ := guarded_interaction_basis bad 27 X suppX hX diagX
  have hh : (∑ k, X k).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun k _ => (hX k).eq
  refine ⟨V*U,inEigenbasis V (∑ k, X k),fun k => inEigenbasis V (R k),?_,hV,isHermitian_inEigenbasis hh,?_,?_,?_,?_⟩
  · have frame (Y : Op L) : inEigenbasis (V*U) Y = inEigenbasis V (inEigenbasis U Y) := by
      simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [frame,split]
    simp only [inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  · refine ⟨fun k s => ((inEigenbasis V (X k)) s s).re,?_,?_⟩
    · intro s
      simp [inEigenbasis,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
    · intro k s t hagree
      have hin : ball k 27 ⊆ islandClosure c (ball k 27) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
      have supp := hs _ (closure_closed c _) _ ((suppX k).mono hin)
      have fix := WeakLink.localize_eq_of_commute _ _ fun j hj P => (supp j hj P).symm
      exact congrArg Complex.re (fixed_apply_congr fix hagree hagree (fun _ _ => rfl) (fun _ _ => rfl))
  · intro k
    have hin : ball k 2629 ⊆ islandClosure c (ball k 2629) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
    exact ⟨hs _ (closure_closed c _) _ ((hR k).1.mono hin),(norm_inEigenbasis ..).le.trans (hR k).2.1,
      isHermitian_inEigenbasis (hR k).2.2.1⟩

  · intro i w p hin X hx
    let f := Unitary.conjStarAlgAut ℂ (Op L) V
    have localized : MFI.SupportedOn (islandClosure c (ball i w)) (f.symm X) := by
      intro k hk Q
      have loc : MFI.SupportedOn (HeavyTail.blockSites c (c.index k)) (siteOp k Q) := by
        intro j hj P
        apply Anderson.siteOp_commute _ P Q
        rintro rfl
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      have dis : Disjoint (HeavyTail.blockSites c (c.index k)) (ball i w) := by
        apply Finset.disjoint_left.mpr
        intro j hj hw
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hw,(Finset.mem_filter.mp hj).2⟩)
      have h := (commute_supported_disjoint (hs _ (block_closed c _) _ loc) hx dis).map f.symm.toRingEquiv.toRingHom
      change Commute (f.symm (f (siteOp k Q))) (f.symm X) at h
      rwa [f.symm_apply_apply] at h
    have h := spread_inverse hU (localized.mono hin)
    change MFI.SupportedOn _ (star ((V*U : unitaryGroup (Config L) ℂ) : Op L)*X*((V*U : unitaryGroup (Config L) ℂ) : Op L))
    change MFI.SupportedOn _ (star (U : Op L)*(star (V : Op L)*X*(V : Op L))*(U : Op L)) at h
    simpa only [Submonoid.coe_mul,star_mul,Matrix.mul_assoc] using h
  · exact fun i r hin => spins_of_local_remainder split hU (fun k => ⟨(hR k).1,(hR k).2.1⟩) hV i r
      (lbit_supported_of_blocks c V hs i) hin

/-- The second-island normal form with its local energies and spin estimates. -/
theorem physical_second_island_form_with_energies {J Δ δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : |J| ≤ secondHopping δ γ) (ω : Disorder) (o L : ℕ) :
    let c := guardPartition (Finset.univ \ secondGood J Δ ω o L δ γ) 81
    ∃ (W : unitaryGroup (Config L) ℂ) (D : Op L) (R : Fin L → Op L),
      inEigenbasis W (boxHam J Δ ω o L) = D+∑ k, R k ∧ D.IsDiag ∧ D.IsHermitian ∧
      (∃ d : Fin L → Config L → ℝ, (∀ s, (D s s).re = ∑ k, d k s) ∧
        ∀ k s t, (∀ j ∈ islandClosure c (ball k 27), s j = t j) → d k s = d k t) ∧
      (∀ k, MFI.SupportedOn (islandClosure c (ball k 2629)) (R k) ∧
        ‖R k‖ ≤ secondError J δ γ ∧ (R k).IsHermitian) ∧
      ∀ i r, HeavyTail.blockSites c (c.index i) ⊆ ball i r →
        (∀ a, MFI.SupportedOn (ball i (r+2629)) (lbit W i a)) ∧
        ‖boxHam J Δ ω o L*lbit W i 2-lbit W i 2*boxHam J Δ ω o L‖ ≤
          2*((2*(r+2629)+1 : ℕ) : ℝ)*secondError J δ γ := by
  obtain ⟨W,D,R,h,hd,hh,he,hr,_,hs⟩ := physical_second_island_transition_form (Δ := Δ) hδ hγ hJ ω o L
  exact ⟨W,D,R,h,hd,hh,he,hr,hs⟩

/-- The second-island normal form with its interaction and spin bounds. -/
theorem physical_second_island_form {J Δ δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : |J| ≤ secondHopping δ γ) (ω : Disorder) (o L : ℕ) :
    let c := guardPartition (Finset.univ \ secondGood J Δ ω o L δ γ) 81
    ∃ (W : unitaryGroup (Config L) ℂ) (D : Op L) (R : Fin L → Op L),
      inEigenbasis W (boxHam J Δ ω o L) = D+∑ k, R k ∧ D.IsDiag ∧ D.IsHermitian ∧
      (∀ k, MFI.SupportedOn (islandClosure c (ball k 2629)) (R k) ∧
        ‖R k‖ ≤ secondError J δ γ ∧ (R k).IsHermitian) ∧
      ∀ i r, HeavyTail.blockSites c (c.index i) ⊆ ball i r →
        (∀ a, MFI.SupportedOn (ball i (r+2629)) (lbit W i a)) ∧
        ‖boxHam J Δ ω o L*lbit W i 2-lbit W i 2*boxHam J Δ ω o L‖ ≤
          2*((2*(r+2629)+1 : ℕ) : ℝ)*secondError J δ γ := by
  obtain ⟨W,D,R,h,hd,hh,_,hr,hs⟩ := physical_second_island_form_with_energies (Δ := Δ) hδ hγ hJ ω o L
  exact ⟨W,D,R,h,hd,hh,hr,hs⟩

end BoundedMBL
