import imbrie.ext.bounded_mbl.DressedIslandLayer
import imbrie.ext.bounded_mbl.BlockFrame

/-! # Exterior spin increment after the second perturbative rotation -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

/-- A volume-independent strength for the second generator at spatial weight three. -/
def secondSpinBudget : ℝ := 1/(16*Real.exp 24)

private theorem expansion_frame {i : Fin L} {μ ν b : ℝ} {X : Op L}
    (h : Interaction.ObservableExpansion i μ b X)
    {κ : Type} [Fintype κ] (A : Interaction L κ) (U : Frame L) (unit : U.val=exp A.total)
    (skew : star A.total= -A.total) (ints : A.Intervals) {a : ℝ} (ha : 0≤a)
    (bound : A.Bounded μ a) (room : 2*a+ν≤μ) (positive : 0≤ν) :
    Interaction.ObservableExpansion i ν b (star U.val*X*U.val) := by
  have g := frameProduct_expansion (fun _ => A) (fun _ => U) (fun _ => a) 1 h
    (fun _ _ => ints) (fun _ _ => ha) (fun _ _ => bound) (fun _ _ => unit) (fun _ _ => skew)
    (by simp; linarith)
  simpa [frameProduct] using g.weaken (show ν ≤ μ-2*∑ _k ∈ Finset.range 1,a by simp; linarith)

private theorem expansion_island {i : Fin L} {b : ℝ} {X : Op L}
    (F : Region L) (J Δ : ℝ) (ω : Disorder)
    (h : Interaction.ObservableExpansion i (5/2) b X) :
    Interaction.ObservableExpansion i (5/2) (Real.exp 20*b)
      (inEigenbasis (dimerFrame F J Δ ω)⁻¹ X) := by
  let T := isolatedDimers F
  let c := islandPartition T
  let S := dimerFrame F J Δ ω
  have ctrl : PreservesBlocks c S := (islandFrame_spec T J Δ ω).2.1
  obtain ⟨B,eq,ints,anchor,mass⟩ := h
  let E := islandTransport c ctrl.inverse B 4 (dimer_lengths F)
  refine ⟨E,?_,islandTransport_intervals c ctrl.inverse B 4 _ ints,?_,?_⟩
  · rw [← eq]; exact islandTransport_total ..
  · intro k nz
    have nk : B.term k≠0 := fun z => nz (by simp [E,islandTransport,z,inEigenbasis])
    exact Finset.mem_biUnion.mpr ⟨i,anchor k nk,by simp [ball]⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le)
    unfold Interaction.totalMass; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases z : B.term k=0
    · simp [E,islandTransport,Interaction.weight,z,inEigenbasis]
    · simp only [E,islandTransport,Interaction.weight,norm_inEigenbasis]
      rw [← mul_assoc,← Real.exp_add]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
      have card := pad_card (ints k z) 4
      have sz : ((pad 4 (B.region k)).card:ℝ)≤(B.region k).card+8 := by exact_mod_cast card
      linarith

private theorem spin_change {κ : Type} [Fintype κ] (A : Interaction L κ)
    (U : Frame L) (unit : U.val=exp A.total) (skew : star A.total= -A.total)
    {η : ℝ} (bound : A.Bounded 3 η) (i : Fin L) (a : Fin 3) :
    ‖lbit U i a-siteOp i (pauli a)‖≤2*η := by
  let X := siteOp i (pauli a)
  have supp : MFI.SupportedOn {i} X := fun j hj P =>
    Anderson.siteOp_commute (by simpa using hj) P (pauli a)
  have small := exp_intertwining_le A.total A.total X skew skew
  rw [← unit] at small
  have eqX : U.val*(lbit U i a-X) = -(U.val*X-X*U.val) := by
    simp [lbit,X,mul_sub,← Matrix.mul_assoc]
  change ‖lbit U i a-X‖≤_
  rw [← CStarRing.norm_coe_unitary_mul U _,eqX,norm_neg]
  have mass := Interaction.touching_norm (by norm_num : (0:ℝ)≤3) bound {i}
  simp only [Finset.card_singleton,Nat.cast_one,one_mul] at mass
  refine small.trans ((norm_commutator_sum_touching A.term A.region A.supported supp).trans ?_)
  exact (mul_le_mul_of_nonneg_left (Anderson.norm_siteOp_pauli_le i a) (by positivity)).trans
    (by rw [mul_one]; linarith only [mass])

private theorem six_ball_lower (j : Fin L) : min 6 L ≤ (ball j 6).card := by
  let x : Fin L := ⟨j.val-5,by omega⟩
  let y : Fin L := ⟨min (L-1) (j.val+5),by omega⟩
  have sub : Finset.Icc x y ⊆ ball j 6 := by
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    change j.val-5≤k.val at lo
    change k.val≤ min (L-1) (j.val+5) at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
  have n := Finset.card_le_card sub
  rw [Fin.card_Icc] at n
  dsimp [x,y] at n
  omega

private theorem inactive_spin (F : Region L) (J Δ : ℝ) (ω : Disorder) (i : Fin L) (a : Fin 3)
    (off : ¬activeBlock (isolatedDimers F) ((islandPartition (isolatedDimers F)).index i)) :
    lbit (dimerFrame F J Δ ω) i a=siteOp i (pauli a) := by
  let T := isolatedDimers F
  let c := islandPartition T
  let S := dimerFrame F J Δ ω
  have all (l : List (Fin c.length)) :
      Commute (siteOp i (pauli a)) ((l.map (blockGate T J Δ ω)).prod.val) := by
    induction l with
    | nil => exact Commute.one_right _
    | cons d l ih =>
      apply Commute.mul_right _ ih
      by_cases eq : d=c.index i
      · subst d
        rw [show blockGate T J Δ ω (c.index i)=1 by simp [blockGate,off,T,c]]
        exact Commute.one_right _
      · exact (gate_spec T J Δ ω d).1.support i (fun h => eq (Finset.mem_filter.mp h).2.symm) _
  have comm : Commute (siteOp i (pauli a)) S.val := all _
  change star S.val*(siteOp i (pauli a))*S.val=_
  rw [Matrix.mul_assoc,comm.eq,← Matrix.mul_assoc,show star S.val*S.val=1 from Unitary.coe_star_mul_self S,one_mul]

set_option maxHeartbeats 800000 in
/-- The full perturbative-dimer-perturbative product fits the scale-two
exterior increment slot on every sample. -/
theorem dressed_second_exterior_increment (F : Region L) (J Δ : ℝ) (ω : Disorder)
    (A : Interaction L (Fin L)) (U : Frame L) (unit : U.val=exp A.total)
    (skew : star A.total= -A.total) (ints : A.Intervals) (bound : A.Bounded 4 spinBudget)
    {κ : Type} [Fintype κ] (G : Interaction L κ) (V : Frame L) (vunit : V.val=exp G.total)
    (vskew : star G.total= -G.total) (gints : G.Intervals) (gb : G.Bounded 3 secondSpinBudget)
    (i : Fin L) (a : Fin 3) (r : ℕ) (clear : ClearAt (dressedFootprints F) i r) :
    Real.exp r*increment U (V*(dimerFrame F J Δ ω*U)) i a r ≤ 1/4 := by
  classical
  let T := isolatedDimers F
  let c := islandPartition T
  let S := dimerFrame F J Δ ω
  let Q := V*(S*U)
  let X := siteOp i (pauli a)
  change Real.exp r*increment U Q i a r≤_
  by_cases far : 24≤r
  · have xloc : MFI.SupportedOn (ball i 0) X := by
      intro k hk P; apply Anderson.siteOp_commute _ P (pauli a)
      rintro rfl; exact hk (by simp [ball])
    have zero : ball i 0={i} := by
      ext j; simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.add_zero,Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (le_antisymm h.2 h.1),fun eq => by subst j; simp⟩
    have start := Interaction.observableExpansion_ball i 0 xloc 3
    rw [zero,Finset.card_singleton,Nat.cast_one,mul_one] at start
    have tiny : secondSpinBudget ≤ 1/4 := by
      unfold secondSpinBudget; apply (div_le_iff₀ (by positivity)).mpr; linarith [Real.add_one_le_exp (24:ℝ)]
    have v := expansion_frame start G V vunit vskew gints (by unfold secondSpinBudget; positivity) gb
      (ν := 5/2) (by linarith) (by norm_num)
    have pulled := expansion_island F J Δ ω v
    have sm : spinBudget ≤ 1/8 := by
      unfold spinBudget; apply (div_le_iff₀ (by positivity)).mpr; linarith [Real.add_one_le_exp (4:ℝ)]
    have whole := expansion_frame pulled A U unit skew ints (by unfold spinBudget; positivity)
      (bound.weaken (by norm_num)) (ν := 9/4) (by linarith) (by norm_num)
    have ent : Interaction.ObservableExpansion i (9/4) (Real.exp 20*(Real.exp 3*‖X‖)) (lbit Q i a) := by
      change Interaction.ObservableExpansion i _ _ (star U.val*(star S.val*(star V.val*X*V.val)*star (star S.val))*U.val) at whole
      simpa only [Q,lbit,X,star_star,Submonoid.coe_mul,star_mul,mul_assoc] using whole
    have newtail := ent.lbit_tail (by norm_num) r
    have nt : Real.exp r*tail Q i a r ≤ 1/8 := by
      apply (mul_le_mul_of_nonneg_left newtail (Real.exp_pos _).le).trans
      have fee : Real.exp (23-(5/4:ℝ)*r) ≤ Real.exp (-4) := by
        apply Real.exp_le_exp.mpr; have hr : (24:ℝ)≤r := by exact_mod_cast far
        linarith
      calc
        _ = 2*Real.exp (23-(5/4:ℝ)*r)*‖X‖ := by
          rw [show (23:ℝ)-5/4*r=r+(-(9/4)*r)+20+3 by ring,Real.exp_add,Real.exp_add,Real.exp_add]; ring
        _ ≤ 2*Real.exp (-4)*1 := mul_le_mul (mul_le_mul_of_nonneg_left fee (by norm_num))
          (Anderson.norm_siteOp_pauli_le i a) (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Real.exp_neg,mul_one,← div_eq_mul_inv]; apply (div_le_iff₀ (Real.exp_pos _)).mpr
          have ex : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
          have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ex 4
          rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
    have old := small_spin_tail A U unit skew ints bound i a r
    have inc : increment U Q i a r ≤ tail Q i a r+tail U i a r := by
      simp only [increment,tail,MFI.opNorm_eq,Anderson.localize_sub]
      convert norm_sub_le (lbit Q i a-localize (ball i r) (lbit Q i a))
        (lbit U i a-localize (ball i r) (lbit U i a)) using 2
      abel
    exact (mul_le_mul_of_nonneg_left inc (Real.exp_pos _).le).trans (by rw [mul_add]; linarith only [nt,old])
  · by_cases active : activeBlock T (c.index i)
    · obtain ⟨j,hj,eq⟩ := active
      have jj := (HeavyTail.index_eq_iff c (c.index i) j).mp eq
      have ii := (HeavyTail.index_eq_iff c (c.index i) i).mp rfl
      have len : c.blocksFun (c.index i)≤4 := dimer_lengths F _
      have hi : i ∈ ball j 6 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
      have big := clear (ball j 6) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j,(Finset.mem_filter.mp hj).1,rfl⟩)) ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩
      have card := six_ball_lower j
      have full : ball i r=Finset.univ := by
        apply Finset.eq_univ_of_forall; intro k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
      simp [increment,full,localize_univ]
    · have fix : lbit S i a=X := inactive_spin F J Δ ω i a active
      have newEq : lbit Q i a=inEigenbasis (S*U)⁻¹ (lbit V i a) := by
        simp only [Q,lbit,inEigenbasis,Submonoid.coe_mul,star_mul,
          show ((S*U)⁻¹ : Frame L).val=star ((S*U : Frame L).val) from rfl,star_star,mul_assoc]
      have oldEq : lbit U i a=inEigenbasis (S*U)⁻¹ X := by
        calc
          lbit U i a = star U.val*lbit S i a*U.val := by rw [fix]; rfl
          _ = _ := by
            simp only [lbit,X,inEigenbasis,show ((S*U)⁻¹ : Frame L).val=star ((S*U : Frame L).val) from rfl,
              star_star,Submonoid.coe_mul,star_mul,mul_assoc]
      have eq : lbit Q i a-lbit U i a=inEigenbasis (S*U)⁻¹ (lbit V i a-X) := by
        rw [newEq,oldEq,inEigenbasis_sub]
      have ch := spin_change G V vunit vskew gb i a
      have near : Real.exp (r:ℝ) ≤ Real.exp 24 := Real.exp_le_exp.mpr (by exact_mod_cast (by omega : r≤24))
      have ct := WeakLink.norm_sub_localize_le (ball i r) (lbit Q i a-lbit U i a)
      change increment U Q i a r ≤ _ at ct
      rw [eq,norm_inEigenbasis] at ct
      apply (mul_le_mul_of_nonneg_left (ct.trans (mul_le_mul_of_nonneg_left ch (by norm_num)))
        (Real.exp_pos _).le).trans
      apply (mul_le_mul_of_nonneg_right near (by unfold secondSpinBudget; positivity)).trans_eq
      unfold secondSpinBudget; field_simp; ring

end BoundedMBL
