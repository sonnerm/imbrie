import imbrie.ext.bounded_mbl.OrbitalCollarGate
import imbrie.ext.bounded_mbl.OrbitalRowSweep
import imbrie.ext.bounded_mbl.StoppingScale

/-! # Simultaneous repair of all internal transitions with a finite spectator collar -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

theorem norm_freeze (W : Finset (Fin L)) (b : Config L) (X : Op L) :
    ‖freeze W b X‖ ≤ ‖X‖ := by
  unfold freeze lift
  refine (norm_submatrix_le _ _ (split W).injective).trans
    (norm_blockDiagonal_le _ _ (norm_nonneg _) fun _ => ?_)
  apply norm_submatrix_le
  exact (split W).symm.injective.comp (fun _ _ h => congrArg Prod.fst h)

theorem freeze_sub (W : Finset (Fin L)) (b : Config L) (X Y : Op L) :
    freeze W b (X-Y)=freeze W b X-freeze W b Y := by
  ext s t
  simp only [freeze_apply,Matrix.sub_apply]
  split_ifs <;> simp

private theorem flip_sub (i : Fin L) (X Y : Op L) : flipPart i (X-Y)=flipPart i X-flipPart i Y := by
  ext s t
  by_cases h : s i=t i <;> simp [flipPart_apply,h]

private theorem flip_freeze (W : Finset (Fin L)) {i : Fin L} (hi : i∈W) (X : Op L) :
    flipPart i (freeze W 0 X)=freeze W 0 (flipPart i X) := by
  ext s t
  by_cases h : s i=t i <;> simp [flipPart_apply,freeze_apply,splice,hi,h]

private theorem flip_freeze_error (W : Finset (Fin L)) {i : Fin L} (hi : i∈W)
    (X A : Op L) (supp : MFI.SupportedOn W A) :
    ‖flipPart i (X-freeze W 0 X)‖ ≤ 2*‖flipPart i (X-A)‖ := by
  let R := X-A
  have eq : X-freeze W 0 X=R-freeze W 0 R := by
    simp only [R,freeze_sub,freeze_eq_of_supported supp]; abel
  rw [eq,flip_sub,flip_freeze W hi]
  exact (norm_sub_le ..).trans (by linarith only [norm_freeze W 0 (flipPart i R)])

theorem dephase_off (T : Finset (Fin L)) (X : Op L) :
    ‖X-dephase T X‖ ≤ ∑ i∈T,‖flipPart i X‖ := by
  induction T using Finset.induction_on with
  | empty =>
    have eq : dephase ∅ X=X := by ext; simp [dephase]
    simp [eq]
  | insert i T hi ih =>
    let Z := siteOp i (pauli 2)
    have eq : X-Anderson.avg Z X=flipPart i X := by
      simp only [Anderson.avg,flipPart,Z,one_div,smul_add,smul_sub]
      module
    rw [dephase_insert,Finset.sum_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub X (Anderson.avg Z X) _).trans ?_
    rw [eq,← Anderson.avg_sub]
    exact add_le_add le_rfl ((Anderson.norm_avg_le Z _ (MFI.norm_siteOp_pauli_two_le i)).trans ih)

theorem dephase_norm (T : Finset (Fin L)) (X : Op L) : ‖dephase T X‖≤‖X‖ := by
  induction T using Finset.induction_on with
  | empty =>
    have eq : dephase ∅ X=X := by ext; simp [dephase]
    rw [eq]
  | insert i T _ ih =>
    rw [dephase_insert]
    exact (Anderson.norm_avg_le _ _ (MFI.norm_siteOp_pauli_two_le i)).trans ih

private theorem inner_off (S : Finset (Fin L)) (R : Op L) :
    ‖dephase Sᶜ R-diagonal R.diag‖≤∑ i∈S,‖flipPart i R‖ := by
  have eq : dephase Sᶜ (R-dephase S R)=dephase Sᶜ R-diagonal R.diag := by
    ext s t
    by_cases st : s=t
    · subst t; simp [dephase,Matrix.diag]
    · rw [Matrix.sub_apply,diagonal_apply_ne _ st,sub_zero]
      by_cases h : ∀ i∈Sᶜ,s i=t i
      · have ne : ¬∀ i∈S,s i=t i := fun same => st (funext fun i =>
          if hi : i∈S then same i hi else h i (Finset.mem_compl.mpr hi))
        simp only [dephase,Matrix.of_apply,Matrix.sub_apply,ite_eq_left h,ite_eq_right ne,sub_zero]
      · simp only [dephase,Matrix.of_apply,ite_eq_right h]
  rw [← eq]
  exact (dephase_norm ..).trans (dephase_off S R)

theorem dephase_freeze (W T : Finset (Fin L)) (X : Op L) :
    dephase T (freeze W 0 X)=freeze W 0 (dephase T X) := by
  ext s t
  by_cases h : ∀ i∉W,s i=t i
  · have eq : (∀ i∈T,splice W s 0 i=splice W t 0 i) ↔ ∀ i∈T,s i=t i := by
      constructor
      · intro a i hi; by_cases w : i∈W
        · simpa [splice,w] using a i hi
        · exact h i w
      · intro a i hi; by_cases w : i∈W <;> simp [splice,w,a i hi]
    simp only [dephase,Matrix.of_apply,freeze_apply,ite_eq_left h,eq]
  · simp [dephase,freeze_apply,h]

theorem dephase_hermitian (T : Finset (Fin L)) {X : Op L} (herm : X.IsHermitian) :
    (dephase T X).IsHermitian := by
  ext s t
  by_cases h : ∀ i∈T,s i=t i
  · simp only [Matrix.conjTranspose_apply,dephase,Matrix.of_apply,ite_eq_left h,
      ite_eq_left (show ∀ i∈T,t i=s i from fun i hi => (h i hi).symm)]
    exact herm.apply _ _
  · have rev : ¬∀ i∈T,t i=s i := fun r => h fun i hi => (r i hi).symm
    simp [dephase,h,rev]

theorem dephase_rotate (S : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ)
    (fixes : preservesExterior S U) (X : Op L) :
    dephase Sᶜ (inEigenbasis U X)=inEigenbasis U (dephase Sᶜ X) := by
  ext s t
  simp only [inEigenbasis,dephase,Matrix.of_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  by_cases h : ∀ i∈Sᶜ,s i=t i
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    by_cases sa : U.val s a=0
    · simp [sa]
    by_cases tb : U.val t b=0
    · simp [tb]
    have eq : ∀ i∈Sᶜ,a i=b i := fun i hi =>
      (fixes s a sa i (Finset.mem_compl.mp hi)).symm.trans ((h i hi).trans (fixes t b tb i (Finset.mem_compl.mp hi)))
    rw [ite_eq_left eq]
  · rw [ite_eq_right h]
    symm; apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    by_cases sa : U.val s a=0
    · simp [sa]
    by_cases tb : U.val t b=0
    · simp [tb]
    have ne : ¬∀ i∈Sᶜ,a i=b i := fun eq => h fun i hi =>
      (fixes s a sa i (Finset.mem_compl.mp hi)).trans ((eq i hi).trans (fixes t b tb i (Finset.mem_compl.mp hi)).symm)
    rw [ite_eq_right ne,mul_zero,zero_mul]

private theorem repair_inner (S W : Finset (Fin L)) (X : Op L) (herm : X.IsHermitian)
    {d : ℝ} (dn : 0≤d) (v : Fin L → ℝ)
    (diag : ∀ s : Config L, let R := X-freeze W 0 X
      ‖R s s-R (splice S 0 s) (splice S 0 s)‖≤d)
    (flip : ∀ i∈S,‖flipPart i (X-freeze W 0 X)‖≤v i) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn S W U ∧ ∃ e : Config L → ℂ,
      ‖dephase Sᶜ (inEigenbasis U X)-diagonal e‖ ≤ d + ∑ i∈S,v i := by
  let A := dephase Sᶜ (freeze W 0 X)
  have controlled : ControlledOn S W A := by
    constructor
    · rintro s t ⟨i,hi,ne⟩
      have no : ¬∀ j∈Sᶜ,s j=t j := fun h => ne (h i (Finset.mem_compl.mpr hi))
      simp only [A,dephase,Matrix.of_apply,ite_eq_right no]
    · rw [show A=freeze W 0 (dephase Sᶜ X) from dephase_freeze ..]
      change MFI.SupportedOn W (lift W _)
      rw [← lift_fixed]
      exact MFI.supportedOn_localize _ _
  obtain ⟨U,ctrl,du⟩ := exists_controlled_diagonalizer controlled (dephase_hermitian _ (frozen_hermitian herm W 0))
  have fixes : preservesExterior S U := fun s t nz i hi => by_contra fun ne => nz (ctrl.flips s t ⟨i,hi,ne⟩)
  let R := X-freeze W 0 X
  let f (s : Config L) := R (splice S 0 s) (splice S 0 s)
  have bd : ‖diagonal R.diag-diagonal f‖≤d := by
    rw [diagonal_sub,l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg dn).mpr diag
  have err : ‖dephase Sᶜ R-diagonal f‖ ≤ d + ∑ i∈S,v i := by
    have off := (inner_off S R).trans (Finset.sum_le_sum flip)
    linarith only [norm_sub_le_norm_sub_add_norm_sub (dephase Sᶜ R) (diagonal R.diag) (diagonal f),off,bd]
  have fixed : inEigenbasis U (diagonal f)=diagonal f := by
    have comm : (U:Op L)*diagonal f=diagonal f*(U:Op L) := by
      ext s t
      rw [mul_diagonal,diagonal_mul]
      by_cases z : (U:Op L) s t=0
      · simp [z]
      have same : splice S 0 s=splice S 0 t := by
        funext i; by_cases hi : i∈S <;> simp [splice,hi,fixes s t z i]
      simp only [f,same,mul_comm]
    change (U:Op L)*diagonal f*star (U:Op L)=_
    rw [comm,Matrix.mul_assoc,show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]
  have lin : dephase Sᶜ R=dephase Sᶜ X-A := by
    ext s t
    by_cases same : ∀ i∈Sᶜ,s i=t i
    · simp only [R,A,dephase,Matrix.of_apply,Matrix.sub_apply,ite_eq_left same]
    · simp only [R,A,dephase,Matrix.of_apply,Matrix.sub_apply,ite_eq_right same,sub_zero]
  have exactA : diagonal (inEigenbasis U A).diag=inEigenbasis U A := du.diagonal_diag
  refine ⟨U,ctrl,fun s => (inEigenbasis U A).diag s+f s,?_⟩
  rw [dephase_rotate S U fixes,← diagonal_add,exactA,← sub_sub,← fixed,← inEigenbasis_sub,← inEigenbasis_sub,
    ← lin,norm_inEigenbasis]
  exact err

/-- One unitary on the spectator collar repairs every internal hopping on S
in operator norm. Its mean error grows only linearly in the active site count. -/
theorem orbital_block_collar_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (S W : Finset (Fin (n+1))) (r : ℕ) (collar : ∀ x∈S,ball x (2*r+1) ⊆ W) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, ∃ U : unitaryGroup (Config (n+1)) ℂ, ControlledOn S W U ∧ ∃ e : Config (n+1) → ℂ,
        ‖dephase Sᶜ (inEigenbasis U (orbitalStart J Δ ω (n+1)).matrix)-diagonal e‖ ≤ E ω) ∧
      (∫ ω,E ω ∂law) ≤ gapCollarCost J Δ S.card r+2*(S.card:ℝ)*hoppingCollarCost J Δ r := by
  obtain ⟨D,dm,di,dn,gap,mean⟩ := block_gap_spectator_tail J Δ hJ small S r
  choose V vm vi approx avg using local_hopping_law (n := n) J Δ hJ small (r := r)
  let v (i : Fin (n+1)) (ω : Disorder) := 2*V i ω
  have integ i : Integrable (v i) law := (vi i).const_mul 2
  refine ⟨fun ω => D ω+∑ i∈S,v i ω,dm.add (Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (vm i))),
    di.add (integrable_finsetSum _ fun i _ => integ i),?_,?_⟩
  · intro ω
    let B := orbitalStart J Δ ω (n+1)
    let X := B.matrix
    have herm : X.IsHermitian := isHermitian_inEigenbasis (U := B.frame) (chainHam_isHermitian ..)
    apply repair_inner S W X herm (dn ω) (fun i => v i ω)
    · intro s
      let t := splice S 0 s
      have same k (hk : k∉S) : s k=t k := by simp [t,splice,hk]
      have agree (a : Config (n+1)) (x : Fin (n+1)) (hx : x∈S) (k : Fin (n+1))
          (near : Nat.dist x.val k.val≤2*r+1) : a k=splice W a 0 k := by
        have mem : k∈ball x (2*r+1) := by simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist] at near ⊢; omega
        simp [splice,collar x hx mem]
      have g := gap ω s t (splice W s 0) (splice W t 0) same
        (fun k hk => by by_cases w : k∈W <;> simp [splice,w,same k hk]) (agree s) (agree t)
      have entry (a : Config (n+1)) : X a a=((X a a).re:ℂ) := Complex.ext rfl (B.realH a a)
      change ‖(X-freeze W 0 X) s s-(X-freeze W 0 X) t t‖≤D ω
      simp only [Matrix.sub_apply,freeze_apply,implies_true,ite_true]
      rw [entry s,entry t,entry (splice W s 0),entry (splice W t 0)]
      simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      change |((X s s).re-(X t t).re)-((X _ _).re-(X _ _).re)|≤D ω at g
      convert g using 2
      ring
    · intro i hi
      obtain ⟨A,supp,bd⟩ := approx i ω
      exact (flip_freeze_error W (collar i hi (by simp [ball])) X A (supp.mono (collar i hi))).trans
        (mul_le_mul_of_nonneg_left bd (by norm_num))
  · rw [integral_add di (integrable_finsetSum _ fun i _ => integ i),integral_finsetSum _ (fun i _ => integ i)]
    simp only [v,integral_const_mul]
    have h := Finset.sum_le_sum (s := S) (fun i _ => mul_le_mul_of_nonneg_left (avg i) (by norm_num : (0:ℝ)≤2))
    rw [Finset.sum_const,nsmul_eq_mul] at h
    exact add_le_add mean (h.trans_eq (by unfold hoppingCollarCost; ring))

end BoundedMBL.FreeRotation
