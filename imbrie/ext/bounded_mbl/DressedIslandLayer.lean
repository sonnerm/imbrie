import imbrie.ext.bounded_mbl.DressedIslandResponse
import imbrie.ext.bounded_mbl.DressedIslandHulls

/-! # Recorded guarded seeds and exterior locality of the second rotation -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

private theorem guard_bounds (F : Region L) (j : Fin L) (hj : j∈isolatedDimers F) (t : Fin L)
    (eq : (islandPartition (isolatedDimers F)).index t=(islandPartition (isolatedDimers F)).index j) :
    j.val ≤ t.val+1 ∧ t.val≤j.val+2 := by
  let T := isolatedDimers F; let c := islandPartition T; let b := c.index j
  have jj := (HeavyTail.index_eq_iff c b j).mp rfl
  have tt := (HeavyTail.index_eq_iff c b t).mp eq
  have inside (n : ℕ) (hn : n+1<L) (lo : c.sizeUpTo b≤n) (hi : n+1<c.sizeUpTo b+c.blocksFun b) :
      ∃ k∈T, k.val≤n+1 ∧ n≤k.val+1 := by
    have same : c.index ⟨n,by omega⟩=c.index ⟨n+1,hn⟩ :=
      ((HeavyTail.index_eq_iff c b _).mpr ⟨lo,by dsimp; omega⟩).trans
      ((HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,hi⟩).symm
    have bad : ¬islandCut T n := fun h => (islandPartition_cuts T n hn).mpr h same
    simp only [islandCut,not_forall,not_or,not_lt] at bad
    obtain ⟨k,hk,_,l,r⟩ := bad; exact ⟨k,hk,r,l⟩
  constructor
  · by_contra! h
    obtain ⟨k,hk,a,z⟩ := inside (j.val-2) (by omega) (by omega) (by omega)
    have same := (Finset.mem_filter.mp hj).2 k (Finset.mem_filter.mp hk).1 (by omega) (by omega)
    subst k; omega
  · by_contra! h
    obtain ⟨k,hk,a,z⟩ := inside (j.val+2) (by omega) (by omega) (by omega)
    have same := (Finset.mem_filter.mp hj).2 k (Finset.mem_filter.mp hk).1 (by omega) (by omega)
    subst k; omega

private abbrev Labels (F : Region L) :=
  {b : Fin (islandPartition (isolatedDimers F)).length // activeBlock (isolatedDimers F) b}

private def labels (F : Region L) (l : List (Fin (islandPartition (isolatedDimers F)).length)) : List (Labels F) :=
  open Classical in l.filterMap fun b => if h : activeBlock (isolatedDimers F) b then some ⟨b,h⟩ else none

private def dimerRecord (F : Region L) (J Δ : ℝ) (ω : Disorder) (b : Labels F) : CoreRepair L :=
  let T := isolatedDimers F; let c := islandPartition T
  { footprint := ball b.property.choose 6
    seed := ⟨HeavyTail.blockSites c b.val, blockGate T J Δ ω b.val,(gate_spec T J Δ ω b.val).1.support⟩
    shells := [] }

def dimerRepairs (F : Region L) (J Δ : ℝ) (ω : Disorder) :=
  (labels F (List.finRange _)).map (dimerRecord F J Δ ω)

theorem dimer_layer_profile (F : Region L) (J Δ : ℝ) (ω : Disorder) (σ : ℝ) :
    let v : RepairLayer L := ⟨1,dressedFootprints F,dimerRepairs F J Δ ω⟩
    v.rotation=dimerFrame F J Δ ω ∧ v.Profile σ := by
  classical
  intro v
  let T := isolatedDimers F; let c := islandPartition T
  have eq (l : List (Fin c.length)) :
      (((labels F l).map (dimerRecord F J Δ ω)).map CoreRepair.rotation).prod=(l.map (blockGate T J Δ ω)).prod := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : activeBlock T a
      · simpa only [labels,List.filterMap_cons,h,dite_eq_left,List.map_cons,List.prod_cons,
          dimerRecord,CoreRepair.rotation,List.map_nil,List.prod_nil,one_mul,T] using
          congrArg (blockGate T J Δ ω a * ·) ih
      · simp only [labels,List.filterMap_cons,h,List.map_cons,List.prod_cons,T] at ih ⊢
        rw [show blockGate (isolatedDimers F) J Δ ω a=1 by simp [blockGate,h,T],one_mul]; exact ih
  refine ⟨eq _,?_,?_⟩
  · intro I hi
    rcases Finset.mem_union.mp hi with core|win
    · exact (dressed_core_geometry F).intervals _ core
    · exact first_footprint_intervals F I (Finset.mem_union_right _ win)
  · intro rec mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    let j := b.property.choose
    have hj : j∈T := b.property.choose_spec.1
    have idx : c.index j=b.val := b.property.choose_spec.2
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,(Finset.mem_filter.mp hj).1,rfl⟩),?_,by simp [dimerRecord],by simp [dimerRecord]⟩
    intro t ht z hz
    have pair := guard_bounds F j hj t ((Finset.mem_filter.mp ht).2.trans idx.symm)
    have size : (HeavyTail.blockSites c b.val).card≤4 := (block_site_count c b.val).le.trans (dimer_lengths F b.val)
    change z ∈ ball t (HeavyTail.blockSites c b.val).card at hz
    change z ∈ ball j 6
    simp [ball] at hz ⊢; omega

theorem dimer_layer_measurable (J Δ g : ℝ) :
    LayerMeasurable (fun ω => (⟨1,dressedFootprints (failedMask J Δ g L ω),
      dimerRepairs (failedMask J Δ g L ω) J Δ ω⟩ : RepairLayer L)) where
  geometry := by
    intro d
    simp only [RepairLayer.geometryCode,dimerRepairs,List.map_map,Function.comp_def,dimerRecord,List.map_nil]
    exact measurable_mask_property J Δ g (fun F => (dressedFootprints F,
      (labels F (List.finRange _)).map (fun b => (ball b.property.choose 6,
        HeavyTail.blockSites (islandPartition (isolatedDimers F)) b.val,([] : List (Region L)))))=d)
  gates := by
    intro n s t
    apply measurable_mask_switch J Δ g (fun F ω => (((RepairLayer.gates
      (⟨1,dressedFootprints F,dimerRepairs F J Δ ω⟩ : RepairLayer L))[n]?).getD 1).val s t)
    intro F
    cases n with
    | zero => exact measurable_const
    | succ n =>
      let l := labels F (List.finRange _)
      have eq (ω : Disorder) : (dimerRepairs F J Δ ω).flatMap (fun b => b.seed.gate :: b.shells.map ShellGate.gate) =
          l.map (fun b => blockGate (isolatedDimers F) J Δ ω b.val) := by
        change (l.map (dimerRecord F J Δ ω)).flatMap _=l.map _
        generalize l=ls
        induction ls with
        | nil => rfl
        | cons k ls ih =>
          simp only [List.map_cons,List.flatMap_cons,dimerRecord,List.map_nil,List.cons_append,List.nil_append]
          exact congrArg (List.cons _) ih
      simp only [RepairLayer.gates,List.getElem?_cons_succ,eq,List.getElem?_map]
      cases h : l[n]? with
      | none => exact measurable_const
      | some b => exact (measurable_subtype_coe.comp (gate_measurable (isolatedDimers F) J Δ b.val)).eval_matrix

/-- If the spin belongs to an active block its whole seed support is
already covered at the radius used by the exterior estimate. -/
theorem dressed_exterior_increment (F : Region L) (J Δ : ℝ) (ω : Disorder)
    (A : Interaction L (Fin L)) (U : Frame L) (unit : U.val=exp A.total)
    (skew : star A.total= -A.total) (ints : A.Intervals) (bound : A.Bounded 4 spinBudget)
    (i : Fin L) (a : Fin 3) (r : ℕ) (clear : ClearAt (dressedFootprints F) i r) :
    Real.exp r*increment U (dimerFrame F J Δ ω * U) i a r ≤ 1/4 := by
  classical
  let T := isolatedDimers F; let c := islandPartition T
  let b := c.index i; let S := dimerFrame F J Δ ω
  let W := HeavyTail.blockSites c b
  let Y := lbit S i a
  have comp : lbit (S*U) i a=star U.val*Y*U.val := by simp [lbit,Y,mul_assoc]
  by_cases active : activeBlock T b
  · obtain ⟨j,hj,hb⟩ := active
    have hi : i∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have sub : W ⊆ ball j 6 := by
      intro t ht
      have g := guard_bounds F j hj t ((Finset.mem_filter.mp ht).2.trans hb.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
    have big := clear (ball j 6) (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,(Finset.mem_filter.mp hj).1,rfl⟩)) ⟨i,sub hi,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩
    have fee : 4*W.card≤r := le_trans (Nat.mul_le_mul_left 4 (Finset.card_le_card sub)) big
    have sp : MFI.SupportedOn W Y := lbit_supported_of_blocks c S (islandFrame_spec T J Δ ω).2.1 i a
    let B : Interaction L (Region L) := {
      region := fun _ => W, term := fun P => if P=∅ then Y else 0,
      supported := fun _ => by split_ifs; exact sp; exact fun _ _ _ => Commute.zero_right _ }
    have expY : Interaction.ObservableExpansion i 4 (Real.exp (4*W.card)*‖Y‖) Y := by
      refine ⟨B,by simp [B,Interaction.total],fun _ _ => block_interval c b,fun _ _ => hi,?_⟩
      unfold Interaction.totalMass; rw [Finset.sum_eq_single ∅]
      · simp [B,Interaction.weight]
      · intro P _ ne; simp [B,Interaction.weight,ne]
      · simp
    have tiny : 0 ≤ spinBudget := by unfold spinBudget; positivity
    have sm : spinBudget ≤ 1/2 := by
      unfold spinBudget; apply (div_le_iff₀ (by positivity)).mpr
      linarith only [Real.add_one_le_exp (4:ℝ)]
    have dressed := (frameProduct_expansion (fun _ => A) (fun _ => U) (fun _ => spinBudget) 1 expY
      (fun _ _ => ints) (fun _ _ => tiny) (fun _ _ => bound) (fun _ _ => unit) (fun _ _ => skew)
      (by simp; linarith)).weaken (show 3≤4-2*∑ _k ∈ Finset.range 1,spinBudget by simp; linarith)
    have ent : Interaction.ObservableExpansion i 3 (Real.exp (4*W.card)*‖Y‖) (lbit (S*U) i a) := by
      rw [comp]; simpa [frameProduct] using dressed
    have newtail := ent.lbit_tail (by norm_num) r
    have nt : Real.exp r*tail (S*U) i a r≤1/8 := by
      apply (mul_le_mul_of_nonneg_left newtail (Real.exp_pos _).le).trans
      have ny := WeakLink.norm_lbit_le_one S i a
      have ew : Real.exp (4*(W.card:ℝ)-2*r) ≤ Real.exp (-4) := by
        apply Real.exp_le_exp.mpr
        have nn : 1≤W.card := Finset.card_pos.mpr ⟨i,hi⟩
        exact_mod_cast (by omega : (4:ℤ)*W.card-2*r ≤ -4)
      calc
        _ = 2*Real.exp (4*W.card-2*r)*‖Y‖ := by
          rw [show 4*(W.card:ℝ)-2*r=r+(-3*r)+(4*W.card) by ring,Real.exp_add,Real.exp_add]; ring
        _ ≤ 2*Real.exp (-4)*1 := mul_le_mul (mul_le_mul_of_nonneg_left ew (by norm_num)) ny (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Real.exp_neg,mul_one,← div_eq_mul_inv]; apply (div_le_iff₀ (Real.exp_pos _)).mpr
          have ex : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
          have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ex 4
          rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
    have old := small_spin_tail A U unit skew ints bound i a r
    have inc : increment U (S*U) i a r ≤ tail (S*U) i a r+tail U i a r := by
      simp only [increment,tail,MFI.opNorm_eq,Anderson.localize_sub]
      convert norm_sub_le (lbit (S*U) i a-localize (ball i r) (lbit (S*U) i a))
        (lbit U i a-localize (ball i r) (lbit U i a)) using 2
      abel
    exact (mul_le_mul_of_nonneg_left inc (Real.exp_pos _).le).trans (by rw [mul_add]; linarith only [nt,old])
  · have all (l : List (Fin c.length)) :
        Commute (siteOp i (pauli a)) ((l.map (blockGate T J Δ ω)).prod.val) := by
      induction l with
      | nil => exact Commute.one_right _
      | cons d l ih =>
        apply Commute.mul_right _ ih
        by_cases eq : d=b
        · subst d; rw [show blockGate T J Δ ω b=1 by simp [blockGate,active]]; exact Commute.one_right _
        · exact (gate_spec T J Δ ω d).1.support i (fun h => eq (Finset.mem_filter.mp h).2.symm) _
    have comm : Commute (siteOp i (pauli a)) S.val := all _
    have fix : Y=siteOp i (pauli a) := by
      change star S.val*(siteOp i (pauli a))*S.val=_
      rw [Matrix.mul_assoc,comm.eq,← Matrix.mul_assoc,show star S.val*S.val=1 from Unitary.coe_star_mul_self S,one_mul]
    change Real.exp r*increment U (S*U) i a r≤_
    simp [increment,comp,fix,localize_zero,← show star U.val*(siteOp i (pauli a))*U.val=lbit U i a from rfl]

end BoundedMBL
