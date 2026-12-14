import imbrie.ext.weak_link.Deterministic
import imbrie.ext.bounded_mbl.IslandSweep
import imbrie.ext.bounded_mbl.ScaleSecondSweep

/-! # Exact repair of the bonds surviving the second comparison -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ} {ι : Type} [Fintype ι]

def pad (m : ℕ) (S : Region L) := S.biUnion (fun j => ball j m)

theorem pad_interval {S : Region L} (hs : ∀ a∈S, ∀ b∈S, Finset.Icc a b ⊆ S) (m : ℕ) :
    ∀ a∈pad m S, ∀ b∈pad m S, Finset.Icc a b ⊆ pad m S := by
  intro a ha b hb z hz
  obtain ⟨x,hx,ax⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨y,hy,by'⟩ := Finset.mem_biUnion.mp hb
  by_cases l : z∈ball x m
  · exact Finset.mem_biUnion.mpr ⟨x,hx,l⟩
  by_cases r : z∈ball y m
  · exact Finset.mem_biUnion.mpr ⟨y,hy,r⟩
  have mem : z∈Finset.Icc x y := by
    obtain ⟨az,zb⟩ := Finset.mem_Icc.mp hz
    simp [ball] at ax by' l r
    apply Finset.mem_Icc.mpr
    change x.val≤z.val ∧ z.val≤y.val
    change a.val≤z.val at az; change z.val≤b.val at zb
    omega
  exact Finset.mem_biUnion.mpr ⟨z,hs _ hx _ hy mem,by simp [ball]⟩

theorem pad_card {S : Region L} (hs : ∀ a∈S, ∀ b∈S, Finset.Icc a b ⊆ S) (m : ℕ) :
    (pad m S).card ≤ S.card+2*m := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [pad]
  let a := S.min' hn
  let b := S.max' hn
  have inner := Finset.card_le_card (hs a (S.min'_mem hn) b (S.max'_mem hn))
  rw [Fin.card_Icc] at inner
  have outer : (pad m S).image Fin.val ⊆ Finset.Icc (a.val-m) (b.val+m) := by
    intro k mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨x,hx,near⟩ := Finset.mem_biUnion.mp hj
    have lo : a.val≤x.val := S.min'_le _ hx
    have hi : x.val≤b.val := S.le_max' _ hx
    simp [ball] at near
    apply Finset.mem_Icc.mpr; omega
  have bound := Finset.card_le_card outer
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at bound
  omega

/-- Transport through a controlled island rotation in the interval norm. -/
def islandTransport {S : Frame L} (c : Composition L)
    (ctrl : ∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X))
    (R : Interaction L ι) (m : ℕ) (len : ∀ k, c.blocksFun k ≤ m) : Interaction L ι := by
  have incl (F : Region L) : islandClosure c F ⊆ pad m F := by
    intro x hx
    obtain ⟨j,hj,eq⟩ := (Finset.mem_filter.mp hx).2
    apply Finset.mem_biUnion.mpr; refine ⟨j,hj,?_⟩
    by_contra far
    exact WeakLink.index_ne_of_notMem_ball c m m len le_rfl j x far eq
  exact {
    region := fun j => pad m (R.region j), term := fun j => inEigenbasis S (R.term j)
    supported := fun j => (ctrl _ (closure_closed c (R.region j)) _ ((R.supported j).mono
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hk,rfl⟩))).mono (incl _) }

theorem islandTransport_total {S : Frame L} (c : Composition L) (ctrl) (R : Interaction L ι) (m len) :
    (islandTransport (S := S) c ctrl R m len).total=inEigenbasis S R.total := by
  simp [islandTransport,Interaction.total,inEigenbasis,Finset.mul_sum,Finset.sum_mul]

omit [Fintype ι] in
theorem islandTransport_intervals {S : Frame L} (c : Composition L) (ctrl) (R : Interaction L ι) (m len)
    (ints : R.Intervals) : (islandTransport (S := S) c ctrl R m len).Intervals := by
  intro j nz; apply pad_interval (ints j _)
  intro z; apply nz; simp [islandTransport,z,inEigenbasis]

theorem islandTransport_bound_at {S : Frame L} (c : Composition L) (ctrl) (R : Interaction L ι) (m len)
    {μ b : ℝ} (hm : 0≤μ) (hb : 0≤b) (bound : R.Bounded μ b) (ints : R.Intervals) :
    (islandTransport (S := S) c ctrl R m len).Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  let E := islandTransport (S := S) c ctrl R m len
  change E.Bounded _ _
  intro i
  have mass := Interaction.touch_sum bound (ball i m)
  have size : ((ball i m).card:ℝ)≤2*m+1 := by exact_mod_cast MFI.card_ball_le i m
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass.trans (mul_le_mul_of_nonneg_right size hb)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
  by_cases hit : i∈pad m (R.region j)
  · obtain ⟨k,hk,ik⟩ := Finset.mem_biUnion.mp hit
    have meet : ¬Disjoint (ball i m) (R.region j) := Finset.not_disjoint_iff.mpr ⟨k,by simpa [ball,and_comm] using ik,hk⟩
    simp only [E,islandTransport,hit,ite_true,meet,ite_false,Interaction.weight,norm_inEigenbasis]
    by_cases z : R.term j=0
    · simp [z]
    rw [← mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    have sz := pad_card (ints j z) m
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hm
    exact_mod_cast (by omega : (pad m (R.region j)).card ≤ 2*m+(R.region j).card)
  · simp only [E,islandTransport,hit,ite_false]
    split_ifs <;> first | simp | exact mul_nonneg (Real.exp_pos _).le (Interaction.weight_nonneg ..)

theorem islandTransport_bound {S : Frame L} (c : Composition L) (ctrl) (R : Interaction L ι) (m len)
    {b : ℝ} (hb : 0≤b) (bound : R.Bounded 1 b) (ints : R.Intervals) :
    (islandTransport (S := S) c ctrl R m len).Bounded 1 (Real.exp (2*m)*((2*m+1)*b)) := by
  simpa only [one_mul] using islandTransport_bound_at c ctrl R m len zero_le_one hb bound ints

private theorem island_transport {S : Frame L} (c : Composition L)
    (ctrl : ∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X))
    (R : Interaction L ι) {b : ℝ} (hb : 0≤b) (bound : R.Bounded 1 b) (ints : R.Intervals)
    (m : ℕ) (len : ∀ k, c.blocksFun k ≤ m) :
    ∃ E : Interaction L ι, inEigenbasis S R.total=E.total ∧
      E.Intervals ∧ E.Bounded 1 (Real.exp (2*m)*((2*m+1)*b)) := by
  exact ⟨_,(islandTransport_total (S := S) c ctrl R m len).symm,
    islandTransport_intervals c ctrl R m len ints,islandTransport_bound c ctrl R m len hb bound ints⟩

/-- The exact island basis includes the exterior Ising bonds. When its
largest block has m sites, transporting an entire interval interaction
costs at most (2m+1) exp(2m) at weight one, independently of volume. -/
theorem repair_bounded_islands (T : Region L) (J Δ : ℝ) (ω : Disorder) (U : Frame L)
    (R : Interaction L ι) (form : inEigenbasis U (boxHam J Δ ω 0 L)=partialHam J Δ ω 0 T+R.total)
    {b : ℝ} (hb : 0≤b) (bound : R.Bounded 1 b) (ints : R.Intervals) :
    ∃ S : Frame L, (inEigenbasis S (partialHam J Δ ω 0 T)).IsDiag ∧
      ∀ m : ℕ, (∀ k, (islandPartition T).blocksFun k ≤ m) → ∃ E : Interaction L ι,
        inEigenbasis (S*U) (boxHam J Δ ω 0 L)=inEigenbasis S (partialHam J Δ ω 0 T)+E.total ∧
        E.Intervals ∧ E.Bounded 1 (Real.exp (2*m)*((2*m+1)*b)) := by
  let c := islandPartition T
  obtain ⟨S,diag,ctrl⟩ := partialHam_island_basis T J Δ ω 0 c (islandPartition_cuts T)
  refine ⟨S,diag,?_⟩
  intro m len
  obtain ⟨E,eq,ints',size⟩ := island_transport c ctrl R hb bound ints m len
  refine ⟨E,?_,ints',size⟩
  have comp (X : Op L) : inEigenbasis (S*U) X=inEigenbasis S (inEigenbasis U X) := by
    simp [inEigenbasis,mul_assoc]
  rw [comp,form,← eq]; simp [inEigenbasis,mul_add,add_mul]

/-- Four disjoint sites suffice for each guarded dimer, including the frozen
neighbours. The statement allows any number of dimers in an open chain. -/
theorem separated_dimer_blocks (T : Region L)
    (sep : ∀ j ∈ T, ∀ k ∈ T, j.val ≤ k.val+3 → k.val ≤ j.val+3 → j=k) :
    ∀ k, (islandPartition T).blocksFun k ≤ 4 := by
  let c := islandPartition T
  intro k
  let a := c.sizeUpTo k
  have right : a+c.blocksFun k ≤ L := by
    dsimp only [a]; rw [← c.sizeUpTo_succ']; exact c.sizeUpTo_le _
  by_contra long
  change ¬ c.blocksFun k ≤ 4 at long
  have witness (n : ℕ) (lo : a≤n) (hi : n≤a+3) :
      ∃ j ∈ T, j.val≤n+1 ∧ n≤j.val+1 := by
    have nv : n+1<L := by omega
    have same : c.index ⟨n,by omega⟩ = c.index ⟨n+1,nv⟩ :=
      ((HeavyTail.index_eq_iff c k _).mpr ⟨lo,by dsimp; omega⟩).trans
      ((HeavyTail.index_eq_iff c k _).mpr ⟨by dsimp; omega,by dsimp; omega⟩).symm
    have absent : ¬islandCut T n := fun h => (islandPartition_cuts T n nv).mpr h same
    simp only [islandCut,not_forall,not_or,not_lt] at absent
    obtain ⟨j,hj,_,l,r⟩ := absent
    exact ⟨j,hj,r,l⟩
  obtain ⟨j,hj,l,r⟩ := witness a le_rfl (by omega)
  obtain ⟨u,hu,lu,ru⟩ := witness (a+1) (by omega) (by omega)
  obtain ⟨v,hv,lv,rv⟩ := witness (a+2) (by omega) (by omega)
  obtain ⟨w,hw,lw,rw'⟩ := witness (a+3) (by omega) le_rfl
  obtain rfl := sep j hj u hu (by omega) (by omega)
  obtain rfl := sep j hj v hv (by omega) (by omega)
  obtain rfl := sep j hj w hw (by omega) (by omega)
  omega

/-- The guard spins and the seed's own support-size buffer fit in a
radius-six test footprint already bought at the first transition. -/
theorem dimer_buffer_paid (J Δ : ℝ) {d g : ℝ} (small : d≤g) (ω : Disorder) (j : Fin L)
    (fail : j ∈ failedMask J Δ d L ω) :
    let W := Finset.univ.filter (fun i : Fin L => j.val ≤ i.val+1 ∧ i.val≤j.val+2)
    ball j 6 ∈ firstFootprints (failedMask J Δ g L ω) ∧
      ∀ i ∈ W, ball i W.card ⊆ ball j 6 := by
  intro W
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,failedMask_mono J Δ small ω fail,rfl⟩),?_⟩
  have image : W.image Fin.val ⊆ Finset.Icc (j.val-1) (j.val+2) := by
    intro n hn; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨by omega,b⟩
  have sz := Finset.card_le_card image
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at sz
  intro i hi t ht
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
  simp [ball] at ht ⊢; omega

/-- Exact simultaneous strong repair after the finer comparison. On every
sample with separated surviving bonds the whole transported error is
quadratic with the same coefficient at all lengths and all dimer counts. -/
theorem second_separated_dimer_repair (ν C : ℝ) :
    ∃ j K : ℝ, 0<j ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤j → ∀ (L : ℕ) (ω : Disorder),
      let d := firstGap ν C/2
      let T := failedMask J Δ d L ω
      (∀ j ∈ T, ∀ k ∈ T, j.val ≤ k.val+3 → k.val ≤ j.val+3 → j=k) →
      ∃ (S : Frame L) (E : Interaction L (Region L ⊕ Region L)),
        (inEigenbasis S (partialHam J Δ ω 0 T)).IsDiag ∧
        inEigenbasis (S*sweepUnitary J Δ d ω) (boxHam J Δ ω 0 L) =
          inEigenbasis S (partialHam J Δ ω 0 T)+E.total ∧
        E.Intervals ∧ E.Bounded 1 (K*|J|^2) := by
  let d := firstGap ν C/2
  obtain ⟨j,k,hj,hk,run⟩ := regular_bare_start (η := 1) (half_pos (firstGap_pos ν C)) zero_lt_one
  refine ⟨j,Real.exp 8*9*k,hj,by positivity,?_⟩
  intro J Δ sm L ω _ T sep
  obtain ⟨_,form,hR,_⟩ := run J Δ sm L
  have f : inEigenbasis (sweepUnitary J Δ d ω) (boxHam J Δ ω 0 L) =
      partialHam J Δ ω 0 T+(sweepTail J Δ d ω).total := by
    rw [form]; congr 1
    change boxHam 0 Δ ω 0 L + (∑ j, if j ∈ T then cutBond J 0 j else 0) = _
    simp [partialHam]
  obtain ⟨S,hd,repair⟩ := repair_bounded_islands T J Δ ω _ _ f (by positivity) (hR ω).2 (hR ω).1
  obtain ⟨E,eq,ints,bd⟩ := repair 4 (separated_dimer_blocks T sep)
  refine ⟨S,E,hd,eq,ints,?_⟩
  convert bd using 1
  norm_num
  ring

/-- Bonds whose four-site guarded window is disjoint from every other such
window in the mask. The mask can also contain arbitrarily dense clusters. -/
def isolatedDimers (F : Region L) : Region L :=
  open Classical in F.filter fun j => ∀ k ∈ F, j.val ≤ k.val+3 → k.val ≤ j.val+3 → j=k

private theorem isolated_subset (F : Region L) : isolatedDimers F ⊆ F := Finset.filter_subset _ _

theorem remaining_pair_closed (F : Region L) (j : Fin L) (hj : j ∈ F \ isolatedDimers F) :
    BlockClosed (islandPartition (isolatedDimers F)) ((reservedPairs 1 F).region j) := by
  let T := isolatedDimers F
  let c := islandPartition T
  have far (u : Fin L) (hu : u∈T) : u.val+3<j.val ∨ j.val+3<u.val := by
    by_contra! h
    have eq := (Finset.mem_filter.mp hu).2 j (Finset.mem_sdiff.mp hj).1 (by omega) (by omega)
    exact (Finset.mem_sdiff.mp hj).2 (eq ▸ hu)
  have cut (n : ℕ) (l : j.val≤n+1) (r : n≤j.val+1) : islandCut T n := by
    intro u hu _; have := far u hu; omega
  intro b
  by_cases hit : Disjoint (HeavyTail.blockSites c b) ((reservedPairs 1 F).region j)
  · exact Or.inr hit
  obtain ⟨x,hx,xj⟩ := Finset.not_disjoint_iff.mp hit
  have xx := (HeavyTail.index_eq_iff c b x).mp (Finset.mem_filter.mp hx).2
  obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp xj).2
  apply Or.inl
  intro y hy
  have yy := (HeavyTail.index_eq_iff c b y).mp (Finset.mem_filter.mp hy).2
  have one : y=x := by
    by_contra ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | r
    · have nv : x.val-1+1<L := by omega
      have e := (islandPartition_cuts T _ nv).mpr (cut (x.val-1) (by omega) (by omega))
      apply e
      exact ((HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩).trans
        ((HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩).symm
    · have nv : x.val+1<L := by omega
      have e := (islandPartition_cuts T _ nv).mpr (cut x.val (by omega) (by omega))
      apply e
      exact ((HeavyTail.index_eq_iff c b _).mpr xx).trans
        ((HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩).symm
  exact one ▸ xj

/-- Work in the incoming first-sweep frame. Every isolated guarded dimer is
diagonalized on the current sample. The other surviving linear operators
remain on their original pairs and the entire incoming error is transported. -/
theorem dressed_isolated_dimer_step (F : Region L) (J Δ : ℝ) (ω : Disorder)
    (U : Frame L) (R : Interaction L ι)
    (form : inEigenbasis U (boxHam J Δ ω 0 L)=partialHam J Δ ω 0 F+R.total)
    {b : ℝ} (hb : 0≤b) (bound : R.Bounded 1 b) (intsR : R.Intervals) :
    let T := isolatedDimers F
    ∃ (S : Frame L) (B : Interaction L (Fin L)) (E : Interaction L ι),
        (inEigenbasis S (partialHam J Δ ω 0 T)).IsDiag ∧
        inEigenbasis (S*U) (boxHam J Δ ω 0 L) = inEigenbasis S (partialHam J Δ ω 0 T)+B.total+E.total ∧
        (∀ k, B.region k=(reservedPairs J F).region k ∧
          B.term k=if k∈F \ T then inEigenbasis S (cutBond J 0 k) else 0) ∧
        B.Bounded 1 (4*Real.exp 2*|J|) ∧ E.Intervals ∧ E.Bounded 1 (Real.exp 8*(9*b)) := by
  classical
  intro T
  let c := islandPartition T
  obtain ⟨S,hd,ctrl⟩ := partialHam_island_basis T J Δ ω 0 c (islandPartition_cuts T)
  have len := separated_dimer_blocks T (fun u hu v hv => (Finset.mem_filter.mp hu).2 v (isolated_subset F hv))
  let A := reservedPairs J (F \ T)
  let B : Interaction L (Fin L) := {
    region := A.region, term := fun k => inEigenbasis S (A.term k)
    supported := fun k => by
      by_cases h : k ∈ F \ T
      · exact ctrl _ (remaining_pair_closed F k h) _ (A.supported k)
      · simp only [A,reservedPairs,h,ite_false,inEigenbasis,mul_zero,zero_mul]
        exact fun _ _ _ => Commute.zero_right _ }
  obtain ⟨E,eq,ints,size⟩ := island_transport c ctrl _ hb bound intsR 4 len
  have decomp : partialHam J Δ ω 0 F=partialHam J Δ ω 0 T+A.total := by
    unfold partialHam
    rw [add_assoc]
    congr 1
    rw [show (∑ k ∈ F, cutBond J 0 k)=∑ k, if k∈F then cutBond J 0 k else 0 by
      rw [← Finset.sum_filter]; simp]
    change (∑ k, if k∈F then cutBond J 0 k else 0) = (∑ k ∈ T, cutBond J 0 k)+∑ k, if k∈F \ T then cutBond J 0 k else 0
    have sumT : (∑ k ∈ T, cutBond J 0 k)=∑ k, if k∈T then cutBond J 0 k else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [sumT,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases h : k∈T
    · simp [h,isolated_subset F h]
    · simp [h]
  refine ⟨S,B,E,hd,?_,?_,?_,ints,?_⟩
  · have comp (X : Op L) : inEigenbasis (S*U) X=
        inEigenbasis S (inEigenbasis U X) := by simp [inEigenbasis,mul_assoc]
    rw [comp,form,decomp,← eq]
    simp [B,Interaction.total,inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  · intro k; refine ⟨rfl,?_⟩
    change inEigenbasis S (if k∈F \ T then cutBond J 0 k else 0)=_
    split_ifs <;> simp [inEigenbasis]
  · intro i; simpa only [B,Interaction.weight,norm_inEigenbasis] using reservedPairs_bounded J (F \ T) i
  · simpa only [Nat.cast_ofNat,show (2:ℝ)*4=8 by norm_num,show (8:ℝ)+1=9 by norm_num] using size

end BoundedMBL
