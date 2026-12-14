import imbrie.ext.bounded_mbl.DressedIslandLaw
import imbrie.ext.bounded_mbl.SecondIslandRepair

/-! # Geometry and the scale-two law of the cores left after the dimer repair -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

def dressedCores (F : Region L) : Hulls L :=
  open Classical in
  let c := islandPartition F
  (Finset.univ.filter fun b : Fin c.length => 3≤c.blocksFun b ∧
    ∃ j ∈ F \ isolatedDimers F, c.index j=b).image (HeavyTail.blockSites c)

def dressedFootprints (F : Region L) := dressedCores F ∪ F.image (fun j => ball j 6)

theorem block_site_count (c : Composition L) (b : Fin c.length) :
    (HeavyTail.blockSites c b).card=c.blocksFun b := by
  have eq : HeavyTail.blockSites c b = Finset.univ.map (c.embedding b).toEmbedding := by
    ext i
    simp only [HeavyTail.blockSites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    rw [eq_comm,← c.mem_range_embedding_iff']; rfl
  simp [eq]

theorem block_interval (c : Composition L) (b : Fin c.length) :
    ∀ i∈HeavyTail.blockSites c b, ∀ j∈HeavyTail.blockSites c b, Finset.Icc i j ⊆ HeavyTail.blockSites c b := by
  intro i hi j hj t ht
  simp only [HeavyTail.blockSites,Finset.mem_filter,Finset.mem_univ,true_and,HeavyTail.index_eq_iff] at hi hj ⊢
  exact ⟨hi.1.trans (Finset.mem_Icc.mp ht).1,lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 hj.2⟩

theorem dressed_core_geometry (F : Region L) : CoreGeometry (dressedCores F) 3 := by
  refine ⟨?_,?_,?_⟩
  · rintro _ hm; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
    rw [block_site_count]; exact (Finset.mem_filter.mp hb).2.1
  · rintro _ hm; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hm; exact block_interval _ _
  · rintro _ hm _ hn ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hm; obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.disjoint_left.mpr fun _ hi hj => ne (congrArg _
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

private theorem same_guard_edge (F : Region L) (j : Fin L) (hj : j∈F) (valid : j.val+1<L)
    (n : ℕ) (hn : n+1<L) (lo : j.val≤n+1) (hi : n≤j.val+1) :
    (islandPartition F).index ⟨n,by omega⟩=(islandPartition F).index ⟨n+1,hn⟩ := by
  by_contra ne
  have := (islandPartition_cuts F n hn).mp ne j hj valid; omega

theorem remaining_pair_paid (F : Region L) (valid : ∀ j∈F,j.val+1<L) (j : Fin L)
    (hj : j∈F \ isolatedDimers F) :
    ∃ I ∈ dressedCores F, (reservedPairs 1 F).region j ⊆ I := by
  let c := islandPartition F
  let b := c.index j
  have jf := (Finset.mem_sdiff.mp hj).1
  have jv := valid j jf
  have more : 2<L := by
    by_contra! le
    apply (Finset.mem_sdiff.mp hj).2
    refine Finset.mem_filter.mpr ⟨jf,fun k hk _ _ => Fin.ext ?_⟩
    have := valid k hk; omega
  have edge := same_guard_edge F j jf jv j.val jv (by omega) (by omega)
  have jj : c.sizeUpTo b≤j.val ∧ j.val<c.sizeUpTo b+c.blocksFun b := (HeavyTail.index_eq_iff c b _).mp rfl
  have next := (HeavyTail.index_eq_iff c b _).mp edge.symm
  have length : 3≤c.blocksFun b := by
    by_cases z : j.val=0
    · have nv : j.val+1+1<L := by omega
      have h := same_guard_edge F j jf jv (j.val+1) nv (by omega) (by omega)
      have hh := (HeavyTail.index_eq_iff c b _).mp (h.symm.trans edge.symm)
      dsimp only at hh next; omega
    · have nv : j.val-1+1<L := by omega
      have h := same_guard_edge F j jf jv (j.val-1) nv (by omega) (by omega)
      have eq : (⟨j.val-1+1,nv⟩ : Fin L)=j := Fin.ext (by dsimp; omega)
      have hh := (HeavyTail.index_eq_iff c b _).mp (h.trans (congrArg c.index eq))
      dsimp only at hh next; omega
  refine ⟨_,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,length,j,hj,rfl⟩,rfl⟩,?_⟩
  intro k hk; obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hk).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(HeavyTail.index_eq_iff c b k).mpr
    ⟨jj.1.trans lo,by dsimp only at next; omega⟩⟩

private def coreBin (F : Disorder → Region L) (i : Fin L) (m : ℕ) :=
  {ω | ∃ b : Fin (islandPartition (F ω)).length, let c := islandPartition (F ω)
       3*m+2 ≤ c.blocksFun b ∧ c.blocksFun b ≤ 3*m+4 ∧ NearHull i (HeavyTail.blockSites c b)}

private theorem coreBin_law {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g) (i : Fin L) (m : ℕ) :
    let F := failedMask J Δ g L
    law (coreBin F i m) ≤ ENNReal.ofReal (12*m+17) * (2*(ENNReal.ofReal (3*firstBondRate))^m) := by
  intro F; let c := fun ω => islandPartition (F ω)
  let bad := fun j : Fin L => {ω | ¬HeavyTail.blockSites (c ω) ((c ω).index j) ⊆ ball j (3*m)}
  have incl : coreBin F i m ⊆ ⋃ j ∈ ball i (6*m+8),bad j := by
    rintro ω ⟨b,lo,hi,t,ht,near⟩
    let a := (c ω).sizeUpTo b
    let n := (c ω).blocksFun b
    change 3*m+2≤n at lo; change n≤3*m+4 at hi
    have right : a+n≤L := by dsimp only [a,n]; rw [← (c ω).sizeUpTo_succ']; exact (c ω).sizeUpTo_le _
    let x : Fin L := ⟨a,by omega⟩
    let y : Fin L := ⟨a+3*m+1,by omega⟩
    have xx : (c ω).index x=b := (HeavyTail.index_eq_iff _ _ _).mpr ⟨le_rfl,by change a<a+n; omega⟩
    have yy : (c ω).index y=b := (HeavyTail.index_eq_iff _ _ _).mpr ⟨by dsimp [a,y]; omega,by change a+3*m+1<a+n; omega⟩
    have tt : a ≤ t.val ∧ t.val<a+n := (HeavyTail.index_eq_iff (c ω) b t).mp (Finset.mem_filter.mp ht).2
    change i∈ball t (HeavyTail.blockSites (c ω) b).card at near
    rw [block_site_count] at near
    have nt := (Finset.mem_filter.mp near).2
    change t.val ≤ i.val+n ∧ i.val≤t.val+n at nt
    refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change i.val≤a+(6*m+8); omega,by change a ≤ i.val+(6*m+8); omega⟩
    · intro sub
      have far := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yy.trans xx.symm⟩); simp [ball,x,y] at far
  refine (measure_mono incl).trans ((measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum
    fun j _ => guarded_island_radius_of_box_bound boxes j m).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]; apply ENNReal.ofReal_le_ofReal
  exact_mod_cast (by have := MFI.card_ball_le i (6*m+8); omega : (ball i (6*m+8)).card ≤12*m+17)

/-- The radius-six windows cover short guarded components. Larger guarded
components pay from their own size bin. The sum fits the second risk slot. -/
theorem dressed_footprint_law_of_box_bound {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => dressedFootprints (failedMask J Δ g L ω)) i M)
      ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) := by
  classical
  let F := failedMask J Δ g L
  let W := fun ω => (F ω).image (fun j => ball j 6)
  let E := fun t : ℕ => {ω | ω ∈ coreBin F i (t+1) ∧ M<2*Real.exp (4*(3*((t:ℝ)+1)+4))}
  have incl : hullEvent (geometricSchedule J) (fun ω => dressedFootprints (F ω)) i M ⊆
      hullEvent (geometricSchedule J) W i M ∪ ⋃ t, E t := by
    rintro ω ⟨I,hI,near,price⟩
    rcases Finset.mem_union.mp hI with core | w
    · let c := islandPartition (F ω)
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp core
      let n := c.blocksFun b
      have card : (HeavyTail.blockSites c b).card=n := block_site_count _ _
      obtain ⟨_,j,hj,idx⟩ := (Finset.mem_filter.mp hb).2
      by_cases small : n≤4
      · left
        have jd := (HeavyTail.index_eq_iff c b j).mp idx
        have sub : HeavyTail.blockSites c b ⊆ ball j 6 := by
          intro x hx; have xx := (HeavyTail.index_eq_iff c b x).mp (Finset.mem_filter.mp hx).2
          change c.blocksFun b≤4 at small
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
        obtain ⟨k,hk,nk⟩ := near
        have sz := Finset.card_le_card sub
        refine ⟨_,Finset.mem_image.mpr ⟨j,(Finset.mem_sdiff.mp hj).1,rfl⟩,
          ⟨k,sub hk,?_⟩,price.trans_le ?_⟩
        · obtain ⟨a,z⟩ := (Finset.mem_filter.mp nk).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.trans (Nat.add_le_add_left sz _),z.trans (Nat.add_le_add_left sz _)⟩
        · simp only [Schedule.weight,geometricSchedule,div_one,Real.rpow_one]
          gcongr
      · right
        let t := (n-5)/3
        have lo : 3*(t+1)+2≤n := by dsimp [t]; omega
        have hi : n≤3*(t+1)+4 := by dsimp [t]; omega
        refine Set.mem_iUnion.mpr ⟨t,⟨b,lo,hi,near⟩,price.trans_le ?_⟩
        simp only [Schedule.weight,geometricSchedule,div_one,Real.rpow_one,Nat.cast_mul,Nat.cast_ofNat]
        gcongr; exact_mod_cast card.le.trans hi
    · exact Or.inl ⟨I,w,near,price⟩
  have pos : 0<M := by linarith
  have qpos : 0≤firstBondRate := by unfold firstBondRate; positivity
  have ratio : 29*(3*firstBondRate)*Real.exp 28 ≤ 1/64 := by
    unfold firstBondRate
    rw [show (80:ℝ)=28+52 by norm_num,Real.exp_add]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (52:ℝ)) (Real.exp_pos 28).le,Real.exp_pos (28:ℝ)]
  have each (t : ℕ) : law (E t) ≤ ENNReal.ofReal (1/(16*M))*(1/2)^t := by
    let m := t+1
    by_cases h : M<2*Real.exp (4*(3*((t:ℝ)+1)+4))
    · have mass : law (E t) ≤ ENNReal.ofReal ((12*m+17)*(2*(3*firstBondRate)^m)) := by
        apply (measure_mono (t := coreBin F i m) (fun _ hw => hw.1)).trans
        simpa only [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤12*m+17),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (show 0≤3*firstBondRate by positivity)] using coreBin_law boxes i m
      have count (k : ℕ) : 12*(k+1)+17≤29^(k+1) := by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      have fee : M ≤ 2*(Real.exp 28)^m := by
        rw [← Real.exp_nat_mul]; apply h.le.trans
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        simp [m]; linarith
      have calc' : ((12*(m:ℝ)+17)*(2*(3*firstBondRate)^m))*M ≤ (1/16:ℝ)*(1/2)^t := by
        calc
          _ ≤ (29:ℝ)^m*(2*(3*firstBondRate)^m)*(2*(Real.exp 28)^m) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast count t) (by positivity)) fee pos.le (by positivity)
          _ = 4*(29*(3*firstBondRate)*Real.exp 28)^m := by simp only [mul_pow]; ring
          _ ≤ 4*(1/64:ℝ)^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio _) (by norm_num)
          _ ≤ _ := by
            rw [show m=t+1 from rfl,pow_succ]
            nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/64) (by norm_num : (1:ℝ)/64≤1/2) t]
      apply mass.trans
      rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by norm_num [ENNReal.ofReal_div_of_pos],
        ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      convert (le_div_iff₀ pos).mpr calc' using 1
      ring
    · have eq : E t=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ e => h e.2)
      simp [eq]
  apply (measure_mono incl).trans ((measure_union_le ..).trans _)
  have series := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum each)
  rw [ENNReal.tsum_mul_left,show (1/2:ℝ≥0∞)=2⁻¹ by rw [one_div],ENNReal.tsum_geometric_two] at series
  apply (add_le_add (dimer_window_law_of_box_bound boxes le_rfl i M hm) series).trans_eq
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity [Real.rpow_nonneg pos.le (-1)]) (by positivity),Real.rpow_neg_one]
  congr 1; ring

theorem dressed_footprint_law {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => dressedFootprints (failedMask J Δ (firstGap ν C) L ω)) i M)
      ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) :=
  dressed_footprint_law_of_box_bound (firstBoxBound_of_lla lla hν) i M hm

end BoundedMBL
