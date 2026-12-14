import imbrie.ext.bounded_mbl.ScaleBase
import imbrie.ext.bounded_mbl.IslandLaw
import imbrie.ext.bounded_mbl.SecondBoxLaw

/-! # Components containing the failed physical tests -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

/-- The centers whose physical boxes fail at the second threshold. -/
def secondBoxMask (J Δ g : ℝ) (L p : ℕ) (ω : Disorder) : Region L :=
  open Classical in Finset.univ.filter fun j =>
    ¬ BoxSep J Δ ω (residualStart j p) (residualLength j p) g

theorem measurable_secondBoxMask_property (J Δ g : ℝ) (p : ℕ) (P : Region L → Prop) :
    MeasurableSet {ω | P (secondBoxMask J Δ g L p ω)} := by
  classical
  have entry (j : Fin L) : MeasurableSet {ω | j ∈ secondBoxMask J Δ g L p ω} := by
    simpa only [secondBoxMask,Finset.mem_filter,Finset.mem_univ,true_and] using
      measurable_not_boxSep J Δ g (residualStart j p) (residualLength j p)
  have fiber (B : Region L) : MeasurableSet {ω | secondBoxMask J Δ g L p ω = B} := by
    have eq : {ω | secondBoxMask J Δ g L p ω = B} =
        ⋂ j : Fin L, {ω | j ∈ secondBoxMask J Δ g L p ω ↔ j ∈ B} := by ext; simp [Finset.ext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ B
    · simpa [hj] using entry j
    · simp only [hj,iff_false]
      exact (entry j).compl
  let good := Finset.univ.filter P
  have eq : {ω | P (secondBoxMask J Δ g L p ω)} =
      ⋃ B ∈ good, {ω | secondBoxMask J Δ g L p ω = B} := by ext; simp [good]
  rw [eq]
  exact MeasurableSet.biUnion good.countable_toSet fun B _ => fiber B

/-- The physical comparison reads only the sites of its clipped window. -/
theorem secondBoxSep_congr (J Δ g : ℝ) (p : ℕ) (j : Fin L) {ω η : Disorder}
    (same : ∀ i ∈ ball j (p+1), ω i.val = η i.val) :
    BoxSep J Δ ω (residualStart j p) (residualLength j p) g ↔
      BoxSep J Δ η (residualStart j p) (residualLength j p) g := by
  have eq : boxHam J Δ ω (residualStart j p) (residualLength j p) =
      boxHam J Δ η (residualStart j p) (residualLength j p) := by
    unfold boxHam chainHam
    apply Finset.sum_congr rfl
    intro t _
    have ht := t.isLt
    dsimp [residualLength,residualStart] at ht
    let i : Fin L := ⟨residualStart j p+t.val,by dsimp [residualStart]; omega⟩
    have hi : i ∈ ball j (p+1) := by simp [ball,i,residualStart]; omega
    dsimp only
    rw [show ω (residualStart j p+t.val) = η (residualStart j p+t.val) from same i hi]
  unfold BoxSep boxEig
  simp_rw [eq]

private def newEdges (R : ℕ) (j : Fin L) := Finset.Ico (j.val-R) (j.val+R)
private def oldEdges (j : Fin L) := Finset.Ico (j.val-1) (j.val+2)

/-- Cut every edge not internal to a guarded old pair or to a new window. -/
def secondBoxCut (F B : Region L) (R k : ℕ) : Prop :=
  islandCut F k ∧ ∀ j ∈ B, k ∉ newEdges R j

def secondBoxPartition (F B : Region L) (R : ℕ) : Composition L :=
  (WeakLink.exists_composition_of_cuts L (secondBoxCut F B R)).choose

theorem secondBoxPartition_cuts (F B : Region L) (R k : ℕ) (hk : k+1<L) :
    (secondBoxPartition F B R).index ⟨k,by omega⟩ ≠
      (secondBoxPartition F B R).index ⟨k+1,hk⟩ ↔ secondBoxCut F B R k :=
  (WeakLink.exists_composition_of_cuts L _).choose_spec.1 k hk

theorem secondBox_block_site_count (c : Composition L) (b : Fin c.length) :
    (HeavyTail.blockSites c b).card=c.blocksFun b := by
  have eq : HeavyTail.blockSites c b = Finset.univ.map (c.embedding b).toEmbedding := by
    ext i
    simp only [HeavyTail.blockSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [eq_comm, ← c.mem_range_embedding_iff']
    rfl
  simp [eq]

/-- The fused components of size at least three. -/
def secondBoxCores (F B : Region L) (R : ℕ) : Hulls L :=
  let c := secondBoxPartition F B R
  (Finset.univ.filter fun b : Fin c.length => 3 ≤ c.blocksFun b).image (HeavyTail.blockSites c)

theorem secondBoxCore_geometry (F B : Region L) (R : ℕ) : CoreGeometry (secondBoxCores F B R) 3 := by
  refine ⟨?_,?_,?_⟩
  · intro I hI
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hI
    rw [secondBox_block_site_count]
    exact (Finset.mem_filter.mp hb).2
  · intro I hI
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hI
    intro i hi j hj t ht
    simp only [HeavyTail.blockSites, Finset.mem_filter, Finset.mem_univ, true_and,
      HeavyTail.index_eq_iff] at hi hj ⊢
    exact ⟨hi.1.trans (Finset.mem_Icc.mp ht).1, lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 hj.2⟩
  · intro I hI Q hQ ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.disjoint_left.mpr fun _ hi hj => ne (congrArg _
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

private theorem index_eq_of_uncut (F B : Region L) (R : ℕ) {x y : Fin L}
    (h : ∀ k, min x.val y.val ≤ k → k < max x.val y.val → ¬secondBoxCut F B R k) :
    (secondBoxPartition F B R).index x = (secondBoxPartition F B R).index y := by
  let c := secondBoxPartition F B R
  have ordered (a b : Fin L) (hab : a.val ≤ b.val)
      (no : ∀ k, a.val ≤ k → k < b.val → ¬secondBoxCut F B R k) : c.index a = c.index b := by
    have step (m : ℕ) (hm : a.val+m ≤ b.val) : c.index a = c.index ⟨a.val+m,by omega⟩ := by
      induction m with
      | zero => rfl
      | succ m ih =>
        refine (ih (by omega)).trans ?_
        by_contra ne
        exact no _ (by omega) (by omega) ((secondBoxPartition_cuts _ _ _ _ (by omega)).mp ne)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hab
    exact (Fin.ext hm : b = ⟨a.val+m,by omega⟩) ▸ step m (by omega)
  rcases le_total x.val y.val with xy | yx
  · exact ordered x y xy (by simpa [min_eq_left xy,max_eq_right xy] using h)
  · exact (ordered y x yx (by simpa [min_eq_right yx,max_eq_left yx] using h)).symm

private theorem new_index (F B : Region L) {R : ℕ} {j x : Fin L} (hj : j ∈ B) (hx : x ∈ ball j R) :
    (secondBoxPartition F B R).index x = (secondBoxPartition F B R).index j := by
  apply index_eq_of_uncut
  intro k hlo hhi hc
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hc.2 j hj (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

private theorem old_index (F B : Region L) {R : ℕ} {j x : Fin L} (hj : j ∈ F)
    (hv : j.val+1<L) (lo : j.val≤x.val+1) (hi : x.val≤j.val+2) :
    (secondBoxPartition F B R).index x = (secondBoxPartition F B R).index j := by
  apply index_eq_of_uncut
  intro k hlo hhi hc
  have := hc.1 j hj hv
  omega

/-- Every radius-`r` source at a failed new center belongs to a single core.
At least three sites are needed for the scale-three minimum core size. -/
theorem secondBoxCore_covers (F B : Region L) {R r : ℕ} (hL : 3 ≤ L) (hR : 2 ≤ R)
    (hr : r ≤ R) {j : Fin L} (hj : j ∈ B) : ∃ I ∈ secondBoxCores F B R, ball j r ⊆ I := by
  let c := secondBoxPartition F B R
  let b := c.index j
  have sub : ball j R ⊆ HeavyTail.blockSites c b := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,new_index F B hj hx⟩
  let a := min j.val (L-3)
  let x : Fin L := ⟨a,by dsimp [a]; omega⟩
  let y : Fin L := ⟨a+2,by dsimp [a]; omega⟩
  have hx : x ∈ ball j R := by simp [ball,x,a]; omega
  have hy : y ∈ ball j R := by simp [ball,y,a]; omega
  have lo := (HeavyTail.index_eq_iff c b x).mp (Finset.mem_filter.mp (sub hx)).2
  have hi := (HeavyTail.index_eq_iff c b y).mp (Finset.mem_filter.mp (sub hy)).2
  have large : 3 ≤ c.blocksFun b := by dsimp only [x,y] at lo hi; omega
  refine ⟨_,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩,rfl⟩,?_⟩
  exact (MBL.LightCone.ball_subset_ball (by simpa using hr)).trans sub

/-- If both endpoints have no nearby fused core, their second-box decisions agree. -/
theorem secondBoxMask_eq_on_clear (J Δ g : ℝ) (p R : ℕ) (hL : 3≤L) (hR : 2≤R) (hp : p+1≤R)
    (F : Disorder → Region L) (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ secondBoxCores (F (Function.update ω i.val x))
      (secondBoxMask J Δ g L p (Function.update ω i.val x)) R, ¬NearHull i I)
    (hy : ∀ I ∈ secondBoxCores (F (Function.update ω i.val y))
      (secondBoxMask J Δ g L p (Function.update ω i.val y)) R, ¬NearHull i I) :
    secondBoxMask J Δ g L p (Function.update ω i.val x) =
      secondBoxMask J Δ g L p (Function.update ω i.val y) := by
  classical
  let B := secondBoxMask J Δ g L p
  let atField := Function.update ω i.val
  ext j
  by_cases h : i ∈ ball j (p+1)
  · have absent (z : ℝ) (clear : ∀ I ∈ secondBoxCores (F (atField z)) (B (atField z)) R, ¬NearHull i I) :
        j ∉ B (atField z) := by
      intro hj
      obtain ⟨I,hI,cover⟩ := secondBoxCore_covers (F (atField z)) (B (atField z)) hL hR hp hj
      exact clear I hI ⟨i,cover h,by simp [ball]⟩
    simpa only [B,atField] using (iff_of_false (absent x hx) (absent y hy))
  · have equal := secondBoxSep_congr J Δ g p j (ω := atField x) (η := atField y) (by
      intro k hk
      have ne : k.val ≠ i.val := fun e => h (Fin.ext e ▸ hk)
      simp [atField,Function.update_of_ne ne])
    simpa only [secondBoxMask,Finset.mem_filter,Finset.mem_univ,true_and,atField] using not_congr equal

/-- A fused component contains each old guarded core it meets. -/
theorem secondBoxCore_covers_old (F B : Region L) (R : ℕ) (b : Fin (islandPartition F).length)
    (large : 3 ≤ (islandPartition F).blocksFun b) :
    ∃ Q ∈ secondBoxCores F B R, HeavyTail.blockSites (islandPartition F) b ⊆ Q := by
  let d := islandPartition F
  let c := secondBoxPartition F B R
  have right : d.sizeUpTo b+d.blocksFun b≤L := by
    rw [← d.sizeUpTo_succ']; exact d.sizeUpTo_le _
  let j : Fin L := ⟨d.sizeUpTo b,by change 3≤d.blocksFun b at large; omega⟩
  change 3≤d.blocksFun b at large
  have hj : d.index j=b := (HeavyTail.index_eq_iff d b j).mpr ⟨le_rfl,by dsimp [j]; omega⟩
  let e := c.index j
  have sub : HeavyTail.blockSites d b ⊆ HeavyTail.blockSites c e := by
    intro x hx
    have xi := (HeavyTail.index_eq_iff d b x).mp (Finset.mem_filter.mp hx).2
    have ji := (HeavyTail.index_eq_iff d b j).mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,index_eq_of_uncut F B R ?_⟩
    intro k hlo hhi hc
    have hk : k+1<L := by omega
    have left := (HeavyTail.index_eq_iff d b (⟨k,by omega⟩ : Fin L)).mpr ⟨by change d.sizeUpTo b≤k; omega,by change k<d.sizeUpTo b+d.blocksFun b; omega⟩
    have right := (HeavyTail.index_eq_iff d b (⟨k+1,hk⟩ : Fin L)).mpr
      ⟨by change d.sizeUpTo b≤k+1; omega,by change k+1<d.sizeUpTo b+d.blocksFun b; omega⟩
    exact ((islandPartition_cuts F k hk).mpr hc.1) (left.trans right.symm)
  have count := Finset.card_le_card sub
  rw [secondBox_block_site_count,secondBox_block_site_count] at count
  exact ⟨_,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,large.trans count⟩,rfl⟩,sub⟩

/-- Each internal edge comes with a failed center in its own block. -/
theorem secondBox_block_edge_count (F B : Region L) (R : ℕ) (b : Fin (secondBoxPartition F B R).length) :
    let c := secondBoxPartition F B R
    c.blocksFun b-1 ≤ 3*(F ∩ HeavyTail.blockSites c b).card +
      (2*R)*(B ∩ HeavyTail.blockSites c b).card := by
  classical
  let c := secondBoxPartition F B R
  let a := c.sizeUpTo b
  let n := c.blocksFun b
  let O := F ∩ HeavyTail.blockSites c b
  let N := B ∩ HeavyTail.blockSites c b
  let E := Finset.Ico a (a+n-1)
  have right : a+n ≤ L := by dsimp [a,n]; rw [← c.sizeUpTo_succ']; exact c.sizeUpTo_le _
  have sub : E ⊆ O.biUnion oldEdges ∪ N.biUnion (newEdges R) := by
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    have hkL : k+1 < L := by omega
    let x : Fin L := ⟨k,by omega⟩
    let y : Fin L := ⟨k+1,hkL⟩
    have xi : c.index x=b := (HeavyTail.index_eq_iff c b x).mpr ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩
    have yi : c.index y=b := (HeavyTail.index_eq_iff c b y).mpr ⟨by dsimp [y]; omega,by dsimp [y]; omega⟩
    have fail : ¬secondBoxCut F B R k := fun cut =>
      (secondBoxPartition_cuts F B R k hkL).mpr cut (xi.trans yi.symm)
    rw [secondBoxCut,not_and_or] at fail
    rcases fail with old | new
    · simp only [islandCut,not_forall,not_or,not_lt] at old
      obtain ⟨j,hj,hv,jhi,jlo⟩ := old
      have same := old_index F B (R := R) hj hv (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm.trans xi⟩⟩,
        Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩)
    · simp only [not_forall,not_not] at new
      obtain ⟨j,hj,hm⟩ := new
      have close : x ∈ ball j R := by
        obtain ⟨_,_⟩ := Finset.mem_Ico.mp hm
        simp [ball,x]; omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(new_index F B hj close).symm.trans xi⟩⟩,hm⟩)
  have ecard : E.card = n-1 := by dsimp [E]; rw [Nat.card_Ico]; omega
  have oldCount : (O.biUnion oldEdges).card ≤ 3*O.card := by
    refine Finset.card_biUnion_le.trans ?_
    have hs : ∑ j ∈ O, (oldEdges j).card ≤ ∑ _j ∈ O, (3 : ℕ) :=
      Finset.sum_le_sum fun j _ => by simp only [oldEdges,Nat.card_Ico]; omega
    simpa [Nat.mul_comm] using hs
  have newCount : (N.biUnion (newEdges R)).card ≤ (2*R)*N.card := by
    refine Finset.card_biUnion_le.trans ?_
    have hs : ∑ j ∈ N, (newEdges R j).card ≤ ∑ _j ∈ N, 2*R :=
      Finset.sum_le_sum fun j _ => by simp only [newEdges,Nat.card_Ico]; omega
    simpa [Nat.mul_comm] using hs
  change n-1 ≤ 3*O.card+(2*R)*N.card
  rw [← ecard]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (add_le_add oldCount newCount))

end BoundedMBL
