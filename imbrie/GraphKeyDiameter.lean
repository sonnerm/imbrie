import imbrie.GraphKeyLocality

/-! # A polynomial read window for the actual multiset keys -/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable

variable {L : ℕ}

def Span (W : Region L) (n : ℕ) := ∀ i ∈ W, ∀ j ∈ W, i.val ≤ j.val+n

private theorem span_union {A B : Region L} {n m : ℕ} (h : ¬Disjoint A B)
    (ha : Span A n) (hb : Span B m) : Span (A ∪ B) (n+m) := by
  obtain ⟨k,ka,kb⟩ := not_disjoint_iff.mp h
  intro i hi j hj
  rcases mem_union.mp hi with ia|ib <;> rcases mem_union.mp hj with ja|jb
  · have := ha i ia j ja; omega
  · have := ha i ia k ka; have := hb k kb j jb; omega
  · have := hb i ib k kb; have := ha k ka j ja; omega
  · have := hb i ib j jb; omega

theorem mask_add {a b : Config L} : maskSites (a+b) ⊆ maskSites a ∪ maskSites b := by
  intro j hj
  by_contra miss
  simp [maskSites] at miss
  exact (mem_filter.mp hj).2 (by simp [miss.1,miss.2])

/-- When an ordering survives, its region contains every constituent,
and is their union. Thus two surviving orderings have the same region. -/
theorem wordRegion_live {ι : Type*} (A : ι → Region L) (B : Region L) (l : List ι)
    (h : (wordRegion A B l).Nonempty) :
    wordRegion A B l = B ∪ l.toFinset.biUnion A ∧ B.Nonempty ∧
      ∀ i ∈ l, (A i).Nonempty := by
  classical
  induction l with
  | nil => simpa [wordRegion] using h
  | cons i l ih =>
    by_cases dis : Disjoint (A i) (wordRegion A B l)
    · simp [wordRegion, bracketRegion, dis] at h
    · obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp dis
      obtain ⟨eq,base,kids⟩ := ih ⟨u,hv⟩
      refine ⟨?_,base,?_⟩
      · simp only [wordRegion, bracketRegion,dis,↓reduceIte]
        simp [eq,union_left_comm]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|mem
        · exact ⟨u,hu⟩
        · exact kids _ mem

private theorem word_span {ι : Type*} (A : ι → Region L) (B : Region L) (d : ι → ℕ) (b : ℕ)
    (ha : ∀ i, Span (A i) (d i)) (hb : Span B b) (l : List ι) :
    Span (wordRegion A B l) (b+(l.map d).sum) := by
  induction l with
  | nil => simpa [wordRegion] using hb
  | cons i l ih =>
    by_cases dis : Disjoint (A i) (wordRegion A B l)
    · simp [wordRegion, bracketRegion, dis, Span]
    · simpa [wordRegion, bracketRegion, dis, Nat.add_left_comm] using span_union dis (ha i) ih

def anchor (L N : ℕ) : (k : ℕ) → (families L N k).Label → Fin L
  | 0, i => i
  | k+1, .inl i => anchor L N k i.val
  | k+1, .inr ⟨_,c⟩ => anchor L N k c.val.1

private theorem layer_live (G F : Family L) (A : G.Label → Region L) (B : F.Label → Region L)
    (p : ℕ) (c : (layer G F p).Label) (live : (layerRegion G F A B p c).Nonempty) :
    ∃ w ∈ orderings p c.val, (wordRegion A (B c.val.1) (unpack p w).2).Nonempty ∧
      layerRegion G F A B p c = wordRegion A (B c.val.1) (unpack p w).2 := by
  classical
  obtain ⟨u,hu⟩ := live
  obtain ⟨w,hw,mem⟩ := mem_biUnion.mp hu
  refine ⟨w,hw,⟨u,mem⟩, Subset.antisymm ?_ (subset_biUnion_of_mem
    (fun v => wordRegion A (B c.val.1) (unpack p v).2) hw)⟩
  intro i hi
  obtain ⟨v,hv,iv⟩ := mem_biUnion.mp hi
  have same := congrArg (fun x : F.Label × Multiset G.Label => x.2.toFinset)
    ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  change (unpack p v).2.toFinset = (unpack p w).2.toFinset at same
  rw [(wordRegion_live _ _ _ ⟨i,iv⟩).1,same] at iv
  rwa [(wordRegion_live _ _ _ ⟨u,mem⟩).1]

private theorem mask_sum {ι : Type*} (a : ι → Config L) (b : Config L) (W : Region L)
    (l : List ι) (hb : maskSites b ⊆ W) (ha : ∀ i ∈ l, maskSites (a i) ⊆ W) :
    maskSites (b+(l.map a).sum) ⊆ W := by
  induction l with
  | nil => simpa using hb
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,add_left_comm b (a i)]
    exact mask_add.trans (union_subset (ha _ List.mem_cons_self)
      (ih (fun j hj => ha _ (List.mem_cons_of_mem _ hj))))

private def Geometry (k : ℕ) (F : Family L) (T : Regions F) (root : F.Label → Fin L) : Prop :=
  (∀ i, (T.row i).Nonempty →
    root i ∈ T.row i ∧ maskSites (F.flip i) ⊆ T.row i ∧ Span (T.row i) (8^k * F.degree i)) ∧
  ∀ a u, u ∈ T.gap a → ∃ j ∈ maskSites a,
    u.val ≤ j.val+8^k*cut k ∧ j.val ≤ u.val+8^k*cut k

private theorem generator_geometry {k : ℕ} {F : Family L} {T : Regions F} {root : F.Label → Fin L}
    (geo : Geometry k F T root) (low : Lower F (cut k)) (i : F.Label)
    (live : (genRegion T i).Nonempty) :
    root i ∈ genRegion T i ∧ maskSites (F.flip i) ⊆ genRegion T i ∧
      Span (genRegion T i) (8^(k+1)*F.degree i) := by
  by_cases empty : T.row i = ∅
  · simp [genRegion,empty] at live
  simp only [genRegion,empty,↓reduceIte]
  obtain ⟨rootIn,mask,span⟩ := geo.1 i (nonempty_iff_ne_empty.mpr empty)
  refine ⟨mem_union_left _ rootIn,mask.trans subset_union_left,?_⟩
  have reach (u : Fin L) (hu : u ∈ T.row i ∪ T.gap (F.flip i)) :
      ∃ j ∈ T.row i, u.val ≤ j.val+8^k*F.degree i ∧ j.val ≤ u.val+8^k*F.degree i := by
    rcases mem_union.mp hu with h|h
    · exact ⟨u,h,by omega,by omega⟩
    · obtain ⟨j,hj,left,right⟩ := geo.2 _ u h
      have le := Nat.mul_le_mul_left (8^k) (low i)
      exact ⟨j,mask hj,by omega,by omega⟩
  intro u hu v hv
  obtain ⟨a,ha,h1,_⟩ := reach u hu
  obtain ⟨b,hb,_,h2⟩ := reach v hv
  have h3 := span a ha b hb
  rw [pow_succ, Nat.mul_right_comm]
  omega

private theorem next_geometry (L N k : ℕ) (geo : Geometry k (families L N k) (regions L N k)
    (anchor L N k)) : Geometry (k+1) (families L N (k+1)) (regions L N (k+1)) (anchor L N (k+1)) := by
  let F := families L N k
  let T := regions L N k
  let G := generators F (cut (k+1))
  let b := 8^(k+1)
  have grow : 8^k ≤ b := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  have gen (i : G.Label) := generator_geometry geo (families_lower L N k) i.val
  constructor
  · rintro (i | ⟨j,c⟩) live
    · obtain ⟨a,m,sp⟩ := geo.1 i.val live
      exact ⟨a,m,fun u hu v hv => (sp u hu v hv).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ grow) _)⟩
    · let p := j.val+1
      let A := fun i : G.Label => genRegion T i.val
      let B := T.row c.val.1
      let W := layerRegion G F A T.row p c
      obtain ⟨w,hw,liveW,eq⟩ := layer_live G F A T.row p c live
      let l := (unpack p w).2
      obtain ⟨raw,hb,hkids⟩ := wordRegion_live A B l liveW
      have hull : W = B ∪ l.toFinset.biUnion A := eq.trans raw
      have labels : (l : Multiset G.Label) = c.val.2 := congrArg Prod.snd (mem_filter.mp hw).2
      obtain ⟨base,mb,sb⟩ := geo.1 c.val.1 hb
      change _ ∈ W ∧ maskSites (F.flip c.val.1 + (c.val.2.map G.flip).sum) ⊆ W ∧
        Span W (b*(F.degree c.val.1 + (c.val.2.map G.degree).sum))
      refine ⟨hull ▸ mem_union_left _ base,?_,?_⟩
      · rw [← labels,Multiset.map_coe,Multiset.sum_coe,hull]
        apply mask_sum _ _ _ _ (mb.trans subset_union_left)
        exact fun i hi => (gen i (hkids _ hi)).2.1.trans ((subset_biUnion_of_mem A
          (List.mem_toFinset.mpr hi)).trans subset_union_right)
      · have sa (i : G.Label) : Span (A i) (b*G.degree i) := by
          by_cases hn : (A i).Nonempty
          · exact (gen i hn).2.2
          · exact fun u hu => (hn ⟨u,hu⟩).elim
        have sb' : Span B (b*F.degree c.val.1) := fun u hu v hv => (sb u hu v hv).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ grow) _)
        have bounds := word_span A B (fun i => b*G.degree i) _ sa sb' l
        change W = wordRegion A B l at eq
        rw [← labels,Multiset.map_coe,Multiset.sum_coe,Nat.mul_add,eq]
        simpa [List.sum_map_mul_left] using bounds
  · intro a u hu
    change u ∈ T.gap a ∪ _ at hu
    rcases mem_union.mp hu with old|new
    · obtain ⟨j,hj,left,right⟩ := geo.2 _ u old
      have le := Nat.mul_le_mul grow (cut_mono k)
      exact ⟨j,hj,left.trans (Nat.add_le_add_left le _),right.trans (Nat.add_le_add_left le _)⟩
    · obtain ⟨i,hi,ui⟩ := mem_biUnion.mp new
      obtain ⟨take,hit⟩ := (mem_filter.mp hi).2
      obtain ⟨j,ji,ja⟩ := not_disjoint_iff.mp hit
      have sp := (geo.1 i ⟨u,ui⟩).2.2
      have le := Nat.mul_le_mul grow take.1.le
      have left := sp u ui j ji
      have right := sp j ji u ui
      exact ⟨j,ja,left.trans (Nat.add_le_add_left le _),right.trans (Nat.add_le_add_left le _)⟩

private theorem geometry (L N k : ℕ) : Geometry k (families L N k) (regions L N k) (anchor L N k) := by
  induction k with
  | succ k ih => exact next_geometry L N k ih
  | zero =>
    constructor
    · intro i _
      refine ⟨mem_singleton_self _,?_,?_⟩
      · intro j hj
        by_contra miss
        have ne : j ≠ i := fun eq => miss (mem_singleton.mpr eq)
        exact (mem_filter.mp hj).2 (Pi.single_eq_of_ne ne _)
      · intro u hu v hv
        obtain rfl := mem_singleton.mp hu
        obtain rfl := mem_singleton.mp hv
        omega
    · intro a u hu
      obtain ⟨j,hj,uj⟩ := mem_biUnion.mp hu
      have pair := (mem_filter.mp uj).2
      exact ⟨j,hj,by simpa [first_cuts.1] using pair.2,by simpa [first_cuts.1] using pair.1⟩

theorem anchored_span {L N k : ℕ} (i : (families L N k).Label)
    (live : ((regions L N k).row i).Nonempty) :
    anchor L N k i ∈ (regions L N k).row i ∧
      Span ((regions L N k).row i) (8^k*(families L N k).degree i) :=
  ⟨((geometry L N k).1 i live).1,((geometry L N k).1 i live).2.2⟩

theorem live_mask_subset {L N k : ℕ} (i : (families L N k).Label)
    (live : ((regions L N k).row i).Nonempty) :
    maskSites ((families L N k).flip i) ⊆ (regions L N k).row i :=
  ((geometry L N k).1 i live).2.1

/-- The spin window for both the numerator and the denominator of a live
key at a prescribed rotation. -/
theorem generator_window_card {L N k : ℕ} (i : (families L N k).Label)
    (live : ((regions L N k).row i).Nonempty) :
    (genRegion (regions L N k) i).card ≤ 2*(8^(k+1)*(families L N k).degree i)+1 := by
  have glive : (genRegion (regions L N k) i).Nonempty := by
    simp only [genRegion,live.ne_empty,↓reduceIte]
    exact live.mono subset_union_left
  obtain ⟨center,_,span⟩ := generator_geometry (geometry L N k) (families_lower L N k) i glive
  apply le_trans (card_le_card (t := ball (anchor L N k i) (8^(k+1)*(families L N k).degree i)) ?_)
    (MFI.card_ball_le ..)
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,span _ center _ hu,span _ hu _ center⟩

/-- The distinguished seed is live. Every generator child of a surviving
multiset is live and its anchor lies inside the output region. -/
theorem birth_positions {L N k : ℕ} (j : Fin N)
    (c : (layer (generators (families L N k) (cut (k+1))) (families L N k) (j.val+1)).Label)
    (live : ((regions L N (k+1)).row (.inr ⟨j,c⟩)).Nonempty) :
    ((regions L N k).row c.val.1).Nonempty ∧
    ∀ i ∈ c.val.2, ((regions L N k).row i.val).Nonempty ∧
      anchor L N k i.val ∈ (regions L N (k+1)).row (.inr ⟨j,c⟩) := by
  let F := families L N k
  let T := regions L N k
  let G := generators F (cut (k+1))
  let A := fun i : G.Label => genRegion T i.val
  obtain ⟨w,hw,alive,eq⟩ := layer_live G F A T.row (j.val+1) c live
  obtain ⟨raw,hb,kids⟩ := wordRegion_live A _ _ alive
  refine ⟨hb,?_⟩
  intro i hi
  have labels : ((unpack (j.val+1) w).2 : Multiset G.Label) = c.val.2 :=
    congrArg Prod.snd (mem_filter.mp hw).2
  rw [← labels] at hi
  have hn := kids i hi
  have nonempty : (T.row i.val).Nonempty := by
    by_contra! empty
    change (genRegion T i.val).Nonempty at hn
    simp [genRegion,empty] at hn
  refine ⟨nonempty,?_⟩
  change _ ∈ layerRegion G F A T.row (j.val+1) c
  rw [eq,raw]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,
    (generator_geometry (geometry L N k) (families_lower L N k) i.val hn).1⟩)

/-- Even the assigned geometric region, including its reference leaf, fits
in the degree-five window uniformly in volume, arity and rotation. -/
theorem region_span {L N : ℕ} (a : InstallKey L N) :
    Span ((regions L N a.1).row a.2) ((keyDegree L N a)^5) := by
  have base : (8^a.1 : ℕ) ≤ (cut a.1)^4 := by
    have h : (8:ℚ)^a.1 ≤ ((15/8:ℚ)^a.1)^4 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have upper := pow_le_pow_left₀ (by positivity : 0 ≤ (15/8:ℚ)^a.1) (Nat.le_ceil _) 4
    exact_mod_cast h.trans upper
  have low := families_lower L N a.1 a.2
  have le : 8^a.1 * (families L N a.1).degree a.2 ≤ (keyDegree L N a)^5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (base.trans (Nat.pow_le_pow_left low 4))
  intro i hi z hz
  exact (((geometry L N a.1).1 a.2 ⟨i,hi⟩).2.2 i hi z hz).trans (Nat.add_le_add_left le _)

/-- The read window is uniform in volume, arity and rotation. -/
theorem key_diameter {L N : ℕ} (a : InstallKey L N) (i z : Fin L)
    (hi : i ∈ supportSites a) (hz : z ∈ supportSites a) :
    |(i.val : ℤ)-z.val| ≤ ((keyDegree L N a)^5 : ℕ) := by
  have gi := supportSites_subset a hi
  have gz := supportSites_subset a hz
  have h₁ := region_span a i gi z gz
  have h₂ := region_span a z gz i gi
  rw [abs_le]
  constructor <;> omega

end ImbrieModel.GraphRotation
