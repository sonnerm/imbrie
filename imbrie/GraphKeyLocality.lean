import imbrie.GraphSnapshotColumn
import imbrie.FirstRemainderTrial

/-! # Spin and longitudinal field supports in the multiset recursion -/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable

variable {L : ℕ}
abbrev FieldRow (L : ℕ) := (ℤ → ℝ) → Config L → ℝ

def LocalOn (o : ℤ) (W : Region L) (f : FieldRow L) : Prop :=
  ∀ h h' s t, (∀ j ∈ W, h (o+j.val) = h' (o+j.val)) →
    (∀ j ∈ W, s j = t j) → f h s = f h' t

def maskSites (a : Config L) := univ.filter fun i => a i ≠ 0

/-- A zero coefficient may have a syntactically nonzero flip mask. -/
def SupportedRow (o : ℤ) (W : Region L) (a : Config L) (f : FieldRow L) : Prop :=
  (W.Nonempty ∧ maskSites a ⊆ W ∧ LocalOn o W f) ∨ ∀ h s, f h s = 0

private theorem SupportedRow.localOn {o W a f} (hf : @SupportedRow L o W a f) :
    LocalOn o W f := by
  rcases hf with ⟨_,_,h⟩ | h
  · exact h
  · intro _ _ _ _ _ _
    simp only [h]

private theorem LocalOn.mono {o W V f} (hf : @LocalOn L o W f) (sub : W ⊆ V) :
    LocalOn o V f := fun h h' s t fields spins =>
  hf h h' s t (fun j hj => fields j (sub hj)) (fun j hj => spins j (sub hj))

private theorem disjoint_shift {W : Region L} {a : Config L} (dis : Disjoint W (maskSites a))
    (s : Config L) (j : Fin L) (hj : j ∈ W) : (s+a) j = s j := by
  have ha : a j = 0 := by
    by_contra ne
    exact disjoint_left.mp dis hj (mem_filter.mpr ⟨mem_univ _,ne⟩)
  simp [ha]

/-- Two disjoint factors commute, so the bracket needs no sites. -/
def bracketRegion (A B : Region L) : Region L := if Disjoint A B then ∅ else A ∪ B

private theorem bracket_supported {o : ℤ} {A B : Region L} {a b : Config L} {f g : FieldRow L}
    (hf : SupportedRow o A a f) (hg : SupportedRow o B b g) :
    SupportedRow o (bracketRegion A B) (a+b) (fun h s =>
      f h s * g h (s+a) - g h s * f h (s+b)) := by
  rcases hf with ⟨ne,ma,lf⟩ | zero
  · rcases hg with ⟨_,mb,lg⟩ | zero
    · by_cases dis : Disjoint A B
      · right
        intro h s
        have left := lg h h (s+a) s (fun _ _ => rfl)
          (disjoint_shift (dis.symm.mono_right ma) s)
        have right := lf h h (s+b) s (fun _ _ => rfl)
          (disjoint_shift (dis.mono_right mb) s)
        dsimp only
        rw [left,right,mul_comm,sub_self]
      · left
        simp only [bracketRegion, dis, ↓reduceIte]
        refine ⟨ne.mono subset_union_left, ?_, ?_⟩
        · intro j hj
          by_contra miss
          have ma' : a j = 0 := by
            by_contra ha
            exact miss (mem_union_left _ (ma (mem_filter.mpr ⟨mem_univ _,ha⟩)))
          have mb' : b j = 0 := by
            by_contra hb
            exact miss (mem_union_right _ (mb (mem_filter.mpr ⟨mem_univ _,hb⟩)))
          exact (mem_filter.mp hj).2 (by simp [ma',mb'])
        · intro h h' s t field spin
          have fa := lf.mono (V := A ∪ B) subset_union_left
          have gb := lg.mono (V := A ∪ B) subset_union_right
          have shift (m : Config L) (j) (hj : j ∈ A ∪ B) :
              (s+m) j = (t+m) j := congrArg (· + m j) (spin j hj)
          dsimp only
          rw [fa _ _ _ _ field spin, gb _ _ _ _ field (shift a),
            gb _ _ _ _ field spin, fa _ _ _ _ field (shift b)]
    · exact Or.inr fun h s => by simp [zero]
  · exact Or.inr fun h s => by simp [zero]

def wordRegion {ι : Type*} (A : ι → Region L) (B : Region L) : List ι → Region L
  | [] => B
  | i::l => bracketRegion (A i) (wordRegion A B l)

private theorem ordered_supported {ι : Type*} {o : ℤ} (A : ι → Region L) (B : Region L)
    (a : ι → Config L) (b : Config L) (f : ι → FieldRow L) (g : FieldRow L)
    (hf : ∀ i, SupportedRow o (A i) (a i) (f i)) (hg : SupportedRow o B b g)
    (l : List ι) :
    SupportedRow o (wordRegion A B l) (b+(l.map a).sum)
      (fun h => GraphRecursion.row b (g h) (l.map fun i => (a i, f i h))) := by
  induction l with
  | nil => simpa [wordRegion, GraphRecursion.row] using hg
  | cons i l ih =>
    simpa only [wordRegion, List.map_cons, List.sum_cons, GraphRecursion.row, GraphRecursion.out,
      List.map_map, Function.comp_def, add_left_comm b (a i)] using bracket_supported (hf i) ih

def layerRegion (G F : Family L) (A : G.Label → Region L) (B : F.Label → Region L)
    (p : ℕ) (c : (layer G F p).Label) : Region L :=
  (orderings p c.val).biUnion fun w => wordRegion A (B c.val.1) (unpack p w).2

private theorem layer_supported (G F : Family L) (A : G.Label → Region L) (B : F.Label → Region L)
    (p : ℕ) (c : (layer G F p).Label) (α : F.Label → ℝ) {o : ℤ}
    (f : G.Label → FieldRow L) (g : F.Label → FieldRow L)
    (hf : ∀ i, SupportedRow o (A i) (G.flip i) (f i))
    (hg : ∀ i, SupportedRow o (B i) (F.flip i) (g i)) :
    SupportedRow o (layerRegion G F A B p c) ((layer G F p).flip c)
      (fun h => layerRows G F (fun i => f i h) (fun i s => α i*g i h s) p c) := by
  let V (w : Word G.Label F.Label p) := wordRegion A (B c.val.1) (unpack p w).2
  let v (w : Word G.Label F.Label p) (h : ℤ → ℝ) := GraphRecursion.row (F.flip c.val.1) (g c.val.1 h)
    ((unpack p w).2.map fun i => (G.flip i,f i h))
  have each w (hw : w ∈ orderings p c.val) :
      SupportedRow o (V w) ((layer G F p).flip c) (v w) := by
    have eq := congrArg Prod.snd (mem_filter.mp hw).2
    change ((unpack p w).2 : Multiset G.Label) = c.val.2 at eq
    change SupportedRow o _ (F.flip c.val.1 + (c.val.2.map G.flip).sum) _
    rw [← eq]
    exact ordered_supported A _ _ _ f _ hf (hg c.val.1) _
  have sub w (hw : w ∈ orderings p c.val) : V w ⊆ layerRegion G F A B p c :=
    subset_biUnion_of_mem _ hw
  by_cases live : ∃ w ∈ orderings p c.val, ∃ h s, v w h s ≠ 0
  · obtain ⟨w,hw,h,s,ne⟩ := live
    obtain ⟨nonempty,mask,_⟩ := (each w hw).resolve_right (fun dead => ne (dead h s))
    refine Or.inl ⟨nonempty.mono (sub _ hw), mask.trans (sub _ hw), ?_⟩
    intro h h' s t fields spins
    simp only [layerRows_eq_ordered]
    apply sum_congr rfl
    intro u hu
    exact congrArg (α c.val.1 * ·) (((each u hu).localOn.mono (sub u hu)) _ _ _ _ fields spins)
  · right
    intro h s
    dsimp only
    rw [layerRows_eq_ordered]
    apply sum_eq_zero
    intro w hw
    have zero : v w h s = 0 := by_contra (fun ne => live ⟨w,hw,h,s,ne⟩)
    exact mul_eq_zero_of_right _ zero

/-- A snapshot stores the regions for its rows and for a gap with any
specified flip. Extending a gap adds only newly installed rows that meet
that flip. -/
structure Regions (F : Family L) where
  row : F.Label → Region L
  gap : Config L → Region L

def genRegion {F : Family L} (T : Regions F) (i : F.Label) :=
  if T.row i = ∅ then ∅ else T.row i ∪ T.gap (F.flip i)

def nextRegions (F : Family L) (hi N : ℕ) (T : Regions F) : Regions (outgoing F hi N) where
  row
    | .inl i => T.row i.val
    | .inr ⟨j,c⟩ => layerRegion (generators F hi) F (fun i => genRegion T i.val) T.row (j.val+1) c
  gap a := T.gap a ∪ (univ.filter (fun i => installed F hi i ∧
    ¬ Disjoint (T.row i) (maskSites a))).biUnion T.row

def regions (L N : ℕ) : (k : ℕ) → Regions (families L N k)
  | 0 => ⟨fun i => {i}, fun a => (maskSites a).biUnion (fun i => ball i 1)⟩
  | k+1 => nextRegions _ (cut (k+1)) N (regions L N k)

private theorem bare_gap_supported (ω : Disorder) (o : ℤ) (a : Config L) :
    LocalOn o ((maskSites a).biUnion (fun i => ball i 1))
      (fun h => gap (bareEnergy (h,ω.2) o) a) := by
  let W := (maskSites a).biUnion (fun i => ball i 1)
  have collar i (hi : i ∈ maskSites a) : ball i 1 ⊆ W := subset_biUnion_of_mem (fun j => ball j 1) hi
  have same (s : Config L) (i : Fin L) (hi : i ∉ maskSites a) : s i = (s+a) i := by
    have zero : a i = 0 := by_contra fun ne => hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
    simp [zero]
  intro h h' s t fields spins
  have splice_eq {s t : Config L} (eq : ∀ j ∈ W, s j = t j) :
      splice W s 0 = splice W t 0 := by
    funext i
    by_cases hi : i ∈ W <;> simp [splice, hi, eq]
  calc
    _ = gap (bareEnergy (h,ω.2) o) a t := by
      dsimp only [gap]
      rw [Multiscale.FirstRemainderTrial.bare_gap_local (h,ω.2) o _ W collar s _ (same s),
        Multiscale.FirstRemainderTrial.bare_gap_local (h,ω.2) o _ W collar t _ (same t),
        splice_eq spins, splice_eq (s := s+a) (t := t+a) (fun j hj => congrArg (·+a j) (spins j hj))]
    _ = _ := by
      simp only [gap, bareEnergy, field, bond, add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ maskSites a
      · rw [fields j (collar j hj (by simp [ball]))]
      · rw [← same t j hj]
        simp

private theorem gen_supported (ε : ℝ) {F : Family L} {o : ℤ} (T : Regions F)
    (i : F.Label) (f D : FieldRow L) (hf : SupportedRow o (T.row i) (F.flip i) f)
    (hd : LocalOn o (T.gap (F.flip i)) D) :
    SupportedRow o (genRegion T i) (F.flip i) (fun h s => extended ε (F.degree i) (f h s) (D h s)) := by
  rcases hf with ⟨ne,ma,lf⟩ | zero
  · simp only [genRegion, ne.ne_empty, ↓reduceIte]
    refine Or.inl ⟨ne.mono subset_union_left,ma.trans subset_union_left,?_⟩
    intro h h' s t fields spins
    dsimp only
    rw [lf.mono subset_union_left _ _ _ _ fields spins, hd.mono subset_union_right _ _ _ _ fields spins]
  · right
    intro h s
    have center := (GraphFloorResponse.floorInv_at_zero 1).1
    simp only [GraphFloorResponse.floorInv, div_one] at center
    simp [extended, zero, GraphFloorResponse.cap, center]

private theorem next_gap_local {F : Family L} {o : ℤ} (hi N : ℕ) (T : Regions F)
    (E : (ℤ → ℝ) → Config L → ℝ) (b : (ℤ → ℝ) → Rows F)
    (old : ∀ a, LocalOn o (T.gap a) (fun h => gap (E h) a))
    (rows : ∀ i, LocalOn o (T.row i) (fun h => b h i)) (a : Config L) :
    LocalOn o ((nextRegions F hi N T).gap a)
      (fun h => gap (install F hi (E h) (b h)) a) := by
  let W := (nextRegions F hi N T).gap a
  intro h h' s t fields spins
  simp only [gap, install, add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  · exact (old a).mono (V := W) subset_union_left _ _ _ _ fields spins
  · apply sum_congr rfl
    intro i _
    by_cases take : installed F hi i
    · simp only [take, ↓reduceIte]
      by_cases dis : Disjoint (T.row i) (maskSites a)
      · have eq (h s) : b h i (s+a) = b h i s :=
          rows i h h (s+a) s (fun _ _ => rfl) (disjoint_shift dis s)
        rw [eq, eq, sub_self, sub_self]
      · have sub : T.row i ⊆ W := (subset_biUnion_of_mem T.row
            (mem_filter.mpr ⟨mem_univ _,take,dis⟩)).trans subset_union_right
        have loc := (rows i).mono sub
        exact congrArg₂ (·-·) (loc _ _ _ _ fields spins) (loc _ _ (s+a) (t+a) fields
          (fun j hj => congrArg (·+a j) (spins j hj)))
    · simp [take]

/-- The same regions certify all fields and spin rows. They depend only on
the volume, the working arity and the history of the key. -/
theorem regions_valid (γ ε : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    let X := fun h => snapshot γ (h,ω.2) o L N (extended ε) k
    let T := regions L N k
    (∀ i, SupportedRow o (T.row i) ((families L N k).flip i) (fun h => (X h).rows i)) ∧
      ∀ a, LocalOn o (T.gap a) (fun h => gap (X h).energy a) := by
  induction k with
  | zero =>
    refine ⟨?_,bare_gap_supported ω o⟩
    intro i
    refine Or.inl ⟨singleton_nonempty _,?_,fun _ _ _ _ _ _ => rfl⟩
    intro j hj
    by_contra miss
    have ne : j ≠ i := fun eq => miss (mem_singleton.mpr eq)
    exact (mem_filter.mp hj).2 (Pi.single_eq_of_ne ne _)
  | succ k ih =>
    let F := families L N k
    let hi := cut (k+1)
    let T := regions L N k
    let X := fun h => snapshot γ (h,ω.2) o L N (extended ε) k
    constructor
    · rintro (i | ⟨j,c⟩)
      · exact ih.1 i.val
      · apply layer_supported (generators F hi) F (fun i => genRegion T i.val) T.row
          (j.val+1) c (fun i => weight (accepted F hi i) (j.val+1))
          (fun i h => genRows F hi (extended ε) (X h).energy (X h).rows i)
          (fun i h => (X h).rows i)
        · intro i
          exact gen_supported ε T i.val _ _ (ih.1 i.val) (ih.2 _)
        · exact ih.1
    · exact next_gap_local hi N T (fun h => (X h).energy) (fun h => (X h).rows)
        ih.2 (fun i => (ih.1 i).localOn)

/-- All possible single-site spin and field reads are inside the recursive
region, including on samples outside the passing event. -/
theorem supportSites_subset {L N : ℕ} (a : InstallKey L N) :
    supportSites a ⊆ (regions L N a.1).row a.2 := by
  intro i hi
  by_contra miss
  obtain ⟨γ,ε,ω,o,s,spin | ⟨x,y,field⟩⟩ := (mem_filter.mp hi).2
  · apply spin
    apply ((regions_valid γ ε ω o L N a.1).1 a.2).localOn ω.1 ω.1 _ _ (fun _ _ => rfl)
    intro j hj
    exact flip_other s (fun eq => miss (eq ▸ hj))
  · apply field
    apply ((regions_valid γ ε ω o L N a.1).1 a.2).localOn
      (Function.update ω.1 (o+i.val) x) (Function.update ω.1 (o+i.val) y) s s _ (fun _ _ => rfl)
    intro j hj
    have ne : o+(j.val : ℤ) ≠ o+i.val := by
      intro eq
      have same : j = i := Fin.ext (by omega)
      exact miss (same ▸ hj)
    simp [Function.update_of_ne ne]

end ImbrieModel.GraphRotation
