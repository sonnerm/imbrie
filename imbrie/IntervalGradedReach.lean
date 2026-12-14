import imbrie.IntervalGradedRun
import imbrie.RegradedLengths

/-! # A uniform linear spin and field window at every interval-graded rotation -/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

private theorem enlarge {o : ℤ} {S W : Region L} {f : FieldRow L}
    (loc : LocalOn o S f) (inc : S ⊆ W) : LocalOn o W f :=
  fun h h' s t fields spins =>
    loc h h' s t (fun j hj => fields j (inc hj)) (fun j hj => spins j (inc hj))

private theorem pad_subset {S W : Region L} {r R : ℕ} (sub : S ⊆ W) (le : r ≤ R) :
    pad r S ⊆ pad R W := by
  intro x hx
  obtain ⟨i,hi,near⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,sub hi,by simp [ball] at near ⊢; omega⟩

private theorem interval_span {I : Region L} (hI : IsInterval I) {u v : Fin L}
    (hu : u ∈ I) (hv : v ∈ I) : u.val < v.val + I.card := by
  have count := card_le_card (hI v hv u hu)
  rw [Fin.card_Icc] at count
  have pos := card_pos.mpr ⟨u,hu⟩
  omega

/-- If the read collar of an installed interval touches a flipped site,
crossing the interval can use the older read radius at both ends. -/
private theorem crossing {I : Region L} (hI : IsInterval I) (a : Config L) (r R : ℕ)
    (room : I.card + 2*r ≤ R+1) (hit : ¬Disjoint (pad r I) (maskSites a)) :
    pad r I ⊆ pad R (maskSites a) := by
  obtain ⟨v,hv,flip⟩ := not_disjoint_iff.mp hit
  obtain ⟨j,hj,nearV⟩ := mem_biUnion.mp hv
  intro u hu
  obtain ⟨i,hi,nearU⟩ := mem_biUnion.mp hu
  apply mem_biUnion.mpr ⟨v,flip,?_⟩
  have uv := interval_span hI hi hj
  have vu := interval_span hI hj hi
  simp [ball] at nearU nearV ⊢
  omega

/-- This installation lemma applies to any label grading. Its geometric
input concerns only the newly installed intervals and their older collars. -/
theorem install_local {F : Family L} {o : ℤ} (hi r R : ℕ) (I : F.Label → Region L)
    (E : (ℤ → ℝ) → Config L → ℝ) (b : (ℤ → ℝ) → Rows F)
    (old : ∀ a, LocalOn o (pad R (maskSites a)) (fun h => gap (E h) a))
    (rows : ∀ i, LocalOn o (pad r (I i)) (fun h => b h i))
    (fit : ∀ i, installed F hi i → IsInterval (I i) ∧ (I i).card + 2*r ≤ R+1)
    (a : Config L) :
    LocalOn o (pad R (maskSites a)) (fun h => gap (install F hi (E h) (b h)) a) := by
  intro h h' s t fields spins
  simp only [gap, install, add_sub_add_comm, ← sum_sub_distrib]
  congr 1
  · exact old a h h' s t fields spins
  · apply sum_congr rfl
    intro i _
    by_cases take : installed F hi i
    · simp only [take, ↓reduceIte]
      by_cases dis : Disjoint (pad r (I i)) (maskSites a)
      · have same (x u) : b x i (u+a) = b x i u := by
          apply rows i x x (u+a) u (fun _ _ => rfl)
          intro j hj
          have miss : j ∉ maskSites a := fun hit => disjoint_left.mp dis hj hit
          have zero : a j = 0 := by simpa [maskSites] using miss
          simp [zero]
        rw [same, same, sub_self, sub_self]
      · obtain ⟨interval,room⟩ := fit i take
        have loc := enlarge (rows i) (crossing interval a r R room dis)
        exact congrArg₂ (·-·) (loc _ _ _ _ fields spins)
          (loc _ _ (s+a) (t+a) fields (fun j hj => congrArg (·+a j) (spins j hj)))
    · simp [take]

private theorem ordered_local {ι : Type} {o : ℤ} {W : Region L}
    (a : ι → Config L) (b : Config L) (f : ι → FieldRow L) (u : FieldRow L)
    (l : List ι) (seed : LocalOn o W u) (kids : ∀ i ∈ l, LocalOn o W (f i)) :
    LocalOn o W (fun h => GraphRecursion.row b (u h) (l.map fun i => (a i, f i h))) := by
  induction l with
  | nil => exact seed
  | cons i l ih =>
    have g := kids i List.mem_cons_self
    have v := ih (fun j hj => kids j (List.mem_cons_of_mem _ hj))
    intro h h' s t fields spins
    have shifted (m : Config L) (j) (hj : j ∈ W) : (s+m) j = (t+m) j :=
      congrArg (·+m j) (spins j hj)
    simp only [List.map_cons, GraphRecursion.row, GraphRecursion.out, List.map_map,
      Function.comp_def]
    exact congrArg₂ (·-·)
      (congrArg₂ (·*·) (g _ _ _ _ fields spins) (v _ _ _ _ fields (shifted _)))
      (congrArg₂ (·*·) (v _ _ _ _ fields spins) (g _ _ _ _ fields (shifted _)))

/-- New rows inherit the divisor radius from the rotation that made them. -/
def rowRadius : ℕ → ℕ
  | 0 => 0
  | k+1 => 3 * cut k

private theorem radius_le (k : ℕ) : rowRadius k ≤ 3*cut k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.mul_le_mul_left _ (cut_mono k)

private theorem install_room (k : ℕ) : 2*rowRadius k ≤ 2*cut (k+1) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have h₁ := cut_step_lower k
    have h₂ := cut_step_lower (k+1)
    have m₁ := cut_mono k
    have m₂ := cut_mono (k+1)
    change 2*(3*cut k) ≤ 2*cut (k+1+1)
    omega

variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) (div : Division)

/-- Both bounds hold for arbitrary pointwise division, even away from a
passing sample. Bonds and transverse fields are fixed in LocalOn; spins
and longitudinal fields outside the stated regions vary freely. -/
theorem locality (k : ℕ) :
    let F := family L N k
    let X := fun h => snapshot γ (h,ω.2) o L N div k
    (∀ i, LocalOn o (pad (rowRadius k) (F.sites i)) (fun h => (X h).rows i)) ∧
      ∀ a, LocalOn o (pad (3*cut k) (maskSites a)) (fun h => gap (X h).energy a) := by
  induction k with
  | zero =>
    constructor
    · intro i _ _ _ _ _ _
      rfl
    · intro a
      exact enlarge ((regions_valid γ 1 ω o L 0 0).2 a)
        (pad_subset (Subset.rfl : maskSites a ⊆ _) (by rw [first_cuts.1]; decide : 1 ≤ 3*cut 0))
  | succ k ih =>
    let F := family L N k
    let hi := cut (k+1)
    let G := generators F.toFamily hi
    let X := fun h => snapshot γ (h,ω.2) o L N div k
    let g := fun h => genRows F.toFamily hi div (X h).energy (X h).rows
    have geo := geometry L N k
    have gen (i : G.Label) :
        LocalOn o (pad (3*cut k) (F.sites i.val)) (fun h => g h i) := by
      have num := enlarge (ih.1 i.val) (pad_subset Subset.rfl (radius_le k))
      have den := enlarge (ih.2 (F.flip i.val)) (pad_subset (geo.mask i.val) le_rfl)
      intro h h' s t fields spins
      exact congrArg₂ (div (F.degree i.val)) (num _ _ _ _ fields spins) (den _ _ _ _ fields spins)
    constructor
    · rintro (i | ⟨j,c⟩)
      · exact enlarge (ih.1 i.val) (pad_subset Subset.rfl (radius_le k))
      · let p := j.val+1
        let I := hull (pieces F hi p c)
        let W := pad (3*cut k) I
        have base : F.sites c.val.1 ⊆ I := subset_union_left.trans (subset_hull _)
        have child (i : G.Label) (hi : i ∈ c.val.2) : F.sites i.val ⊆ I :=
          ((subset_biUnion_of_mem (fun i : G.Label => F.sites i.val) (Multiset.mem_toFinset.mpr hi)).trans
            subset_union_right).trans (subset_hull _)
        intro h h' s t fields spins
        change layerRows G F.toFamily (g h)
            (fun i u => weight (accepted F.toFamily hi i) p * (X h).rows i u) p c s =
          layerRows G F.toFamily (g h')
            (fun i u => weight (accepted F.toFamily hi i) p * (X h').rows i u) p c t
        rw [layerRows_eq_ordered, layerRows_eq_ordered]
        apply sum_congr rfl
        intro w hw
        have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
          congrArg Prod.snd (mem_filter.mp hw).2
        refine congrArg (fun x => weight (accepted F.toFamily hi c.val.1) p * x) ?_
        apply ordered_local G.flip (F.flip c.val.1) (fun i h => g h i)
          (fun h => (X h).rows c.val.1) _ (enlarge (ih.1 _) (pad_subset base (radius_le k))) _ _ _ _ _ fields spins
        intro i mem
        exact enlarge (gen i) (pad_subset (child i (labels ▸ Multiset.mem_coe.mpr mem)) le_rfl)
    · intro a
      apply install_local (F := F.toFamily) hi (rowRadius k) (3*cut (k+1)) F.sites
        (fun h => (X h).energy) (fun h => (X h).rows) _ ih.1 _ a
      · exact fun b => enlarge (ih.2 b) (pad_subset Subset.rfl (Nat.mul_le_mul_left _ (cut_mono k)))
      · intro i take
        have bound := (geo.size i).trans_lt take.1
        have room := install_room k
        change (F.sites i).card < cut (k+1) at bound
        exact ⟨geo.interval i,by omega⟩

/-- One clipped interval of at most seven times the label length determines
both quantities in the physical ratio. The constant is independent of box
length, arity cutoff and number of rotations. -/
theorem linear_reach (k : ℕ) (i : (family L N k).Label) :
    let F := family L N k
    let X := fun h => snapshot γ (h,ω.2) o L N div k
    let W := pad (3*cut k) (F.sites i)
    IsInterval W ∧ W.card ≤ 7*F.degree i ∧
      LocalOn o W (fun h => (X h).rows i) ∧
      LocalOn o W (fun h => gap (X h).energy (F.flip i)) := by
  intro F X W
  have geo := geometry L N k
  have card := BoundedMBL.pad_card (geo.interval i) (3*cut k)
  have size := geo.size i
  have lo := lower L N k i
  obtain ⟨num,den⟩ := locality γ ω o L N div k
  exact ⟨BoundedMBL.pad_interval (geo.interval i) _,by dsimp only [W,F] at *; omega,
    enlarge (num i) (pad_subset Subset.rfl (radius_le k)),
    enlarge (den _) (pad_subset (geo.mask i) le_rfl)⟩

end ImbrieModel.GraphRotation.IntervalGraded
