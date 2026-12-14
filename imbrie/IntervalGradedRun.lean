import imbrie.GraphKeyDiameter

/-! # Physical BCH rotations graded by the intervals of their input words

Each new key pays once for the sites between its constituent intervals.
The charge uses only the positions of the original transverse flips. It
does not inspect a row, a denominator, or their spin or field read sets.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.IntervalGraded
open BoundedMBL.Multiscale (Region)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

def hull (S : Region L) : Region L :=
  univ.filter fun x => ∃ i ∈ S, ∃ j ∈ S, i ≤ x ∧ x ≤ j

theorem subset_hull (S : Region L) : S ⊆ hull S :=
  fun x hx => mem_filter.mpr ⟨mem_univ _,x,hx,x,hx,le_rfl,le_rfl⟩

def IsInterval (S : Region L) := ∀ i ∈ S, ∀ j ∈ S, Icc i j ⊆ S

private theorem hull_interval (S : Region L) : IsInterval (hull S) := by
  intro i hi j hj x hx
  obtain ⟨a,ha,_,_,ai,_⟩ := (mem_filter.mp hi).2
  obtain ⟨_,_,b,hb,_,jb⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,a,ha,b,hb,ai.trans (mem_Icc.mp hx).1,
    (mem_Icc.mp hx).2.trans jb⟩

structure Located (L : ℕ) extends Family L where
  sites : Label → Region L

def initialFamily (L : ℕ) : Located L where
  toFamily := bareFamily L
  sites i := {i}

/-- The seed interval and all child intervals, before filling any holes. -/
def pieces (F : Located L) (hi p : ℕ)
    (c : (layer (generators F.toFamily hi) F.toFamily p).Label) : Region L :=
  F.sites c.val.1 ∪ c.val.2.toFinset.biUnion fun i => F.sites i.val

def next (F : Located L) (hi N : ℕ) : Located L :=
  let B := outgoing F.toFamily hi N
  { toFamily := { B with degree := fun i => B.degree i + match i with
        | .inl _ => 0
        | .inr ⟨j,c⟩ =>
          let S := pieces F hi (j.val+1) c
          (hull S).card - S.card }
    sites := fun i => match i with
      | .inl i => F.sites i.val
      | .inr ⟨j,c⟩ => hull (pieces F hi (j.val+1) c) }

def family (L N : ℕ) : ℕ → Located L
  | 0 => initialFamily L
  | k+1 => next (family L N k) (cut (k+1)) N

theorem lower (L N k : ℕ) : Lower (family L N k).toFamily (cut k) := by
  induction k with
  | zero => exact fun _ => first_cuts.1.le
  | succ k ih =>
    intro i
    exact (outgoing_lower _ _ _ N ih (cut_double k) i).trans (Nat.le_add_right ..)

structure Geometry (F : Located L) : Prop where
  interval : ∀ i, IsInterval (F.sites i)
  size : ∀ i, (F.sites i).card ≤ F.degree i
  mask : ∀ i, maskSites (F.flip i) ⊆ F.sites i

private theorem children_size {ι : Type} [DecidableEq ι] (S : ι → Region L) (d : ι → ℕ)
    (bound : ∀ i, (S i).card ≤ d i) (m : Multiset ι) :
    (m.toFinset.biUnion S).card ≤ (m.map d).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    simp only [Multiset.toFinset_cons, biUnion_insert, Multiset.map_cons, Multiset.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add (bound i) ih)

private theorem children_mask {ι : Type} [DecidableEq ι] (S : ι → Region L) (a : ι → Config L)
    (sub : ∀ i, maskSites (a i) ⊆ S i) (m : Multiset ι) :
    maskSites (m.map a).sum ⊆ m.toFinset.biUnion S := by
  induction m using Multiset.induction_on with
  | empty => simp [maskSites]
  | cons i m ih =>
    simp only [Multiset.toFinset_cons, biUnion_insert, Multiset.map_cons, Multiset.sum_cons]
    exact mask_add.trans (union_subset_union (sub i) ih)

theorem geometry (L N k : ℕ) : Geometry (family L N k) := by
  induction k with
  | zero =>
    constructor
    · intro i a ha b hb x hx
      change a ∈ ({i} : Region L) at ha
      change b ∈ ({i} : Region L) at hb
      obtain rfl := mem_singleton.mp ha
      obtain rfl := mem_singleton.mp hb
      exact mem_singleton.mpr ((mem_Icc.mp hx).2.antisymm (mem_Icc.mp hx).1)
    · exact fun _ => (card_singleton _).le
    · intro i j hj
      by_contra miss
      have ne : j ≠ i := fun eq => miss (mem_singleton.mpr eq)
      exact (mem_filter.mp hj).2 (Pi.single_eq_of_ne ne _)
  | succ k ih =>
    let F := family L N k
    let hi := cut (k+1)
    let G := generators F.toFamily hi
    constructor
    · rintro (i | ⟨j,c⟩)
      · exact ih.interval i.val
      · exact hull_interval _
    · rintro (i | ⟨j,c⟩)
      · exact ih.size i.val
      · let S := pieces F hi (j.val+1) c
        have bound : S.card ≤ (layer G F.toFamily (j.val+1)).degree c :=
          (card_union_le ..).trans (Nat.add_le_add (ih.size c.val.1)
            (children_size (fun i : G.Label => F.sites i.val) G.degree (fun i => ih.size i.val) _))
        change (hull S).card ≤ (layer G F.toFamily (j.val+1)).degree c + ((hull S).card-S.card)
        omega
    · rintro (i | ⟨j,c⟩)
      · exact ih.mask i.val
      · apply Subset.trans _ (subset_hull _)
        exact mask_add.trans (union_subset_union (ih.mask c.val.1)
          (children_mask (fun i : G.Label => F.sites i.val) G.flip (fun i => ih.mask i.val) _))

variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

def snapshot (div : Division) : (k : ℕ) → State (family L N k).toFamily N
  | 0 => initial γ ω o L N
  | k+1 =>
    let X := advance _ (cut k) (cut (k+1)) (cut_pos k) (lower L N k) div (snapshot div k)
    ⟨X.energy, X.rows, X.tail⟩

def passing (ε : ℝ) : ℕ → Prop
  | 0 => True
  | k+1 => passing ε k ∧
      let X := snapshot γ ω o L N physical k
      PassNonzero ε (family L N k).toFamily (cut (k+1)) X.energy X.rows

def rotatedBox : ℕ → Op L
  | 0 => boxHam γ ω o L
  | k+1 => rotation (family L N k).toFamily (cut (k+1))
      (snapshot γ ω o L N physical k) (rotatedBox k)

/-- The band change affects later rotations. Each step still evaluates
to the full exponential conjugation, including the transported BCH tail. -/
theorem exact_run {ε : ℝ} (he : 0 < ε) (k : ℕ) (h : passing γ ω o L N ε k) :
    (snapshot γ ω o L N physical k).value = rotatedBox γ ω o L N k := by
  induction k with
  | zero => exact initial_value ..
  | succ k ih =>
    exact (advance_exact_nonzero he _ _ _ (cut_pos k) (lower L N k) _ h.2).trans
      (congrArg (rotation _ _ _) (ih h.1))

end ImbrieModel.GraphRotation.IntervalGraded
