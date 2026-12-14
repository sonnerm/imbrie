import imbrie.GraphKeyDiameter
import imbrie.GraphMultisetCount

/-! # Counting surviving physical multiset keys at a fixed anchor -/

noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation
open GraphPhysicalClasses GraphMultisetCount
attribute [local instance] Classical.propDecidable

def rooted (L N k n : ℕ) (z : Fin L) :=
  univ.filter fun i : (families L N k).Label =>
    (families L N k).degree i = n ∧ anchor L N k i = z ∧ ((regions L N k).row i).Nonempty

theorem mem_rooted {L N k n : ℕ} {z : Fin L} {i : (families L N k).Label} :
    i ∈ rooted L N k n z ↔ (families L N k).degree i = n ∧ anchor L N k i = z ∧
      ((regions L N k).row i).Nonempty := by simp [rooted]

private theorem ball_count {L : ℕ} {ι : Type*} [DecidableEq ι] (z : Fin L) (r : ℕ)
    (S : Fin L → Finset ι) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ((S i).card : ℝ) ≤ b) :
    (((ball z r).biUnion S).card : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ i ∈ ball z r, ((S i).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := ball z r) (t := S))
    _ ≤ ∑ _i ∈ ball z r, b := sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le z r) hb

private theorem arity (G F : Family L) (p : ℕ) (c : (layer G F p).Label) : c.val.2.card = p := by
  have len (n : ℕ) (v : Word G.Label F.Label n) : (unpack n v).2.length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,v⟩ := v
      exact congrArg Nat.succ (ih v)
  obtain ⟨w,_,hw⟩ := mem_image.mp c.property
  rw [← hw]
  exact len p w

private theorem multiplicities {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (m : Multiset ι) (near : ∀ a ∈ m, a ∈ T) (pos : ∀ i ∈ T, 1 ≤ d i) :
    (fun i : ↥T => m.count i.val) ∈ multisets (fun i : ↥T => d i.val) (m.map d).sum := by
  have eq : ∑ i : ↥T, m.count i.val * d i.val = (m.map d).sum := by
    calc
      _ = ∑ i ∈ T, m.count i * d i := Finset.sum_attach T _
      _ = ∑ i ∈ m.toFinset, m.count i * d i := (sum_subset
        (fun i hi => near i (Multiset.mem_toFinset.mp hi))
        (fun i _ miss => by simp [Multiset.count_eq_zero.mpr (fun h => miss (Multiset.mem_toFinset.mpr h))])).symm
      _ = _ := by simpa using (Finset.sum_multiset_map_count m d).symm
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),eq⟩
  have single := single_le_sum (s := (univ : Finset T)) (f := fun j => m.count j.val * d j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [eq] at single
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (pos _ i.property)).trans single)

variable {L N : ℕ}

private abbrev Gens (L N k : ℕ) := generators (families L N k) (cut (k+1))
private abbrev Birth (L N k : ℕ) (j : Fin N) :=
  (layer (Gens L N k) (families L N k) (j.val+1)).Label

private def nearKids (L N k n : ℕ) (z : Fin L) :=
  univ.filter (fun i : (Gens L N k).Label =>
    anchor L N k i.val ∈ ball z (8^(k+1)*n) ∧ ((regions L N k).row i.val).Nonempty)

private theorem birth_mem {k n : ℕ} {z : Fin L} {j : Fin N} {c : Birth L N k j}
    (h : Sum.inr ⟨j,c⟩ ∈ rooted L N (k+1) n z) :
    c.val.1 ∈ rooted L N k ((families L N k).degree c.val.1) z ∧
    (∀ i ∈ c.val.2, i ∈ nearKids L N k n z) ∧
    (families L N k).degree c.val.1 < n ∧ 2*cut k ≤ n := by
  let G := Gens L N k
  let F := families L N k
  let i : (families L N (k+1)).Label := .inr ⟨j,c⟩
  obtain ⟨deg,anchorEq,live⟩ := mem_rooted.mp h
  obtain ⟨seed,children⟩ := birth_positions j c live
  have ⟨root,span⟩ := anchored_span i live
  change anchor L N (k+1) i = z at anchorEq
  rw [anchorEq] at root
  have size := layer_lower G F (fun g => families_lower L N k g.val)
    (families_lower L N k) (j.val+1) c
  have lower : 2*cut k ≤ n := (Nat.mul_le_mul_right _ (by omega : 2 ≤ j.val+1+1)).trans
    (size.trans_eq deg)
  refine ⟨mem_filter.mpr ⟨mem_univ _,rfl,anchorEq,seed⟩,?_,?_,lower⟩
  · intro a ha
    obtain ⟨alive,site⟩ := children a ha
    have left := span z root _ site
    have right := span _ site z root
    rw [deg] at left right
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,left,right⟩,alive⟩
  · change F.degree c.val.1 + (c.val.2.map G.degree).sum = n at deg
    have card := arity G F (j.val+1) c
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < c.val.2.card)
    have pos := (cut_pos k).trans (families_lower L N k a.val)
    have le := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem G.degree ha)
    change G.degree a ≤ _ at le
    change 1 ≤ G.degree a at pos
    change F.degree c.val.1 < n
    omega

def placements (k : ℕ) : ℝ := 2*(8:ℝ)^(k+1)+1

private theorem near_count {k n : ℕ} (z : Fin L) {a : ℝ} (ha : 0 ≤ a)
    (old : ∀ m z, ((rooted L N k m z).card : ℝ) ≤ a^m) (hn : 1 ≤ n) (m : ℕ) :
    ((univ.filter (fun i : ↥(nearKids L N k n z) => (Gens L N k).degree i.val = m)).card : ℝ)
      ≤ (placements k*n*1)*a^m := by
  let r := 8^(k+1)*n
  have inj := card_le_card_of_injOn (s := univ.filter (fun i : ↥(nearKids L N k n z) =>
      (Gens L N k).degree i.val = m)) (t := (ball z r).biUnion (rooted L N k m))
    (fun i => i.val.val) (fun i hi => by
      obtain ⟨site,live⟩ := (mem_filter.mp i.property).2
      exact mem_biUnion.mpr ⟨_,site,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,rfl,live⟩⟩)
    (fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq))
  have h := (Nat.cast_le (α := ℝ)).mpr inj |>.trans (ball_count z r _ (pow_nonneg ha _) (old m))
  apply h.trans (mul_le_mul_of_nonneg_right _ (pow_nonneg ha m))
  dsimp [r,placements]
  push_cast
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

/-- One rotation injects each born key into a seed and the multiplicity
function on the nearby live children. The arity is recovered from their
total multiplicity, so the estimate is independent of the working arity. -/
theorem rooted_step (L N k : ℕ) {a s : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s)
    (old : ∀ m z, ((rooted L N k m z).card : ℝ) ≤ a^m) (z : Fin L) (n : ℕ) :
    ((rooted L N (k+1) n z).card : ℝ) ≤ (rooted L N k n z).card +
      if 2*cut k ≤ n then ∑ b ∈ range n, ((rooted L N k b z).card : ℝ) *
        (a^(n-b)*Real.exp (s*((n-b : ℕ) : ℝ)) *
          Real.exp ((2*placements k*(Real.exp (-s*cut k)/(1-Real.exp (-s))))*n)) else 0 := by
  classical
  let T := nearKids L N k n z
  let G := Gens L N k
  let F := families L N k
  let d (i : ↥T) := G.degree i.val
  let encode : (families L N (k+1)).Label → F.Label ⊕ (F.Label × (↥T → ℕ))
    | .inl i => .inl i.val
    | .inr ⟨_,c⟩ => .inr (c.val.1,fun t => c.val.2.count t.val)
  let S := rooted L N (k+1) n z
  let target := (rooted L N k n z).disjSum (if 2*cut k ≤ n then
    (range n).biUnion (fun b => (rooted L N k b z) ×ˢ multisets d (n-b)) else ∅)
  have maps : ∀ i ∈ S, encode i ∈ target := by
    rintro (i|⟨j,c⟩) hi
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    · obtain ⟨seed,near,lt,large⟩ := birth_mem hi
      apply inr_mem_disjSum.mpr
      simp only [large,↓reduceIte]
      apply mem_biUnion.mpr
      refine ⟨F.degree c.val.1,mem_range.mpr lt,mem_product.mpr ⟨seed,?_⟩⟩
      have eq : F.degree c.val.1 + (c.val.2.map G.degree).sum = n := (mem_filter.mp hi).2.1
      rw [show n-F.degree c.val.1 = (c.val.2.map G.degree).sum by omega]
      exact multiplicities T G.degree _ near (fun t _ => (cut_pos k).trans (families_lower L N k t.val))
  have inject : Set.InjOn encode S := by
    rintro (i|⟨j,c⟩) hi (i'|⟨j',c'⟩) hi' eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · have pair := Sum.inr.inj eq
      have equal : c.val.2 = c'.val.2 := by
        apply Multiset.ext.mpr
        intro t
        by_cases ht : t ∈ T
        · exact congrFun (congrArg Prod.snd pair) ⟨t,ht⟩
        · have absent := fun (h : t ∈ c.val.2) => ht ((birth_mem hi).2.1 t h)
          have absent' := fun (h : t ∈ c'.val.2) => ht ((birth_mem hi').2.1 t h)
          simp [Multiset.count_eq_zero.mpr absent,Multiset.count_eq_zero.mpr absent']
      have sizes := congrArg Multiset.card equal
      rw [arity G F (j.val+1) c,arity G F (j'.val+1) c'] at sizes
      obtain rfl : j = j' := Fin.ext (by omega)
      have seedEq : c.val.1 = c'.val.1 := congrArg (Prod.fst : F.Label × (↥T → ℕ) → F.Label) pair
      have keyEq : c = c' := Subtype.ext (Prod.ext seedEq equal)
      cases keyEq
      rfl
  have bound := (Nat.cast_le (α := ℝ)).mpr (card_le_card_of_injOn encode maps inject)
  dsimp only [target] at bound
  rw [card_disjSum,Nat.cast_add] at bound
  apply bound.trans (add_le_add_right _ _)
  split_ifs with large
  · have hn := (cut_pos k).trans (by omega : cut k ≤ n)
    have sized (b : ℕ) := multiset_count_vertex d (n-b) (cut k) n a2 s0
      (c := placements k) (by dsimp [placements]; positivity) (K := 1) (by norm_num) (cut_pos k)
      (fun t => families_lower L N k t.val.val)
      (near_count z (by linarith : 0 ≤ a) old hn)
    calc
      _ ≤ ∑ b ∈ range n, (((rooted L N k b z) ×ˢ multisets d (n-b)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range n) (t := fun b =>
          (rooted L N k b z) ×ˢ multisets d (n-b)))
      _ ≤ _ := sum_le_sum fun b _ => by
        rw [card_product,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using sized b) (Nat.cast_nonneg _)
  · simp

end ImbrieModel.GraphRotation
