import imbrie.PrefixInventoryGeometry

/-! A local count for a single commutator attachment. -/
noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.Prefix.Inventory
open Birth.Geometry (Ival)
variable {L : ℕ} {b : Bool} {α β : Type*}

def tally (xs : List α) (f : α → ℝ) := (xs.map f).sum

theorem tally_le (xs : List α) {f g : α → ℝ} (h : ∀ x ∈ xs, f x ≤ g x) : tally xs f ≤ tally xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact add_le_add (h _ (by simp)) (ih fun x hx => h _ (by simp [hx]))

theorem tally_add (xs : List α) (f g : α → ℝ) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    change (f a+g a) + tally xs _ = (f a+tally xs f) + (g a+tally xs g)
    rw [ih]
    abel

theorem tally_mul (xs : List α) (c : ℝ) (f : α → ℝ) :
    tally xs (fun x => c*f x) = c*tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih => change c*f a + tally xs _ = c*(f a+tally xs f); rw [ih,mul_add]

theorem tally_mul_right (xs : List α) (c : ℝ) (f : α → ℝ) :
    tally xs (fun x => f x*c) = tally xs f*c := by simpa only [mul_comm] using tally_mul xs c f

theorem tally_flat (xs : List α) (g : α → List β) (f : β → ℝ) :
    tally (xs.flatMap g) f = tally xs (fun x => tally (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [tally, List.flatMap_cons] using ih

def atSite (d : ℕ) (i : ℤ) (x : Term L b) := if x.degree = d ∧ x.visit.Mem i then amp x else 0

theorem site_nonneg (d : ℕ) (i : ℤ) (x : Term L b) : 0 ≤ atSite d i x := by
  unfold atSite
  split <;> simp [amp_nonneg]

theorem inv_tally (xs : List (Term L b)) (d : ℕ) (i : ℤ) : inv xs d i = tally xs (atSite d i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.degree = d ∧ x.visit.Mem i <;> simp [inv,tally,atSite,h] at * <;> exact ih

def around (i : ℤ) (d : ℕ) : Finset ℤ := Finset.Icc (i-d) (i+d)

def nearby (d : ℕ) (i : ℤ) (q : ℕ) (x : Term L b) := ∑ z ∈ around i d, atSite q z x

theorem near_nonneg (d : ℕ) (i : ℤ) (q : ℕ) (x : Term L b) : 0 ≤ nearby d i q x :=
  Finset.sum_nonneg fun z _ => site_nonneg _ z x

theorem near_bound (xs : List (Term L b)) (d : ℕ) (i : ℤ) (q : ℕ) {X : ℝ}
    (h : ∀ z, inv xs q z ≤ X) : tally xs (nearby d i q) ≤ (2*(d:ℝ)+1)*X := by
  have eq : tally xs (nearby d i q) = ∑ z ∈ around i d, inv xs q z := by
    clear h
    simp only [inv_tally]
    induction xs with
    | nil => simp [tally]
    | cons x xs ih =>
      change nearby d i q x + tally xs _ = ∑ z ∈ _, (atSite q z x + tally xs (atSite q z))
      rw [Finset.sum_add_distrib,ih,nearby]
  rw [eq]
  apply (Finset.sum_le_sum (fun z (_ : z ∈ around i d) => h z)).trans
  have hc : (around i d).card = 2*d+1 := by simp [around,Int.card_Icc]; omega
  simp [hc]

def pair (g : Generator L) (x : Regular L) := if Joins g.visit x.visit then [bracket g x] else []

private theorem pair_bound (g : Generator L) (x : Regular L) (i : ℤ) (j d : ℕ)
    (gd : g.degree = j) (sg : Short g) (sx : Short x) :
    tally (pair g x) (atSite d i) ≤ 2*(atSite j i g * nearby d i (d-j) x +
      nearby d i j g * atSite (d-j) i x) := by
  have pos : 0 ≤ 2*(atSite j i g * nearby d i (d-j) x + nearby d i j g * atSite (d-j) i x) := by
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (site_nonneg ..) (near_nonneg ..))
      (mul_nonneg (near_nonneg ..) (site_nonneg ..)))
  unfold pair
  split
  · rename_i joined
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases hit : (bracket g x).degree = d ∧ (bracket g x).visit.Mem i
    · rw [show atSite d i (bracket g x) = amp (bracket g x) by simp [atSite,hit]]
      obtain ⟨hd,hi⟩ := hit
      change g.degree + x.degree = d at hd
      change (g.visit.hull x.visit).Mem i at hi
      have xd : x.degree = d-j := by omega
      have len := (hull_len _ _ joined).trans (Nat.add_le_add sg sx)
      have bounds (z : ℤ) (hz : (g.visit.hull x.visit).Mem z) : z ∈ around i d := by
        apply Finset.mem_Icc.mpr
        unfold Ival.Mem Ival.hi Ival.len at *
        omega
      have near {c : Bool} (y : Term L c) (q : ℕ) (eq : y.degree = q)
          (inc : y.visit ≤ g.visit.hull x.visit) : amp y ≤ nearby d i q y := by
        have hm : y.visit.Mem y.visit.lo := ⟨le_rfl,by simp [Ival.hi]⟩
        have hz := bounds y.visit.lo ⟨inc.1,hm.2.trans inc.2⟩
        have hh := Finset.single_le_sum (f := fun z => atSite q z y) (fun z _ => site_nonneg q z y) hz
        simpa [nearby,atSite,eq,hm] using hh
      apply (amp_bracket g x).trans
      rcases hull_covers _ _ joined hi with h | h
      · rw [show atSite j i g = amp g by simp [atSite,gd,h]]
        have hh := mul_le_mul_of_nonneg_left (near x _ xd (Ival.right_le_hull ..)) (amp_nonneg g)
        nlinarith [mul_nonneg (near_nonneg d i j g) (site_nonneg (d-j) i x)]
      · rw [show atSite (d-j) i x = amp x by simp [atSite,xd,h]]
        have hh := mul_le_mul_of_nonneg_right (near g _ gd (Ival.left_le_hull ..)) (amp_nonneg x)
        nlinarith [mul_nonneg (site_nonneg j i g) (near_nonneg d i (d-j) x)]
    · simpa [atSite,hit] using pos
  · exact pos

theorem attach_bound (gs : List (Generator L)) (xs : List (Regular L)) (j d : ℕ) (i : ℤ)
    (gd : ∀ g ∈ gs, g.degree = j) (sg : ∀ g ∈ gs, Short g) (sx : ∀ x ∈ xs, Short x)
    {G X : ℝ} (hg : ∀ z, inv gs j z ≤ G) (hx : ∀ z, inv xs (d-j) z ≤ X) :
    inv (gs.flatMap fun g => children g xs) d i ≤ (4*(2*(d:ℝ)+1)) * G * X := by
  have g0 := (inv_nonneg gs j i).trans (hg i)
  have x0 := (inv_nonneg xs (d-j) i).trans (hx i)
  have n0 : 0 ≤ 2*(d:ℝ)+1 := by positivity
  simp only [inv_tally,tally_flat,children]
  change tally gs (fun g => tally xs (fun x => tally (pair g x) (atSite d i))) ≤ _
  apply (tally_le gs fun g hg' => tally_le xs fun x hx' => pair_bound g x i j d (gd g hg') (sg g hg') (sx x hx')).trans
  simp only [tally_mul,tally_add,tally_mul_right,← inv_tally]
  have a := mul_le_mul (hg i) (near_bound xs d i (d-j) hx)
    (show 0 ≤ tally xs (nearby d i (d-j)) from List.sum_nonneg fun _ h => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact near_nonneg ..) g0
  have b := mul_le_mul (near_bound gs d i j hg) (hx i) (inv_nonneg xs _ i) (mul_nonneg n0 g0)
  linarith

end ImbrieModel.Prefix.Inventory
