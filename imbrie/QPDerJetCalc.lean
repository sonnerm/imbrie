import imbrie.QPDerJetOne
import imbrie.QPDerFam

/-! # QPDerJetCalc · the weighted jet inventory calculus on lists of families

A copy of the calculus of `QPDerInvW` (`atW`, `invW`, `attach_boundW`, `layer_inventoryW`,
`series_inventoryW`, `fresh_inventoryW`) for lists of families `ℝ → Term L b` evaluated at one
point `u`, with the amplitude replaced by the jet amplitude `Jt t = amp + t · sup |∂ row|`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory QPDerFam
open Birth.Stage (Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ} {b b' : Bool}

section defs
variable (n : Numerics) (ω : ℝ → Disorder) (o : ℤ) (t u : ℝ)

def atJ (d : ℕ) (i : ℤ) (f : ℝ → Term L b) : ℝ :=
  if (f 0).degree = d ∧ (f 0).visit.Mem i then jW n ω o t u f else 0

def atG (d : ℕ) (i : ℤ) (f : ℝ → Term L b) : ℝ :=
  if (f 0).degree = d ∧ (f 0).visit.Mem i then Jt t f u else 0

def invJ (F : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) : ℝ := tally F (atJ n ω o t u d i)

def invG (F : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) : ℝ := tally F (atG t u d i)

def nearJ (d : ℕ) (i : ℤ) (q : ℕ) (x : ℝ → Term L b) : ℝ := ∑ z ∈ around i d, atJ n ω o t u q z x

def nearG (d : ℕ) (i : ℤ) (q : ℕ) (x : ℝ → Term L b) : ℝ := ∑ z ∈ around i d, atG t u q z x

end defs

section jcalc
variable {n : Numerics} {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool} {t u : ℝ}

theorem atJ_nonneg (hε : 0 ≤ n.ε) (ht : 0 ≤ t) (d : ℕ) (i : ℤ) (x : ℝ → Term L b) :
    0 ≤ atJ n ω o t u d i x := by
  unfold atJ; split
  · exact jW_nonneg n hε ω o ht u x
  · exact le_rfl

theorem atG_nonneg (ht : 0 ≤ t) (d : ℕ) (i : ℤ) (x : ℝ → Term L b) : 0 ≤ atG t u d i x := by
  unfold atG; split
  · exact Jt_nonneg ht x u
  · exact le_rfl

theorem nearJ_nonneg (hε : 0 ≤ n.ε) (ht : 0 ≤ t) (d : ℕ) (i : ℤ) (q : ℕ) (x : ℝ → Term L b) :
    0 ≤ nearJ n ω o t u d i q x := Finset.sum_nonneg fun z _ => atJ_nonneg hε ht _ z x

theorem nearG_nonneg (ht : 0 ≤ t) (d : ℕ) (i : ℤ) (q : ℕ) (x : ℝ → Term L b) :
    0 ≤ nearG t u d i q x := Finset.sum_nonneg fun z _ => atG_nonneg ht _ z x

theorem invJ_cons (x : ℝ → Term L b) (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (x :: xs) d i = atJ n ω o t u d i x + invJ n ω o t u xs d i := by
  simp [invJ, tally]

theorem invG_cons (x : ℝ → Term L b) (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) :
    invG t u (x :: xs) d i = atG t u d i x + invG t u xs d i := by
  simp [invG, tally]

theorem invJ_nonneg (hε : 0 ≤ n.ε) (ht : 0 ≤ t) (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) :
    0 ≤ invJ n ω o t u xs d i :=
  List.sum_nonneg fun a ha => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact atJ_nonneg hε ht _ _ y

theorem invG_nonneg (ht : 0 ≤ t) (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) :
    0 ≤ invG t u xs d i :=
  List.sum_nonneg fun a ha => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact atG_nonneg ht _ _ y

theorem invJ_append (xs ys : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (xs ++ ys) d i = invJ n ω o t u xs d i + invJ n ω o t u ys d i := by
  simp only [invJ, tally, List.map_append, List.sum_append]

theorem invJ_filter (hε : 0 ≤ n.ε) (ht : 0 ≤ t) (xs : List (ℝ → Term L b))
    (f : (ℝ → Term L b) → Bool) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (xs.filter f) d i ≤ invJ n ω o t u xs d i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x <;> simp [e, invJ_cons] <;> linarith [atJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε ht d i x]

theorem invJ_vanish (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ)
    (h : ∀ x ∈ xs, (x 0).degree ≠ d) : invJ n ω o t u xs d i = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [invJ_cons, atJ, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem invJ_map (xs : List (ℝ → Term L b)) (f : (ℝ → Term L b) → (ℝ → Term L b)) (c : ℝ)
    (hd : ∀ x, (f x 0).degree = (x 0).degree) (hv : ∀ x, (f x 0).visit = (x 0).visit)
    (ha : ∀ x ∈ xs, jW n ω o t u (f x) ≤ c * jW n ω o t u x) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (xs.map f) d i ≤ c * invJ n ω o t u xs d i := by
  induction xs with
  | nil => simp [invJ, tally]
  | cons x xs ih =>
    rw [List.map_cons, invJ_cons, invJ_cons, mul_add]
    apply add_le_add _ (ih fun y hy => ha y (by simp [hy]))
    by_cases h : (x 0).degree = d ∧ (x 0).visit.Mem i
    · simpa [atJ, hd, hv, h] using ha x (by simp)
    · simp [atJ, hd, hv, h]

theorem invG_map (xs : List (ℝ → Term L b)) (f : (ℝ → Term L b) → (ℝ → Term L b')) (c : ℝ)
    (hd : ∀ x, (f x 0).degree = (x 0).degree) (hv : ∀ x, (f x 0).visit = (x 0).visit)
    (ha : ∀ x ∈ xs, Jt t (f x) u ≤ c * jW n ω o t u x) (d : ℕ) (i : ℤ) :
    invG t u (xs.map f) d i ≤ c * invJ n ω o t u xs d i := by
  induction xs with
  | nil => simp [invG, invJ, tally]
  | cons x xs ih =>
    rw [List.map_cons, invG_cons, invJ_cons, mul_add]
    apply add_le_add _ (ih fun y hy => ha y (by simp [hy]))
    by_cases h : (x 0).degree = d ∧ (x 0).visit.Mem i
    · simpa [atG, atJ, hd, hv, h] using ha x (by simp)
    · simp [atG, atJ, hd, hv, h]

theorem invJ_scaled (hε : 0 ≤ n.ε) (ht : 0 ≤ t) (xs : List (ℝ → Regular L)) (c : ℝ) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (xs.map (fScale c)) d i ≤ |c| * invJ n ω o t u xs d i := by
  refine invJ_map xs (fScale c) |c| (fun _ => rfl) (fun _ => rfl) (fun x _ => ?_) d i
  unfold jW
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Jt_scale ht c x u) (QPDerInvW.wt_nonneg n hε _ _ _)

theorem invJ_finiteWords (M : ℕ) (f : ℕ → List (ℝ → Regular L)) (d : ℕ) (i : ℤ) :
    invJ n ω o t u (fFiniteWords M f) d i = ∑ k ∈ Finset.range M, invJ n ω o t u (f k) d i := by
  induction M with
  | zero => simp [fFiniteWords, invJ, tally]
  | succ k ih =>
    simp [fFiniteWords, List.range_succ, Finset.sum_range_succ, invJ_append, ← ih, fFiniteWords]

theorem near_boundJ (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) (q : ℕ) {X : ℝ}
    (h : ∀ z, invJ n ω o t u xs q z ≤ X) :
    tally xs (nearJ n ω o t u d i q) ≤ (2 * (d : ℝ) + 1) * X := by
  have eq : tally xs (nearJ n ω o t u d i q) = ∑ z ∈ around i d, invJ n ω o t u xs q z := by
    clear h
    induction xs with
    | nil => simp [tally, invJ]
    | cons x xs ih =>
      change nearJ n ω o t u d i q x + tally xs _ =
        ∑ z ∈ _, (atJ n ω o t u q z x + tally xs (atJ n ω o t u q z))
      rw [Finset.sum_add_distrib, ih, nearJ]
      rfl
  rw [eq]
  apply (Finset.sum_le_sum (fun z (_ : z ∈ around i d) => h z)).trans
  have hc : (around i d).card = 2 * d + 1 := by simp [around, Int.card_Icc]; omega
  simp [hc]

theorem near_boundG (xs : List (ℝ → Term L b)) (d : ℕ) (i : ℤ) (q : ℕ) {X : ℝ}
    (h : ∀ z, invG t u xs q z ≤ X) :
    tally xs (nearG t u d i q) ≤ (2 * (d : ℝ) + 1) * X := by
  have eq : tally xs (nearG t u d i q) = ∑ z ∈ around i d, invG t u xs q z := by
    clear h
    induction xs with
    | nil => simp [tally, invG]
    | cons x xs ih =>
      change nearG t u d i q x + tally xs _ =
        ∑ z ∈ _, (atG t u q z x + tally xs (atG t u q z))
      rw [Finset.sum_add_distrib, ih, nearG]
      rfl
  rw [eq]
  apply (Finset.sum_le_sum (fun z (_ : z ∈ around i d) => h z)).trans
  have hc : (around i d).card = 2 * d + 1 := by simp [around, Int.card_Icc]; omega
  simp [hc]

/-! ## One attachment -/

/-- the attachment list of a generator family and a regular family -/
def pairF (g : ℝ → Generator L) (x : ℝ → Regular L) : List (ℝ → Regular L) :=
  if Joins (g 0).visit (x 0).visit then [fBracket g x] else []

theorem pair_boundJ (hε : 0 < n.ε) (ht : 0 ≤ t) {g : ℝ → Generator L} {x : ℝ → Regular L}
    (hg : QUPreLine.Good ω o μ g) (hx : QUPreLine.Good ω o μ x) (i : ℤ) (j d : ℕ) (gd : (g 0).degree = j)
    (sg : Short (g 0)) (sx : Short (x 0)) :
    tally (pairF g x) (atJ n ω o t u d i) ≤
      2 * (atG t u j i g * nearJ n ω o t u d i (d - j) x + nearG t u d i j g * atJ n ω o t u (d - j) i x) := by
  have pos : 0 ≤ 2 * (atG t u j i g * nearJ n ω o t u d i (d - j) x +
      nearG t u d i j g * atJ n ω o t u (d - j) i x) :=
    mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (atG_nonneg (u := u) ht _ _ g) (nearJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le ht _ _ _ x))
      (mul_nonneg (nearG_nonneg (u := u) ht _ _ _ g) (atJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le ht _ _ x)))
  unfold pairF
  split
  · rename_i joined
    simp only [tally, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hit : (fBracket g x 0).degree = d ∧ (fBracket g x 0).visit.Mem i
    · rw [show atJ n ω o t u d i (fBracket g x) = jW n ω o t u (fBracket g x) by simp [atJ, hit]]
      obtain ⟨hd, hi⟩ := hit
      change (g 0).degree + (x 0).degree = d at hd
      change ((g 0).visit.hull (x 0).visit).Mem i at hi
      have xd : (x 0).degree = d - j := by omega
      have len := (hull_len _ _ joined).trans (Nat.add_le_add sg sx)
      have bounds (z : ℤ) (hz : ((g 0).visit.hull (x 0).visit).Mem z) : z ∈ around i d := by
        apply Finset.mem_Icc.mpr
        unfold Ival.Mem Ival.hi Ival.len at *
        omega
      have nearGg : Jt t g u ≤ nearG t u d i j g := by
        have hm : (g 0).visit.Mem (g 0).visit.lo := ⟨le_rfl, by simp [Ival.hi]⟩
        have hz := bounds (g 0).visit.lo ⟨(Ival.left_le_hull (g 0).visit (x 0).visit).1,
          hm.2.trans (Ival.left_le_hull (g 0).visit (x 0).visit).2⟩
        have hh := Finset.single_le_sum (f := fun z => atG t u j z g) (fun z _ => atG_nonneg ht j z g) hz
        simpa [nearG, atG, gd, hm] using hh
      have nearXx : jW n ω o t u x ≤ nearJ n ω o t u d i (d - j) x := by
        have hm : (x 0).visit.Mem (x 0).visit.lo := ⟨le_rfl, by simp [Ival.hi]⟩
        have hz := bounds (x 0).visit.lo ⟨(Ival.right_le_hull (g 0).visit (x 0).visit).1,
          hm.2.trans (Ival.right_le_hull (g 0).visit (x 0).visit).2⟩
        have hh := Finset.single_le_sum (f := fun z => atJ n ω o t u (d - j) z x)
          (fun z _ => atJ_nonneg hε.le ht (d - j) z x) hz
        simpa [nearJ, atJ, xd, hm] using hh
      apply (jW_bracket hε ht hg hx u).trans
      have a0 := Jt_nonneg ht g u
      have x0 := jW_nonneg n hε.le ω o ht u x
      rcases hull_covers _ _ joined hi with h | h
      · rw [show atG t u j i g = Jt t g u by simp only [atG, gd, h, and_self, ite_true]]
        have hh := mul_le_mul_of_nonneg_left nearXx a0
        linarith [mul_nonneg (nearG_nonneg (u := u) ht d i j g) (atJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le ht (d - j) i x)]
      · rw [show atJ n ω o t u (d - j) i x = jW n ω o t u x by simp only [atJ, xd, h, and_self, ite_true]]
        have hh := mul_le_mul_of_nonneg_right nearGg x0
        linarith [mul_nonneg (atG_nonneg (u := u) ht j i g) (nearJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le ht d i (d - j) x)]
    · simpa [atJ, hit] using pos
  · exact pos

theorem attach_boundJ (hε : 0 < n.ε) (ht : 0 ≤ t) (gs : List (ℝ → Generator L))
    (xs : List (ℝ → Regular L)) (j d : ℕ) (i : ℤ)
    (hg : ∀ g ∈ gs, QUPreLine.Good ω o μ g) (hx : ∀ x ∈ xs, QUPreLine.Good ω o μ x)
    (gd : ∀ g ∈ gs, (g 0).degree = j) (sg : ∀ g ∈ gs, Short (g 0)) (sx : ∀ x ∈ xs, Short (x 0))
    {G X : ℝ} (hG : ∀ z, invG t u gs j z ≤ G) (hX : ∀ z, invJ n ω o t u xs (d - j) z ≤ X) :
    invJ n ω o t u (gs.flatMap fun g => fChildren g xs) d i ≤ (4 * (2 * (d : ℝ) + 1)) * G * X := by
  have g0 := (invG_nonneg (u := u) ht gs j i).trans (hG i)
  have x0 := (invJ_nonneg (n := n) (ω := ω) (o := o) hε.le ht xs (d - j) i).trans (hX i)
  have n0 : 0 ≤ 2 * (d : ℝ) + 1 := by positivity
  unfold invJ
  rw [tally_flat]
  have e : ∀ g, fChildren g xs = xs.flatMap (pairF g) := fun g => rfl
  simp only [e, tally_flat]
  apply (tally_le gs fun g hg' => tally_le xs fun x hx' =>
    pair_boundJ hε ht (hg g hg') (hx x hx') i j d (gd g hg') (sg g hg') (sx x hx')).trans
  simp only [tally_mul, tally_add, tally_mul_right]
  have a := mul_le_mul (hG i) (near_boundJ xs d i (d - j) hX)
    (show 0 ≤ tally xs (nearJ n ω o t u d i (d - j)) from List.sum_nonneg fun _ h => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h; exact nearJ_nonneg hε.le ht ..) g0
  have b := mul_le_mul (near_boundG gs d i j hG) (hX i) (invJ_nonneg hε.le ht xs _ i) (mul_nonneg n0 g0)
  have e1 : tally gs (atG t u j i) = invG t u gs j i := rfl
  have e2 : tally xs (atJ n ω o t u (d - j) i) = invJ n ω o t u xs (d - j) i := rfl
  rw [e1, e2]
  linarith

end jcalc

end QPDerJet
