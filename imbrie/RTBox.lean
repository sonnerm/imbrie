import imbrie.RPDefs

/-! # RT · decision T, milestone M1: box agreement (`RT_log.md` §1)

The proposed radius field `rq` of `Params` (`RP_log.md` §2.2) sees, for a fixed sample `ω` and
origin `o`, only the volume `L`, the partition `X.part`, the booking `Σ_g` and the clock `k`. The
rule's box `Q_g` (`RP.boxG`) is computed from the register's **stored cells** (on `ℤ`, possibly
sticking out of `Λ` on either side). This file defines the box read from the partition alone
(`boxP`, with the cells of the partition as the list of cells, `pcells`) and proves:

* `boxP_eq_boxG`: on a register with pairwise disjoint stored cells (`RegInv`) and a state whose
  partition is coherent with it (`PCoh`), `boxP = boxG` for **every** record (selected or not);
* `rqW_mul_eq_thrG`: hence `rqW · δ_{p_g} = thrG` (the window of W4ʰ);
* `RInv.rqW_mul_eq_thrG`: the same from RS's `RInv`.

The argument: inside `Λ` the quotient walk of `PP.preimage` sees a stored cell `d` as the cell
`d ∩ Λ` of the partition and a free site as a singleton cell; outside `Λ` the two walks may differ,
but once a walk has left `Λ` on one side the clipped box reaches the boundary of `Λ` on that side
whatever the walk does (`RelR`, `RelL`). Stored cells clipped at either boundary are the case
`c.hi = min d.hi (L − 1)`, `c.lo = max d.lo 0` of `Agree.stored`. -/

noncomputable section
open scoped Classical

namespace PX.RT

open ImbrieModel PX.PW PX.RS PX.RP

/-! ## §1 One quotient step -/

section Steps

theorem stepR_cases (l : List PP.Iv) (h : ℤ) :
    (∃ c ∈ l, c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi ∧ PP.stepR l h = c.hi) ∨
    ((∀ c ∈ l, ¬ (c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi)) ∧ PP.stepR l h = h + 1) := by
  unfold PP.stepR
  split
  · rename_i c hc
    have h1 := List.find?_some hc
    simp only [decide_eq_true_eq] at h1
    exact Or.inl ⟨c, List.mem_of_find?_eq_some hc, h1.1, h1.2, rfl⟩
  · rename_i hc
    refine Or.inr ⟨fun c hm hcon => ?_, rfl⟩
    have := List.find?_eq_none.1 hc c hm
    simp only [decide_eq_true_eq] at this
    exact this hcon

theorem stepL_cases (l : List PP.Iv) (h : ℤ) :
    (∃ c ∈ l, c.lo ≤ h - 1 ∧ h - 1 ≤ c.hi ∧ PP.stepL l h = c.lo) ∨
    ((∀ c ∈ l, ¬ (c.lo ≤ h - 1 ∧ h - 1 ≤ c.hi)) ∧ PP.stepL l h = h - 1) := by
  unfold PP.stepL
  split
  · rename_i c hc
    have h1 := List.find?_some hc
    simp only [decide_eq_true_eq] at h1
    exact Or.inl ⟨c, List.mem_of_find?_eq_some hc, h1.1, h1.2, rfl⟩
  · rename_i hc
    refine Or.inr ⟨fun c hm hcon => ?_, rfl⟩
    have := List.find?_eq_none.1 hc c hm
    simp only [decide_eq_true_eq] at this
    exact this hcon

theorem stepR_eq (l : List PP.Iv) (h v : ℤ) (hex : ∃ c ∈ l, c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi)
    (hall : ∀ c ∈ l, c.lo ≤ h + 1 → h + 1 ≤ c.hi → c.hi = v) : PP.stepR l h = v := by
  rcases stepR_cases l h with ⟨c, hc, h1, h2, hs⟩ | ⟨hn, -⟩
  · rw [hs]; exact hall c hc h1 h2
  · obtain ⟨c, hc, h1, h2⟩ := hex
    exact absurd ⟨h1, h2⟩ (hn c hc)

theorem stepL_eq (l : List PP.Iv) (h v : ℤ) (hex : ∃ c ∈ l, c.lo ≤ h - 1 ∧ h - 1 ≤ c.hi)
    (hall : ∀ c ∈ l, c.lo ≤ h - 1 → h - 1 ≤ c.hi → c.lo = v) : PP.stepL l h = v := by
  rcases stepL_cases l h with ⟨c, hc, h1, h2, hs⟩ | ⟨hn, -⟩
  · rw [hs]; exact hall c hc h1 h2
  · obtain ⟨c, hc, h1, h2⟩ := hex
    exact absurd ⟨h1, h2⟩ (hn c hc)

end Steps

/-! ## §2 Two lists of cells that agree on `Λ = [0, L − 1]` -/

/-- **Agreement on `Λ`** of the stored cells `cs` (on `ℤ`) and a list `ps` of cells inside `Λ`:
every site of `Λ` lies in a cell of `ps`; a cell of `ps` through a site of a stored cell `d` is
`d ∩ Λ`; a cell of `ps` through a site in no stored cell is that site. -/
structure Agree (L : ℕ) (cs ps : List PP.Iv) : Prop where
  inside : ∀ c ∈ ps, 0 ≤ c.lo ∧ c.hi ≤ (L : ℤ) - 1
  cover : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) - 1 → ∃ c ∈ ps, c.lo ≤ j ∧ j ≤ c.hi
  stored : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) - 1 → ∀ d ∈ cs, d.lo ≤ j → j ≤ d.hi →
    ∀ c ∈ ps, c.lo ≤ j → j ≤ c.hi → c.lo = max d.lo 0 ∧ c.hi = min d.hi ((L : ℤ) - 1)
  free : ∀ j : ℤ, 0 ≤ j → j ≤ (L : ℤ) - 1 → (∀ d ∈ cs, ¬ (d.lo ≤ j ∧ j ≤ d.hi)) →
    ∀ c ∈ ps, c.lo ≤ j → j ≤ c.hi → c.lo = j ∧ c.hi = j

/-- Right ends of the two walks: equal (and not left of `Λ`), or both at or beyond `L − 1`. -/
def RelR (L : ℕ) (T R : ℤ) : Prop := (T = R ∧ -1 ≤ T) ∨ ((L : ℤ) - 1 ≤ T ∧ (L : ℤ) - 1 ≤ R)

/-- Left ends of the two walks: equal (and not right of `Λ`), or both at or before `0`. -/
def RelL (L : ℕ) (T R : ℤ) : Prop := (T = R ∧ T ≤ L) ∨ (T ≤ 0 ∧ R ≤ 0)

section Walk
variable {L : ℕ} {cs ps : List PP.Iv}

theorem stepR_rel (hA : Agree L cs ps) {T R : ℤ} (hr : RelR L T R) :
    RelR L (PP.stepR cs T) (PP.stepR ps R) := by
  have g1 := PP.stepR_gt cs T
  have g2 := PP.stepR_gt ps R
  rcases hr with ⟨rfl, hT⟩ | ⟨h1, h2⟩
  · by_cases hj : T + 1 ≤ (L : ℤ) - 1
    · obtain ⟨c, hc, hc1, hc2⟩ := hA.cover (T + 1) (by omega) hj
      rcases stepR_cases cs T with ⟨d, hd, h1, h2, hs⟩ | ⟨hn, hs⟩
      · have hps : PP.stepR ps T = min d.hi ((L : ℤ) - 1) :=
          stepR_eq ps T _ ⟨c, hc, hc1, hc2⟩ fun c' hc' h1' h2' =>
            (hA.stored _ (by omega) hj d hd h1 h2 c' hc' h1' h2').2
        rw [hs, hps]
        unfold RelR
        omega
      · have hps : PP.stepR ps T = T + 1 :=
          stepR_eq ps T _ ⟨c, hc, hc1, hc2⟩ fun c' hc' h1' h2' =>
            (hA.free _ (by omega) hj hn c' hc' h1' h2').2
        rw [hs, hps]
        exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem stepL_rel (hA : Agree L cs ps) {T R : ℤ} (hr : RelL L T R) :
    RelL L (PP.stepL cs T) (PP.stepL ps R) := by
  have g1 := PP.stepL_lt cs T
  have g2 := PP.stepL_lt ps R
  rcases hr with ⟨rfl, hT⟩ | ⟨h1, h2⟩
  · by_cases hj : 0 ≤ T - 1
    · obtain ⟨c, hc, hc1, hc2⟩ := hA.cover (T - 1) hj (by omega)
      rcases stepL_cases cs T with ⟨d, hd, h1, h2, hs⟩ | ⟨hn, hs⟩
      · have hps : PP.stepL ps T = max d.lo 0 :=
          stepL_eq ps T _ ⟨c, hc, hc1, hc2⟩ fun c' hc' h1' h2' =>
            (hA.stored _ hj (by omega) d hd h1 h2 c' hc' h1' h2').1
        rw [hs, hps]
        unfold RelL
        omega
      · have hps : PP.stepL ps T = T - 1 :=
          stepL_eq ps T _ ⟨c, hc, hc1, hc2⟩ fun c' hc' h1' h2' =>
            (hA.free _ hj (by omega) hn c' hc' h1' h2').1
        rw [hs, hps]
        exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem iterR_rel (hA : Agree L cs ps) (d : ℕ) :
    ∀ {T R : ℤ}, RelR L T R → RelR L (PP.iterR cs d T) (PP.iterR ps d R) := by
  induction d with
  | zero => intro T R h; exact h
  | succ d ih => intro T R h; exact ih (stepR_rel hA h)

theorem iterL_rel (hA : Agree L cs ps) (d : ℕ) :
    ∀ {T R : ℤ}, RelL L T R → RelL L (PP.iterL cs d T) (PP.iterL ps d R) := by
  induction d with
  | zero => intro T R h; exact h
  | succ d ih => intro T R h; exact ih (stepL_rel hA h)

end Walk

/-! ## §3 The snap -/

theorem foldl_max_spec (m : List PP.Iv) (x : ℤ) :
    x ≤ m.foldl (fun a c => max a c.hi) x ∧ (∀ c ∈ m, c.hi ≤ m.foldl (fun a c => max a c.hi) x) ∧
    (m.foldl (fun a c => max a c.hi) x = x ∨ ∃ c ∈ m, m.foldl (fun a c => max a c.hi) x = c.hi) := by
  induction m generalizing x with
  | nil => simp
  | cons c m ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    obtain ⟨h1, h2, h3⟩ := ih (max x c.hi)
    refine ⟨le_trans (le_max_left _ _) h1, ⟨le_trans (le_max_right _ _) h1, h2⟩, ?_⟩
    rcases h3 with h | ⟨c', hc', h⟩
    · rcases max_choice x c.hi with h' | h'
      · left; rw [h, h']
      · right; left; rw [h, h']
    · right; right; exact ⟨c', hc', h⟩

theorem foldl_min_spec (m : List PP.Iv) (x : ℤ) :
    m.foldl (fun a c => min a c.lo) x ≤ x ∧ (∀ c ∈ m, m.foldl (fun a c => min a c.lo) x ≤ c.lo) ∧
    (m.foldl (fun a c => min a c.lo) x = x ∨ ∃ c ∈ m, m.foldl (fun a c => min a c.lo) x = c.lo) := by
  induction m generalizing x with
  | nil => simp
  | cons c m ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    obtain ⟨h1, h2, h3⟩ := ih (min x c.lo)
    refine ⟨le_trans h1 (min_le_left _ _), ⟨le_trans h1 (min_le_right _ _), h2⟩, ?_⟩
    rcases h3 with h | ⟨c', hc', h⟩
    · rcases min_choice x c.lo with h' | h'
      · left; rw [h, h']
      · right; left; rw [h, h']
    · right; right; exact ⟨c', hc', h⟩

theorem snapHi_spec (l : List PP.Iv) (I : PP.Iv) :
    I.hi ≤ PP.snapHi l I ∧ (∀ c ∈ l, c.Meets I → c.hi ≤ PP.snapHi l I) ∧
    (PP.snapHi l I = I.hi ∨ ∃ c ∈ l, c.Meets I ∧ PP.snapHi l I = c.hi) := by
  obtain ⟨h1, h2, h3⟩ := foldl_max_spec (l.filter fun c => decide (c.Meets I)) I.hi
  refine ⟨h1, fun c hc hm => h2 c (List.mem_filter.2 ⟨hc, by simpa using hm⟩), ?_⟩
  rcases h3 with h | ⟨c, hc, h⟩
  · exact Or.inl h
  · obtain ⟨hc, hm⟩ := List.mem_filter.1 hc
    exact Or.inr ⟨c, hc, by simpa using hm, h⟩

theorem snapLo_spec (l : List PP.Iv) (I : PP.Iv) :
    PP.snapLo l I ≤ I.lo ∧ (∀ c ∈ l, c.Meets I → PP.snapLo l I ≤ c.lo) ∧
    (PP.snapLo l I = I.lo ∨ ∃ c ∈ l, c.Meets I ∧ PP.snapLo l I = c.lo) := by
  obtain ⟨h1, h2, h3⟩ := foldl_min_spec (l.filter fun c => decide (c.Meets I)) I.lo
  refine ⟨h1, fun c hc hm => h2 c (List.mem_filter.2 ⟨hc, by simpa using hm⟩), ?_⟩
  rcases h3 with h | ⟨c, hc, h⟩
  · exact Or.inl h
  · obtain ⟨hc, hm⟩ := List.mem_filter.1 hc
    exact Or.inr ⟨c, hc, by simpa using hm, h⟩

section Snap
variable {L : ℕ} {cs ps : List PP.Iv}

theorem snapHi_min (hA : Agree L cs ps) {I : PP.Iv} (h0 : 0 ≤ I.lo) (h1 : I.hi ≤ (L : ℤ) - 1) :
    min (PP.snapHi cs I) ((L : ℤ) - 1) = min (PP.snapHi ps I) ((L : ℤ) - 1) := by
  have hI := I.le
  obtain ⟨t1, t2, t3⟩ := snapHi_spec cs I
  obtain ⟨r1, r2, r3⟩ := snapHi_spec ps I
  apply le_antisymm
  · rcases t3 with ht | ⟨d, hd, ⟨m1, m2⟩, ht⟩
    · omega
    · have hdle := d.le
      obtain ⟨c, hc, hc1, hc2⟩ := hA.cover (max d.lo I.lo) (by omega) (by omega)
      have hcd := hA.stored (max d.lo I.lo) (by omega) (by omega) d hd (by omega) (by omega)
        c hc hc1 hc2
      have := r2 c hc ⟨by omega, by omega⟩
      omega
  · rcases r3 with hr | ⟨c, hc, ⟨m1, m2⟩, hr⟩
    · omega
    · have hci := hA.inside c hc
      have hcle := c.le
      by_cases hex : ∃ d ∈ cs, d.lo ≤ max c.lo I.lo ∧ max c.lo I.lo ≤ d.hi
      · obtain ⟨d, hd, hd1, hd2⟩ := hex
        have hcd := hA.stored (max c.lo I.lo) (by omega) (by omega) d hd hd1 hd2 c hc
          (by omega) (by omega)
        have := t2 d hd ⟨by omega, by omega⟩
        omega
      · push Not at hex
        have hcd := hA.free (max c.lo I.lo) (by omega) (by omega)
          (fun d hd h => by have := hex d hd h.1; omega) c hc (by omega) (by omega)
        omega

theorem snapLo_max (hA : Agree L cs ps) {I : PP.Iv} (h0 : 0 ≤ I.lo) (h1 : I.hi ≤ (L : ℤ) - 1) :
    max (PP.snapLo cs I) 0 = max (PP.snapLo ps I) 0 := by
  have hI := I.le
  obtain ⟨t1, t2, t3⟩ := snapLo_spec cs I
  obtain ⟨r1, r2, r3⟩ := snapLo_spec ps I
  apply le_antisymm
  · rcases r3 with hr | ⟨c, hc, ⟨m1, m2⟩, hr⟩
    · omega
    · have hci := hA.inside c hc
      have hcle := c.le
      by_cases hex : ∃ d ∈ cs, d.lo ≤ min c.hi I.hi ∧ min c.hi I.hi ≤ d.hi
      · obtain ⟨d, hd, hd1, hd2⟩ := hex
        have hcd := hA.stored (min c.hi I.hi) (by omega) (by omega) d hd hd1 hd2 c hc
          (by omega) (by omega)
        have := t2 d hd ⟨by omega, by omega⟩
        omega
      · push Not at hex
        have hcd := hA.free (min c.hi I.hi) (by omega) (by omega)
          (fun d hd h => by have := hex d hd h.1; omega) c hc (by omega) (by omega)
        omega
  · rcases t3 with ht | ⟨d, hd, ⟨m1, m2⟩, ht⟩
    · omega
    · have hdle := d.le
      obtain ⟨c, hc, hc1, hc2⟩ := hA.cover (min d.hi I.hi) (by omega) (by omega)
      have hcd := hA.stored (min d.hi I.hi) (by omega) (by omega) d hd (by omega) (by omega)
        c hc hc1 hc2
      have := r2 c hc ⟨by omega, by omega⟩
      omega

/-- **The two preimages agree on `Λ`**: their left ends agree after `max · 0`, their right ends
after `min · (L − 1)`. -/
theorem preimage_agree (hA : Agree L cs ps) {I : PP.Iv} (h0 : 0 ≤ I.lo) (h1 : I.hi ≤ (L : ℤ) - 1)
    (d : ℕ) :
    max (PP.preimage cs I d).lo 0 = max (PP.preimage ps I d).lo 0 ∧
    min (PP.preimage cs I d).hi ((L : ℤ) - 1) = min (PP.preimage ps I d).hi ((L : ℤ) - 1) := by
  have hI := I.le
  constructor
  · have hs := snapLo_max hA h0 h1
    have a1 := (snapLo_spec cs I).1
    have a2 := (snapLo_spec ps I).1
    have hr : RelL L (PP.snapLo cs I) (PP.snapLo ps I) := by unfold RelL; omega
    have := iterL_rel hA d hr
    show max (PP.iterL cs d (PP.snapLo cs I)) 0 = max (PP.iterL ps d (PP.snapLo ps I)) 0
    unfold RelL at this
    omega
  · have hs := snapHi_min hA h0 h1
    have a1 := (snapHi_spec cs I).1
    have a2 := (snapHi_spec ps I).1
    have hr : RelR L (PP.snapHi cs I) (PP.snapHi ps I) := by unfold RelR; omega
    have := iterR_rel hA d hr
    show min (PP.iterR cs d (PP.snapHi cs I)) ((L : ℤ) - 1) =
      min (PP.iterR ps d (PP.snapHi ps I)) ((L : ℤ) - 1)
    unfold RelR at this
    omega

end Snap

/-- The preimage contains the interval. -/
theorem preimage_lo_le (l : List PP.Iv) (I : PP.Iv) (d : ℕ) : (PP.preimage l I d).lo ≤ I.lo :=
  (PP.iterL_le l d _).trans (snapLo_spec l I).1

theorem le_preimage_hi (l : List PP.Iv) (I : PP.Iv) (d : ℕ) : I.hi ≤ (PP.preimage l I d).hi :=
  (snapHi_spec l I).1.trans (PP.le_iterR l d _)

/-! ## §4 The box depends on the context only through its trace on `Λ` -/

theorem boxOf_congr {o : ℤ} {L : ℕ} {J J' : PP.Iv} (r : ℕ) (hlo : max J.lo 0 = max J'.lo 0)
    (hhi : min J.hi ((L : ℤ) - 1) = min J'.hi ((L : ℤ) - 1)) : boxOf o L J r = boxOf o L J' r := by
  have h1 := J.le
  have h2 := J'.le
  unfold boxOf absIv Birth.Geometry.Ival.clip Birth.Geometry.Ival.pad Birth.Geometry.Ival.ofEnds
  simp only [Birth.Geometry.Ival.hi]
  have e1 : max (o + J.lo - (r : ℤ)) o = max (o + J'.lo - (r : ℤ)) o := by
    have aux : ∀ x : ℤ, max (o + x - (r : ℤ)) o = o + max (max x 0 - (r : ℤ)) 0 :=
      fun x => by omega
    rw [aux, aux, hlo]
  have toNat_eq : ∀ a b : ℤ, a ≤ b →
      o + a - (r : ℤ) + (((o + b - (o + a)).toNat + 2 * r : ℕ) : ℤ) = o + b + (r : ℤ) := by
    intro a b hab
    have hnn : 0 ≤ o + b - (o + a) := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hnn]
    ring
  rw [toNat_eq J.lo J.hi h1, toNat_eq J'.lo J'.hi h2]
  have e2 : min (o + J.hi + (r : ℤ)) (o + (L : ℤ) - 1) =
      min (o + J'.hi + (r : ℤ)) (o + (L : ℤ) - 1) := by
    have aux : ∀ x : ℤ, min (o + x + (r : ℤ)) (o + (L : ℤ) - 1) =
        o + min (min x ((L : ℤ) - 1) + (r : ℤ)) ((L : ℤ) - 1) := fun x => by omega
    rw [aux, aux, hhi]
  rw [e1, e2]

/-! ## §5 The partition as a list of cells -/

section Part
variable {L : ℕ}

theorem cut_le_L (Q : Partition L) (k : Fin (Q.n + 1)) : Q.cut k ≤ L := by
  have := Q.mono.monotone (Fin.le_last k)
  rwa [Q.last] at this

theorem cut_lt_succ (Q : Partition L) (c : Fin Q.n) : Q.cut c.castSucc < Q.cut c.succ :=
  Q.mono (Fin.castSucc_lt_succ)

/-- A cell of the partition as an integer interval `[cut c, cut (c+1) − 1]`. -/
def pIv (Q : Partition L) (c : Fin Q.n) : PP.Iv :=
  ⟨(Q.cut c.castSucc : ℤ), (Q.cut c.succ : ℤ) - 1, by have := cut_lt_succ Q c; omega⟩

/-- **The cells of the partition**, as the list of cells read by `PP.preimage`. -/
def pcells (Q : Partition L) : List PP.Iv := List.ofFn (pIv Q)

theorem mem_pcells {Q : Partition L} {c : PP.Iv} : c ∈ pcells Q ↔ ∃ c', pIv Q c' = c := by
  simp [pcells, List.mem_ofFn]

/-- The site `j ∈ [0, L − 1]` of `ℤ` as a site of `Fin L`. -/
def site (j : ℤ) (h0 : 0 ≤ j) (h1 : j ≤ (L : ℤ) - 1) : Fin L := ⟨j.toNat, by omega⟩

theorem site_val {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ (L : ℤ) - 1) :
    (((site j h0 h1 : Fin L).val : ℕ) : ℤ) = j := by
  simp [site]; omega

theorem mem_pIv_iff (Q : Partition L) (c : Fin Q.n) {j : ℤ} (h0 : 0 ≤ j) (h1 : j ≤ (L : ℤ) - 1) :
    ((pIv Q c).lo ≤ j ∧ j ≤ (pIv Q c).hi) ↔ site j h0 h1 ∈ Q.cell c := by
  rw [Q.mem_cell]
  have := site_val h0 h1
  simp only [pIv]
  omega

/-- A cell that is the clip of a stored cell `d` is `[max d.lo 0, min d.hi (L − 1)]`. -/
theorem pIv_of_clip (Q : Partition L) (c : Fin Q.n) (d : PP.Iv) (h : Q.cell c = clip L d) :
    (pIv Q c).lo = max d.lo 0 ∧ (pIv Q c).hi = min d.hi ((L : ℤ) - 1) := by
  have hab := cut_lt_succ Q c
  have hbL := cut_le_L Q c.succ
  have hd := d.le
  set a := Q.cut c.castSucc with ha
  set b := Q.cut c.succ with hb
  have key : ∀ x : ℕ, x < L → (a ≤ x ∧ x < b ↔ d.lo ≤ (x : ℤ) ∧ (x : ℤ) ≤ d.hi) := by
    intro x hx
    have h1 : (⟨x, hx⟩ : Fin L) ∈ Q.cell c ↔ a ≤ x ∧ x < b := Q.mem_cell
    have h2 : (⟨x, hx⟩ : Fin L) ∈ clip L d ↔ d.lo ≤ (x : ℤ) ∧ (x : ℤ) ≤ d.hi := mem_clip
    rw [← h1, ← h2, h]
  have sa := (key a (by omega)).1 ⟨le_rfl, hab⟩
  have sb := (key (b - 1) (by omega)).1 ⟨by omega, by omega⟩
  push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at sb
  have hm := (key (max d.lo 0).toNat (by omega)).2 (by omega)
  have hn := (key (min d.hi ((L : ℤ) - 1)).toNat (by omega)).2 (by omega)
  simp only [pIv]
  omega

/-- A singleton cell `{i}` is `[i, i]`. -/
theorem pIv_of_single (Q : Partition L) (c : Fin Q.n) (i : Fin L) (h : Q.cell c = {i}) :
    (pIv Q c).lo = i.val ∧ (pIv Q c).hi = i.val := by
  have hab := cut_lt_succ Q c
  have hbL := cut_le_L Q c.succ
  have key : ∀ x : ℕ, ∀ hx : x < L, Q.cut c.castSucc ≤ x → x < Q.cut c.succ → x = i.val := by
    intro x hx h1 h2
    have hm : (⟨x, hx⟩ : Fin L) ∈ Q.cell c := Q.mem_cell.2 ⟨h1, h2⟩
    rw [h, Finset.mem_singleton] at hm
    exact congrArg Fin.val hm
  have ea := key (Q.cut c.castSucc) (by omega) le_rfl hab
  have eb := key (Q.cut c.succ - 1) (by omega) (by omega) (by omega)
  simp only [pIv]
  omega

/-- **Coherence gives agreement**: on a register with pairwise disjoint stored cells and a
partition coherent with it (`PCoh`), the stored cells and the cells of the partition agree on `Λ`. -/
theorem agree_of_pcoh {X : State L} {R : PP.Reg}
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh X R) :
    Agree L R.cells (pcells X.part) where
  inside := by
    intro c hc
    obtain ⟨c', rfl⟩ := mem_pcells.1 hc
    have := cut_le_L X.part c'.succ
    simp only [pIv]
    omega
  cover := by
    intro j h0 h1
    refine ⟨pIv X.part (X.part.cellOf (site j h0 h1)), mem_pcells.2 ⟨_, rfl⟩, ?_⟩
    exact (mem_pIv_iff X.part _ h0 h1).2 (X.part.mem_cellOf _)
  stored := by
    intro j h0 h1 d hd' hd1 hd2 c hc hc1 hc2
    obtain ⟨c', rfl⟩ := mem_pcells.1 hc
    have hi := (mem_pIv_iff X.part c' h0 h1).1 ⟨hc1, hc2⟩
    have hsv := site_val h0 h1
    cases hpart : X.isPart c'
    · obtain ⟨i', hcell, hno⟩ := hp.free c' hpart
      rw [hcell, Finset.mem_singleton] at hi
      exact absurd (mem_clip.2 (by rw [← hi]; omega)) (hno d hd')
    · obtain ⟨d', hd'', hcell⟩ := hp.stored c' hpart
      have hin := hi
      rw [hcell, mem_clip] at hin
      have hdd : d = d' := by
        by_contra hne
        have : Std.Symm (fun c c' : PP.Iv => ¬ c.Meets c') :=
          ⟨fun a b h hm => h ⟨hm.2, hm.1⟩⟩
        have := hd.forall hd' hd'' hne
        exact this ⟨by omega, by omega⟩
      subst hdd
      exact pIv_of_clip X.part c' d hcell
  free := by
    intro j h0 h1 hn c hc hc1 hc2
    obtain ⟨c', rfl⟩ := mem_pcells.1 hc
    have hi := (mem_pIv_iff X.part c' h0 h1).1 ⟨hc1, hc2⟩
    have hsv := site_val h0 h1
    cases hpart : X.isPart c'
    · obtain ⟨i', hcell, -⟩ := hp.free c' hpart
      have hs := pIv_of_single X.part c' i' hcell
      rw [hcell, Finset.mem_singleton] at hi
      rw [← hi] at hs
      omega
    · obtain ⟨d', hd'', hcell⟩ := hp.stored c' hpart
      rw [hcell, mem_clip] at hi
      exact absurd ⟨by omega, by omega⟩ (hn d' hd'')

theorem ivOf_bounds (S : Finset (Fin L)) :
    (0 ≤ (ivOf S).lo ∧ (ivOf S).hi ≤ (L : ℤ) - 1) ∨ ((ivOf S).lo = 0 ∧ (ivOf S).hi = 0 ∧ L = 0) := by
  unfold ivOf
  split_ifs with h
  · left
    have := (S.max' h).isLt
    simp only
    omega
  · rcases Nat.eq_zero_or_pos L with hL | hL
    · right; exact ⟨rfl, rfl, hL⟩
    · left; simp only; omega

/-- Cells of a register with `RegInv` are pairwise disjoint. -/
theorem cells_disjoint_of_regInv {par : PP.RegParams} {k : ℕ} {R : PP.Reg} (h : RegInv par k R) :
    R.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  cases k with
  | zero =>
    have : R = emptyReg := h
    subst this
    exact List.Pairwise.nil
  | succ k => exact h.cells_disjoint

end Part

/-! ## §6 The box and the window read from the partition -/

section Window
variable (bp : BoxPar) (P : Params)

/-- **The context read from the partition**: `PP.preimage` with the cells of the partition. -/
def ctxP {L : ℕ} (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) : PP.Iv :=
  PP.preimage (pcells Q) (ivOf (Q.phys book)) (12 * P.a k)

/-- **The box read from the volume, the partition, the booking and the clock** (the proposed
inputs of `rq`): `boxOf` of `ctxP`, padding `h_{k−1} + 1`. -/
def boxP (o : ℤ) (L : ℕ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) :
    Birth.Geometry.Ival :=
  boxOf o L (ctxP P Q book k) (reach bp P k + 1)

/-- **The proposed radius** `rq`: the coordinate radius of `boxP` for the sample `ω`. Its
signature after `bp P ω o` is the one of proposal T,
`(L : ℕ) → (Pt : Partition L) → Finset (Fin Pt.n) → ℕ → ℝ`. -/
def rqW (ω : Disorder) (o : ℤ) (L : ℕ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) : ℝ :=
  rad ω (boxP bp P o L Q book k)

variable {bp P}

/-- **M1, box agreement.** On a register with pairwise disjoint stored cells and a state coherent
with it, the box read from the partition is the rule's box `Q_g`, for every record. -/
theorem boxP_eq_boxG {L : ℕ} {o : ℤ} {X : State L} {R : PP.Reg}
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh X R) (i : X.ord.idx) :
    boxP bp P o L X.part (X.ord.entry i).book X.k = boxG bp P o R X i := by
  unfold boxP boxG ctxP ctxG
  have hA := agree_of_pcoh hd hp
  rcases ivOf_bounds (X.part.phys (X.ord.entry i).book) with ⟨h0, h1⟩ | ⟨h0, h1, hL⟩
  · obtain ⟨e1, e2⟩ := preimage_agree hA h0 h1 (12 * P.a X.k)
    exact boxOf_congr _ e1.symm e2.symm
  · have a1 := preimage_lo_le (pcells X.part) (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
    have a2 := le_preimage_hi (pcells X.part) (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
    have b1 := preimage_lo_le R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
    have b2 := le_preimage_hi R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
    have hL' : (L : ℤ) = 0 := by exact_mod_cast hL
    apply boxOf_congr <;> omega

/-- **M1, the window.** `rqW · δ_{p_g} = thrG` (= `r_{Q_g} ε^{κ p_g}`) for every record. -/
theorem rqW_mul_eq_thrG {L : ℕ} {ω : Disorder} {o : ℤ} {X : State L} {R : PP.Reg}
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh X R) (i : X.ord.idx) :
    rqW bp P ω o L X.part (X.ord.entry i).book X.k * P.δ (X.ord.entry i).grade =
      thrG bp P ω o R X i := by
  unfold rqW thrG
  rw [boxP_eq_boxG hd hp]

/-- **M1 from `RInv`** (the register invariant of RS, between steps). -/
theorem RInv.rqW_mul_eq_thrG {L : ℕ} {ω : Disorder} {o : ℤ} {par : PP.RegParams} {Y : GState L}
    {R : PP.Reg} (h : RInv par Y R) (i : Y.st.ord.idx) :
    rqW bp P ω o L Y.st.part (Y.st.ord.entry i).book Y.st.k * P.δ (Y.st.ord.entry i).grade =
      thrG bp P ω o R Y.st i :=
  PX.RT.rqW_mul_eq_thrG (cells_disjoint_of_regInv h.reg) h.part i

end Window

end PX.RT
