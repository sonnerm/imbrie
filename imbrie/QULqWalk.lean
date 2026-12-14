import imbrie.RTBox
import imbrie.PPDefs
import imbrie.PPLemmas
import imbrie.PPA0

/-! # QULqWalk · the quotient collar of a register: one-sided length and agreement of two registers (worker QULq)

Round of 2026-12-07 21:00, item 3, row `QULq`. Log: `QU_LQ_log.md`.

The window box of a record (`RT.boxP`) is the `12 a`-cell collar `PP.preimage cells I (12 a)` of its booking
`I`, padded by `reach + 1`. Here, for a list of pairwise disjoint stored cells (no run, no sample):

* §1 the first cell after a boundary (`firstR`, `firstL`: `GoodZ` and exactly one cell, boundary versions of
  `PP.A0.q_stepR`/`q_stepL`); the snap of an interval starts and ends at boundaries (`snap_boundL/R`) and its
  first (last) cell reaches the interval (`le_firstR`, `firstL_le`);
* §2 **the one-sided collars are unions of `n + 1` cells** (`collarL`, `collarR`), so a length bound of type (U)
  (`|J| ≤ (4/3)(#cells + C)` for every union of cells `J`, upstream's `PP.A3_U`/`I1Geom.formal_U`) bounds each
  side of the collar by `(4/3)(n + 1 + C) − 1` sites (`collarL_len`, `collarR_len`), NOT by `n` times the
  largest cell;
* §3 **two registers with the same cells meeting `Q`** (`hQ`) have collars that agree as long as the walk stays
  in `Q` (`stepL_relQ` … `preimage_relQ`; relations `RelLQ`, `RelRQ` in the style of `RT.RelL`, `RT.RelR`),
  and then the same box `boxOf 0 L` (`boxOf_eq_of_relQ`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULq

open PP

/-! ## 1. The first cell after a boundary -/

section First
variable {cells : List Iv}

/-- `PP.goodZ_stepR` with `lo ≤ h + 1` (the boundary case `lo = h + 1` included). -/
theorem goodZ_stepR' (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo h : ℤ) (hlo : lo ≤ h + 1)
    (hg : GoodZ cells lo h) : GoodZ cells lo (stepR cells h) := by
  intro d hdm hdhl
  obtain ⟨hdh, hdl⟩ := hdhl
  have hh := (stepR_gt cells h).le
  by_cases hA : d.lo ≤ h
  · obtain ⟨h1, h2⟩ := hg d hdm ⟨hA, hdl⟩
    exact ⟨h1, h2.trans hh⟩
  · simp only [not_le] at hA
    have hdle := d.le
    unfold stepR at hdh ⊢
    split at hdh
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      have hcp := List.find?_some hc
      simp only [decide_eq_true_eq] at hcp
      have hmeet : c.Meets d := ⟨by omega, by omega⟩
      have := disj_of_mem hd hcm hdm hmeet
      subst this
      exact ⟨by omega, le_rfl⟩
    · rename_i hn
      exfalso
      have := List.find?_eq_none.mp hn d hdm
      simp only [decide_eq_true_eq, not_and] at this
      have := this (by omega)
      omega

/-- `PP.goodZ_stepL` with `l ≤ hi + 1`. -/
theorem goodZ_stepL' (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (l hi : ℤ) (hl : l ≤ hi + 1)
    (hg : GoodZ cells l hi) : GoodZ cells (stepL cells l) hi := by
  intro d hdm hdhl
  obtain ⟨hdh, hdl⟩ := hdhl
  have hh := (stepL_lt cells l).le
  by_cases hA : l ≤ d.hi
  · obtain ⟨h1, h2⟩ := hg d hdm ⟨hdh, hA⟩
    exact ⟨hh.trans h1, h2⟩
  · simp only [not_le] at hA
    have hdle := d.le
    unfold stepL at hdl ⊢
    split at hdl
    · rename_i c hc
      have hcm := List.mem_of_find?_eq_some hc
      have hcp := List.find?_some hc
      simp only [decide_eq_true_eq] at hcp
      have hmeet : c.Meets d := ⟨by omega, by omega⟩
      have := disj_of_mem hd hcm hdm hmeet
      subst this
      exact ⟨le_rfl, by omega⟩
    · rename_i hn
      exfalso
      have := List.find?_eq_none.mp hn d hdm
      simp only [decide_eq_true_eq, not_and] at this
      have := this (by omega)
      omega

/-- `PP.A0.q_stepR` with `lo ≤ h + 1`. -/
theorem q_stepR' (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo h : ℤ) (hlo : lo ≤ h + 1)
    (hg : GoodZ cells lo h) : qcountZ cells lo (stepR cells h) = qcountZ cells lo h + 1 := by
  have hgt := stepR_gt cells h
  have hs := A0.SZ_split hd lo (stepR cells h) h (by omega) (by omega)
  have hnex : ¬ ∃ c ∈ cells, (lo ≤ h ∧ h + 1 ≤ stepR cells h ∧ c.lo ≤ h ∧ h + 1 ≤ c.hi) := by
    rintro ⟨c, hc, h1, h2, h3, h4⟩
    have := hg c hc ⟨h3, by have := c.le; omega⟩
    omega
  simp only [hnex, ↓reduceIte] at hs
  have hS : A0.SZ cells (h + 1) (stepR cells h) = stepR cells h - h - 1 := by
    unfold stepR
    split
    · rename_i c hc
      have hm := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [decide_eq_true_eq] at hp
      have hcl : c.lo = h + 1 := by
        by_contra hne
        have := hg c hm ⟨by omega, by have := c.le; omega⟩
        omega
      unfold A0.SZ
      rw [List.map_congr_left (g := fun d => if d = c then A0.tz (h + 1) c.hi d else 0)]
      · rw [A0.sum_ite_single cells (A0.tz (h + 1) c.hi) (fun d => d = c) (A0.pw_single hd c) c hm rfl]
        unfold A0.tz
        split_ifs <;> omega
      · intro d hdm
        by_cases hdc : d = c
        · simp [hdc]
        · simp only [hdc, ↓reduceIte]
          have hnm : ¬ d.Meets c := fun hmt => hdc (disj_of_mem hd hdm hm hmt)
          unfold Iv.Meets at hnm
          unfold A0.tz
          split_ifs <;> omega
    · rw [A0.SZ_point]
      omega
  have e1 := A0.qZ_int hd lo (stepR cells h)
  have e2 := A0.qZ_int hd lo h
  omega

/-- `PP.A0.q_stepL` with `l ≤ hi + 1`. -/
theorem q_stepL' (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (l hi : ℤ) (hl : l ≤ hi + 1)
    (hg : GoodZ cells l hi) : qcountZ cells (stepL cells l) hi = qcountZ cells l hi + 1 := by
  have hlt := stepL_lt cells l
  have hs := A0.SZ_split hd (stepL cells l) hi (l - 1) (by omega) (by omega)
  have hnex : ¬ ∃ c ∈ cells, (stepL cells l ≤ l - 1 ∧ l - 1 + 1 ≤ hi ∧ c.lo ≤ l - 1 ∧
      l - 1 + 1 ≤ c.hi) := by
    rintro ⟨c, hc, h1, h2, h3, h4⟩
    have := hg c hc ⟨by have := c.le; omega, by omega⟩
    omega
  simp only [hnex, ↓reduceIte] at hs
  have hS : A0.SZ cells (stepL cells l) (l - 1) = l - 1 - stepL cells l := by
    unfold stepL
    split
    · rename_i c hc
      have hm := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [decide_eq_true_eq] at hp
      have hch : c.hi = l - 1 := by
        by_contra hne
        have := hg c hm ⟨by have := c.le; omega, by omega⟩
        omega
      unfold A0.SZ
      rw [List.map_congr_left (g := fun d => if d = c then A0.tz c.lo (l - 1) d else 0)]
      · rw [A0.sum_ite_single cells (A0.tz c.lo (l - 1)) (fun d => d = c) (A0.pw_single hd c) c hm rfl]
        unfold A0.tz
        split_ifs <;> omega
      · intro d hdm
        by_cases hdc : d = c
        · simp [hdc]
        · simp only [hdc, ↓reduceIte]
          have hnm : ¬ d.Meets c := fun hmt => hdc (disj_of_mem hd hdm hm hmt)
          unfold Iv.Meets at hnm
          unfold A0.tz
          split_ifs <;> omega
    · rw [A0.SZ_point]
      omega
  have e1 := A0.qZ_int hd (stepL cells l) hi
  have e2 := A0.qZ_int hd l hi
  have e3 : l - 1 + 1 = l := by omega
  rw [e3] at hs
  omega

/-- An empty range has no cell. -/
theorem qcountZ_empty (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (l : ℤ) :
    qcountZ cells l (l - 1) = 0 := by
  have e := A0.qZ_int hd l (l - 1)
  rw [A0.SZ_nonpos _ _ _ (by omega)] at e
  omega

/-- **The first cell after a left boundary `l`**: `[l, stepR (l − 1)]` is a union of cells, exactly one. -/
theorem firstR (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (l : ℤ) (hb : GoodZ cells l (l - 1)) :
    l ≤ stepR cells (l - 1) ∧ GoodZ cells l (stepR cells (l - 1)) ∧
      qcountZ cells l (stepR cells (l - 1)) = 1 := by
  have h1 := stepR_gt cells (l - 1)
  refine ⟨by omega, goodZ_stepR' hd l (l - 1) (by omega) hb, ?_⟩
  rw [q_stepR' hd l (l - 1) (by omega) hb, qcountZ_empty hd l]

/-- **The last cell before a right boundary `h + 1`**: `[stepL (h + 1), h]`, exactly one cell. -/
theorem firstL (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (h : ℤ) (hb : GoodZ cells (h + 1) h) :
    stepL cells (h + 1) ≤ h ∧ GoodZ cells (stepL cells (h + 1)) h ∧
      qcountZ cells (stepL cells (h + 1)) h = 1 := by
  have h1 := stepL_lt cells (h + 1)
  refine ⟨by omega, goodZ_stepL' hd (h + 1) h (by omega) hb, ?_⟩
  rw [q_stepL' hd (h + 1) h (by omega) hb]
  have := qcountZ_empty hd (h + 1)
  rw [show h + 1 - 1 = h by omega] at this
  rw [this]

/-- The snap of an interval starts at a left boundary. -/
theorem snap_boundL (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) :
    GoodZ cells (snap cells I).lo ((snap cells I).lo - 1) := by
  intro d hdm hdhl
  obtain ⟨h1, h2⟩ := hdhl
  have hU := (unionOfCells_snap cells hd I).1
  have hS := (snap cells I).le
  obtain ⟨h3, -⟩ := hU d hdm ⟨by omega, h2⟩
  omega

/-- The snap of an interval ends at a right boundary. -/
theorem snap_boundR (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) :
    GoodZ cells ((snap cells I).hi + 1) (snap cells I).hi := by
  intro d hdm hdhl
  obtain ⟨h1, h2⟩ := hdhl
  have hU := (unionOfCells_snap cells hd I).1
  have hS := (snap cells I).le
  obtain ⟨-, h4⟩ := hU d hdm ⟨h1, by omega⟩
  omega

/-- **The first cell of the snap reaches the interval.** -/
theorem le_firstR (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) :
    I.lo ≤ stepR cells ((snap cells I).lo - 1) := by
  obtain ⟨s1, -, s3⟩ := PX.RT.snapLo_spec cells I
  have es : (snap cells I).lo = snapLo cells I := rfl
  rw [es]
  rcases s3 with h | ⟨c, hc, hcI, hcs⟩
  · have := stepR_gt cells (snapLo cells I - 1)
    omega
  · have hcle := c.le
    obtain ⟨m1, m2⟩ := hcI
    have hst : stepR cells (snapLo cells I - 1) = c.hi := by
      refine PX.RT.stepR_eq cells _ _ ⟨c, hc, by omega, by omega⟩ fun c' hc' h1 h2 => ?_
      have := disj_of_mem hd hc' hc ⟨by omega, by omega⟩
      rw [this]
    rw [hst]
    exact m2

/-- **The last cell of the snap reaches the interval.** -/
theorem firstL_le (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) :
    stepL cells ((snap cells I).hi + 1) ≤ I.hi := by
  obtain ⟨s1, -, s3⟩ := PX.RT.snapHi_spec cells I
  have es : (snap cells I).hi = snapHi cells I := rfl
  rw [es]
  rcases s3 with h | ⟨c, hc, hcI, hcs⟩
  · have := stepL_lt cells (snapHi cells I + 1)
    omega
  · have hcle := c.le
    obtain ⟨m1, m2⟩ := hcI
    have hst : stepL cells (snapHi cells I + 1) = c.lo := by
      refine PX.RT.stepL_eq cells _ _ ⟨c, hc, by omega, by omega⟩ fun c' hc' h1 h2 => ?_
      have := disj_of_mem hd hc' hc ⟨by omega, by omega⟩
      rw [this]
    rw [hst]
    exact m1

end First

/-! ## 2. The one-sided collars and their length -/

section Collar
variable {cells : List Iv}

/-- **The left collar is a union of `n + 1` cells**: from the left end of the walk to the end of the first
cell of the snap. -/
theorem collarL (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) (n : ℕ) :
    (preimage cells I n).lo ≤ stepR cells ((snap cells I).lo - 1) ∧
      GoodZ cells (preimage cells I n).lo (stepR cells ((snap cells I).lo - 1)) ∧
      qcountZ cells (preimage cells I n).lo (stepR cells ((snap cells I).lo - 1)) = n + 1 := by
  obtain ⟨h1, h2, h3⟩ := firstR hd (snap cells I).lo (snap_boundL hd I)
  have e : (preimage cells I n).lo = iterL cells n (snap cells I).lo := rfl
  rw [e]
  refine ⟨(iterL_le cells n _).trans h1, goodZ_iterL cells hd _ n _ h1 h2, ?_⟩
  rw [A0.q_iterL hd _ n _ h1 h2, h3]
  omega

/-- **The right collar is a union of `n + 1` cells.** -/
theorem collarR (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : Iv) (n : ℕ) :
    stepL cells ((snap cells I).hi + 1) ≤ (preimage cells I n).hi ∧
      GoodZ cells (stepL cells ((snap cells I).hi + 1)) (preimage cells I n).hi ∧
      qcountZ cells (stepL cells ((snap cells I).hi + 1)) (preimage cells I n).hi = n + 1 := by
  obtain ⟨h1, h2, h3⟩ := firstL hd (snap cells I).hi (snap_boundR hd I)
  have e : (preimage cells I n).hi = iterR cells n (snap cells I).hi := rfl
  rw [e]
  refine ⟨h1.trans (le_iterR cells n _), goodZ_iterR cells hd _ n _ h1 h2, ?_⟩
  rw [A0.q_iterR hd _ n _ h1 h2, h3]
  omega

/-- **The left collar has at most `(4/3)(n + 1 + C) − 1` sites** under a length bound of type (U). -/
theorem collarL_len (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {C : ℝ}
    (hU : ∀ J : Iv, UnionOfCells cells J → (J.len : ℝ) ≤ 4 / 3 * ((qcount cells J : ℝ) + C))
    (I : Iv) (n : ℕ) :
    ((I.lo - (preimage cells I n).lo : ℤ) : ℝ) + 1 ≤ 4 / 3 * ((n : ℝ) + 1 + C) := by
  obtain ⟨h1, h2, h3⟩ := collarL hd I n
  have h4 := le_firstR hd I
  set a := (preimage cells I n).lo with ha
  set b := stepR cells ((snap cells I).lo - 1) with hb
  have hJ := hU ⟨a, b, h1⟩ h2
  have hq : qcount cells ⟨a, b, h1⟩ = n + 1 := h3
  have hlen : ((⟨a, b, h1⟩ : Iv).len : ℤ) = b - a + 1 := by
    show (((b - a + 1).toNat : ℕ) : ℤ) = b - a + 1
    omega
  rw [hq] at hJ
  have hlenR : (((⟨a, b, h1⟩ : Iv).len : ℕ) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
    rw [← hlen]; norm_cast
  rw [hlenR] at hJ
  have hba : ((I.lo - a : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : I.lo - a ≤ b - a)
  push_cast at hJ hba ⊢
  linarith

/-- **The right collar has at most `(4/3)(n + 1 + C) − 1` sites.** -/
theorem collarR_len (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {C : ℝ}
    (hU : ∀ J : Iv, UnionOfCells cells J → (J.len : ℝ) ≤ 4 / 3 * ((qcount cells J : ℝ) + C))
    (I : Iv) (n : ℕ) :
    (((preimage cells I n).hi - I.hi : ℤ) : ℝ) + 1 ≤ 4 / 3 * ((n : ℝ) + 1 + C) := by
  obtain ⟨h1, h2, h3⟩ := collarR hd I n
  have h4 := firstL_le hd I
  set b := (preimage cells I n).hi with hb
  set a := stepL cells ((snap cells I).hi + 1) with ha
  have hJ := hU ⟨a, b, h1⟩ h2
  have hq : qcount cells ⟨a, b, h1⟩ = n + 1 := h3
  have hlen : ((⟨a, b, h1⟩ : Iv).len : ℤ) = b - a + 1 := by
    show (((b - a + 1).toNat : ℕ) : ℤ) = b - a + 1
    omega
  rw [hq] at hJ
  have hlenR : (((⟨a, b, h1⟩ : Iv).len : ℕ) : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
    rw [← hlen]; norm_cast
  rw [hlenR] at hJ
  have hba : ((b - I.hi : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : b - I.hi ≤ b - a)
  push_cast at hJ hba ⊢
  linarith

/-- The left end of the collar is at most the left end of the interval; the right end at least its right
end. -/
theorem preimage_lo_le (I : Iv) (n : ℕ) : (preimage cells I n).lo ≤ I.lo :=
  PX.RT.preimage_lo_le cells I n

theorem le_preimage_hi (I : Iv) (n : ℕ) : I.hi ≤ (preimage cells I n).hi :=
  PX.RT.le_preimage_hi cells I n

end Collar

/-! ## 3. Two registers with the same cells meeting `Q` -/

/-- Left ends of the two walks: equal and not right of `Q`, or both at or left of `Q.lo`. -/
def RelLQ (Q : Iv) (T R : ℤ) : Prop := (T = R ∧ T ≤ Q.hi + 1) ∨ (T ≤ Q.lo ∧ R ≤ Q.lo)

/-- Right ends of the two walks: equal and not left of `Q`, or both at or right of `Q.hi`. -/
def RelRQ (Q : Iv) (T R : ℤ) : Prop := (T = R ∧ Q.lo - 1 ≤ T) ∨ (Q.hi ≤ T ∧ Q.hi ≤ R)

section Two
variable {cs cs' : List Iv} {Q : Iv}

theorem stepL_relQ (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    {T R : ℤ} (h : RelLQ Q T R) : RelLQ Q (stepL cs T) (stepL cs' R) := by
  have g1 := stepL_lt cs T
  have g2 := stepL_lt cs' R
  rcases h with ⟨rfl, hT⟩ | ⟨h1, h2⟩
  · by_cases hj : Q.lo ≤ T - 1
    · rcases PX.RT.stepL_cases cs T with ⟨c, hc, h1, h2, hs⟩ | ⟨hn, hs⟩
      · have hcQ : c.Meets Q := ⟨by omega, by omega⟩
        have hc' := (hQ c hcQ).1 hc
        have hs' : stepL cs' T = c.lo :=
          PX.RT.stepL_eq cs' T _ ⟨c, hc', h1, h2⟩ fun c' hc'' h1' h2' => by
            have := disj_of_mem hd' hc'' hc' ⟨by omega, by omega⟩
            rw [this]
        rw [hs, hs']
        exact Or.inl ⟨rfl, by omega⟩
      · have hn' : ∀ c ∈ cs', ¬ (c.lo ≤ T - 1 ∧ T - 1 ≤ c.hi) := by
          intro c hc hcT
          have hcQ : c.Meets Q := ⟨by omega, by omega⟩
          exact hn c ((hQ c hcQ).2 hc) hcT
        have hs' : stepL cs' T = T - 1 := by
          rcases PX.RT.stepL_cases cs' T with ⟨c, hc, h1, h2, -⟩ | ⟨-, hs'⟩
          · exact absurd ⟨h1, h2⟩ (hn' c hc)
          · exact hs'
        rw [hs, hs']
        exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem stepR_relQ (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    {T R : ℤ} (h : RelRQ Q T R) : RelRQ Q (stepR cs T) (stepR cs' R) := by
  have g1 := stepR_gt cs T
  have g2 := stepR_gt cs' R
  rcases h with ⟨rfl, hT⟩ | ⟨h1, h2⟩
  · by_cases hj : T + 1 ≤ Q.hi
    · rcases PX.RT.stepR_cases cs T with ⟨c, hc, h1, h2, hs⟩ | ⟨hn, hs⟩
      · have hcQ : c.Meets Q := ⟨by omega, by omega⟩
        have hc' := (hQ c hcQ).1 hc
        have hs' : stepR cs' T = c.hi :=
          PX.RT.stepR_eq cs' T _ ⟨c, hc', h1, h2⟩ fun c' hc'' h1' h2' => by
            have := disj_of_mem hd' hc'' hc' ⟨by omega, by omega⟩
            rw [this]
        rw [hs, hs']
        exact Or.inl ⟨rfl, by omega⟩
      · have hn' : ∀ c ∈ cs', ¬ (c.lo ≤ T + 1 ∧ T + 1 ≤ c.hi) := by
          intro c hc hcT
          have hcQ : c.Meets Q := ⟨by omega, by omega⟩
          exact hn c ((hQ c hcQ).2 hc) hcT
        have hs' : stepR cs' T = T + 1 := by
          rcases PX.RT.stepR_cases cs' T with ⟨c, hc, h1, h2, -⟩ | ⟨-, hs'⟩
          · exact absurd ⟨h1, h2⟩ (hn' c hc)
          · exact hs'
        rw [hs, hs']
        exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

theorem iterL_relQ (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    (n : ℕ) : ∀ {T R : ℤ}, RelLQ Q T R → RelLQ Q (iterL cs n T) (iterL cs' n R) := by
  induction n with
  | zero => intro T R h; exact h
  | succ n ih => intro T R h; exact ih (stepL_relQ hd' hQ h)

theorem iterR_relQ (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    (n : ℕ) : ∀ {T R : ℤ}, RelRQ Q T R → RelRQ Q (iterR cs n T) (iterR cs' n R) := by
  induction n with
  | zero => intro T R h; exact h
  | succ n ih => intro T R h; exact ih (stepR_relQ hd' hQ h)

/-- **The snaps agree** for an interval inside `Q`. -/
theorem snapLo_eqQ (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs')) {I : Iv} (hI : I.Sub Q) :
    snapLo cs I = snapLo cs' I := by
  have hIle := I.le
  obtain ⟨hIQ1, hIQ2⟩ := hI
  have one : ∀ (l l' : List Iv), (∀ d : Iv, d.Meets Q → (d ∈ l ↔ d ∈ l')) →
      snapLo l' I ≤ snapLo l I := by
    intro l l' hl
    obtain ⟨-, -, s3⟩ := PX.RT.snapLo_spec l I
    obtain ⟨t1, t2, -⟩ := PX.RT.snapLo_spec l' I
    rcases s3 with h | ⟨c, hc, hcI, hcs⟩
    · rw [h]; exact t1
    · obtain ⟨m1, m2⟩ := hcI
      have hcQ : c.Meets Q := ⟨by omega, by omega⟩
      rw [hcs]
      exact t2 c ((hl c hcQ).1 hc) ⟨m1, m2⟩
  exact le_antisymm (one cs' cs fun d hd => (hQ d hd).symm) (one cs cs' hQ)

theorem snapHi_eqQ (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs')) {I : Iv} (hI : I.Sub Q) :
    snapHi cs I = snapHi cs' I := by
  have hIle := I.le
  obtain ⟨hIQ1, hIQ2⟩ := hI
  have one : ∀ (l l' : List Iv), (∀ d : Iv, d.Meets Q → (d ∈ l ↔ d ∈ l')) →
      snapHi l I ≤ snapHi l' I := by
    intro l l' hl
    obtain ⟨-, -, s3⟩ := PX.RT.snapHi_spec l I
    obtain ⟨t1, t2, -⟩ := PX.RT.snapHi_spec l' I
    rcases s3 with h | ⟨c, hc, hcI, hcs⟩
    · rw [h]; exact t1
    · obtain ⟨m1, m2⟩ := hcI
      have hcQ : c.Meets Q := ⟨by omega, by omega⟩
      rw [hcs]
      exact t2 c ((hl c hcQ).1 hc) ⟨m1, m2⟩
  exact le_antisymm (one cs cs' hQ) (one cs' cs fun d hd => (hQ d hd).symm)

/-- **The two collars of an interval inside `Q` are related.** -/
theorem preimage_relQ (hd' : cs'.Pairwise (fun c c' => ¬ c.Meets c'))
    (hQ : ∀ d : Iv, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    {I : Iv} (hI : I.Sub Q) (n : ℕ) :
    RelLQ Q (preimage cs I n).lo (preimage cs' I n).lo ∧
      RelRQ Q (preimage cs I n).hi (preimage cs' I n).hi := by
  have hIle := I.le
  have hsl := snapLo_eqQ hQ hI
  have hsh := snapHi_eqQ hQ hI
  obtain ⟨hIQ1, hIQ2⟩ := hI
  have a1 := (PX.RT.snapLo_spec cs I).1
  have a2 := (PX.RT.snapHi_spec cs I).1
  constructor
  · show RelLQ Q (iterL cs n (snapLo cs I)) (iterL cs' n (snapLo cs' I))
    refine iterL_relQ hd' hQ n ?_
    rw [← hsl]
    exact Or.inl ⟨rfl, by omega⟩
  · show RelRQ Q (iterR cs n (snapHi cs I)) (iterR cs' n (snapHi cs' I))
    refine iterR_relQ hd' hQ n ?_
    rw [← hsh]
    exact Or.inl ⟨rfl, by omega⟩

/-- **The same box from related collars**, once the first collar is inside `Q` on each side or the volume
ends there. -/
theorem boxOf_eq_of_relQ {L : ℕ} {J J' : Iv} (r : ℕ) (hlo : RelLQ Q J.lo J'.lo)
    (hhi : RelRQ Q J.hi J'.hi) (h1 : Q.lo < J.lo ∨ Q.lo ≤ 0) (h2 : J.hi < Q.hi ∨ (L : ℤ) - 1 ≤ Q.hi) :
    PX.RP.boxOf 0 L J r = PX.RP.boxOf 0 L J' r := by
  refine PX.RT.boxOf_congr r ?_ ?_
  · rcases hlo with ⟨e, -⟩ | ⟨a, b⟩
    · rw [e]
    · rcases h1 with h | h
      · omega
      · omega
  · rcases hhi with ⟨e, -⟩ | ⟨a, b⟩
    · rw [e]
    · rcases h2 with h | h
      · omega
      · omega

end Two

end QULq
