import imbrie.I1RLDefs

/-! # I1RLReg · Lemma RL for the register: cells and the partition inside `Q` (stage RL-2)

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-2.

**Source.** `formal_run.md` (FR) §7.1 Definition 7.1 (`(H, μ)|_Q` keeps the records with `S ∩ Q ≠ ∅`, in their
order; Lean `FH.Hist.restrict`), §7.2 Lemma RL (l.865–871) for the register objects; `judge_formal_run.md` §6
l.233–236 (the register rows re-derived).

**What is proved**:
* `cells_restrict`: at every clock `t`, the stored cells of the formal register (`FH.fRegFrom a x0 H t`) that
  **meet** `Q` are those of the register built from `H.restrict Q` alone (FR's "the register built from `h`
  alone", Definition 7.2); so two histories with the same restriction have the same cells meeting `Q`
  (`cells_of_restrict_eq`).
* `partOf_cellsAgree`: two lists of stored cells with the same members meeting `Q` give partitions of
  `Λ = Fin L` (`RS.partOf`) with the same cells contained in `clip L Q`, as sets of sites, with the same flags
  (`RS.flagOf`). Through the cut points `RS.cutSet`: two sites lie in one cell iff no cut point lies between
  them (`cellOf_eq_iff`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RLReg

open PX PX.FH PX.RS I1RLDefs

variable {L : ℕ}

/-! ## Intervals -/

theorem meets_of_sub {d S Q : PP.Iv} (h : d.Sub S) (hd : d.Meets Q) : S.Meets Q := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hd
  exact ⟨by omega, by omega⟩

/-! ## The register: cells meeting `Q` -/

/-- The stored cells meeting `Q` agree. -/
def CellsMeet (Q : PP.Iv) (x x' : CC) : Prop := ∀ d : PP.Iv, d.Meets Q → (d ∈ x.cells ↔ d ∈ x'.cells)

theorem mem_commit_cells {a : ℕ} {x : CC} {B S d : PP.Iv} :
    d ∈ (commitCC a x B S).cells ↔ (d ∈ x.cells ∧ ¬ d.Sub S) ∨ d = S := by
  simp only [commitCC, List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
    decide_eq_false_iff_not]

theorem mem_commit_cores {a : ℕ} {x : CC} {B S : PP.Iv} {P : PP.Core} :
    P ∈ (commitCC a x B S).cores ↔ (P ∈ x.cores ∧ ¬ P.iv.Sub B) ∨ P = ⟨B, a, S⟩ := by
  simp only [commitCC, List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
    decide_eq_false_iff_not]

theorem cellsMeet_commit {Q : PP.Iv} {x x' : CC} (h : CellsMeet Q x x') (a : ℕ) (B S : PP.Iv) :
    CellsMeet Q (commitCC a x B S) (commitCC a x' B S) := fun d hd => by
  rw [mem_commit_cells, mem_commit_cells, h d hd]

theorem cellsMeet_commit_far {Q : PP.Iv} {x x' : CC} (h : CellsMeet Q x x') (a : ℕ) (B S : PP.Iv)
    (hS : ¬ S.Meets Q) : CellsMeet Q (commitCC a x B S) x' := fun d hd => by
  rw [mem_commit_cells, ← h d hd]
  constructor
  · rintro (⟨h1, -⟩ | rfl)
    · exact h1
    · exact absurd hd hS
  · intro h1
    exact Or.inl ⟨h1, fun hs => hS (meets_of_sub hs hd)⟩

/-- The records whose guard meets `Q`. -/
abbrev mQ (Q : PP.Iv) : BirthRec → Bool := fun r => decide (r.S.Meets Q)

theorem applyRecs_cons (a : ℕ → ℕ) (x : CC) (r : BirthRec) (l : Hist) :
    applyRecs a x (r :: l) = applyRecs a (commitCC (a r.k) x r.B r.S) l := rfl

theorem applyRecs_cells (a : ℕ → ℕ) (Q : PP.Iv) :
    ∀ (l : Hist) (x x' : CC), CellsMeet Q x x' →
      CellsMeet Q (applyRecs a x l) (applyRecs a x' (l.filter (mQ Q)))
  | [], _, _, h => h
  | r :: l, x, x', h => by
    by_cases hr : r.S.Meets Q
    · have e : (r :: l).filter (mQ Q) = r :: l.filter (mQ Q) := by
        simp only [List.filter_cons, mQ, decide_eq_true hr, ↓reduceIte]
      rw [e, applyRecs_cons, applyRecs_cons]
      exact applyRecs_cells a Q l _ _ (cellsMeet_commit h _ _ _)
    · have e : (r :: l).filter (mQ Q) = l.filter (mQ Q) := by
        simp only [List.filter_cons, mQ, decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
      rw [e, applyRecs_cons]
      exact applyRecs_cells a Q l _ _ (cellsMeet_commit_far h _ _ _ hr)

theorem before_restrict (H : Hist) (Q : PP.Iv) (t : ℕ) :
    (H.restrict Q).before t = (H.before t).filter (mQ Q) := by
  simp only [Hist.restrict, Hist.before, List.filter_filter, mQ]
  congr 1
  funext r
  exact Bool.and_comm _ _

/-- **Cells (Lemma RL, register, cells).** The stored cells meeting `Q` of the formal register at clock `t`
are those of the register built from the local history `H.restrict Q` alone. -/
theorem cells_restrict (a : ℕ → ℕ) (x0 : CC) (H : Hist) (Q : PP.Iv) (t : ℕ) :
    CellsMeet Q (fRegFrom a x0 H t) (fRegFrom a x0 (H.restrict Q) t) := by
  unfold fRegFrom
  rw [before_restrict]
  exact applyRecs_cells a Q _ _ _ fun _ _ => Iff.rfl

theorem cells_of_restrict_eq {H H' : Hist} {Q : PP.Iv} (h : H.restrict Q = H'.restrict Q) (a : ℕ → ℕ)
    (x0 : CC) (t : ℕ) : CellsMeet Q (fRegFrom a x0 H t) (fRegFrom a x0 H' t) := fun d hd =>
  (cells_restrict a x0 H Q t d hd).trans (by rw [h]; exact (cells_restrict a x0 H' Q t d hd).symm)

/-! ## Partitions of `Λ` -/

theorem mem_cell_cellOf_iff (Pt : Partition L) (x y : Fin L) :
    y ∈ Pt.cell (Pt.cellOf x) ↔ Pt.cellOf y = Pt.cellOf x := by
  constructor
  · intro h; exact Pt.cellOf_eq h
  · intro h; rw [← h]; exact Pt.mem_cellOf y

/-- **Two sites `x ≤ y` lie in one cell iff no cut point lies in `(x, y]`.** -/
theorem cellOf_eq_iff (Pt : Partition L) {x y : Fin L} (hxy : x.val ≤ y.val) :
    Pt.cellOf x = Pt.cellOf y ↔ ∀ k : Fin (Pt.n + 1), ¬ (x.val < Pt.cut k ∧ Pt.cut k ≤ y.val) := by
  constructor
  · intro h k hk
    have hx := Pt.mem_cell.1 (Pt.mem_cellOf x)
    have hy := Pt.mem_cell.1 (h ▸ Pt.mem_cellOf y : y ∈ Pt.cell (Pt.cellOf x))
    rcases le_or_gt k (Pt.cellOf x).castSucc with hk' | hk'
    · have := Pt.mono.monotone hk'
      omega
    · have h2 : (Pt.cellOf x).succ ≤ k := Fin.castSucc_lt_iff_succ_le.1 hk'
      have := Pt.mono.monotone h2
      omega
  · intro h
    have hx := Pt.mem_cell.1 (Pt.mem_cellOf x)
    symm
    apply Pt.cellOf_eq
    rw [Pt.mem_cell]
    refine ⟨by omega, ?_⟩
    by_contra hc
    exact h (Pt.cellOf x).succ ⟨by omega, by omega⟩

theorem cut_mem_cutSet (cs : List PP.Iv) (k : Fin ((partOf L cs).n + 1)) :
    (partOf L cs).cut k ∈ cutSet L cs :=
  Finset.orderEmbOfFin_mem _ _ k

theorem exists_cut (cs : List PP.Iv) {c : ℕ} (hc : c ∈ cutSet L cs) :
    ∃ k : Fin ((partOf L cs).n + 1), (partOf L cs).cut k = c := by
  have h := Finset.range_orderEmbOfFin (cutSet L cs) (cutSet_card L cs)
  have hc' : c ∈ Set.range ((cutSet L cs).orderEmbOfFin (cutSet_card L cs)) := by
    rw [h]; exact hc
  obtain ⟨k, hk⟩ := hc'
  exact ⟨k, hk⟩

/-- In `partOf`, two sites `x ≤ y` lie in one cell iff no element of `cutSet` lies in `(x, y]`. -/
theorem partOf_same_iff (cs : List PP.Iv) {x y : Fin L} (hxy : x.val ≤ y.val) :
    (partOf L cs).cellOf x = (partOf L cs).cellOf y ↔
      ∀ c ∈ cutSet L cs, ¬ (x.val < c ∧ c ≤ y.val) := by
  rw [cellOf_eq_iff _ hxy]
  constructor
  · intro h c hc hc'
    obtain ⟨k, rfl⟩ := exists_cut cs hc
    exact h k hc'
  · intro h k hk
    exact h _ (cut_mem_cutSet cs k) hk

/-- The cut points in `[Q.lo, Q.hi + 1]` are determined by the stored cells meeting `Q`. -/
theorem cutSet_agree {cs cs' : List PP.Iv} {Q : PP.Iv} (hcs : ∀ d, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    {c : ℕ} (h1 : Q.lo ≤ (c : ℤ)) (h2 : (c : ℤ) ≤ Q.hi + 1) :
    c ∈ cutSet L cs ↔ c ∈ cutSet L cs' := by
  have key : (∃ d ∈ cs, d.lo < (c : ℤ) ∧ (c : ℤ) ≤ d.hi) ↔ (∃ d ∈ cs', d.lo < (c : ℤ) ∧ (c : ℤ) ≤ d.hi) := by
    constructor
    · rintro ⟨d, hd, hd1, hd2⟩
      exact ⟨d, (hcs d ⟨by omega, by omega⟩).1 hd, hd1, hd2⟩
    · rintro ⟨d, hd, hd1, hd2⟩
      exact ⟨d, (hcs d ⟨by omega, by omega⟩).2 hd, hd1, hd2⟩
  simp only [cutSet, Finset.mem_filter, key]

/-- Distinct sites in one cell. -/
theorem not_same_of_cut (cs : List PP.Iv) {x y : Fin L} (hxy : x.val ≤ y.val) {c : ℕ}
    (hc : c ∈ cutSet L cs) (h1 : x.val < c) (h2 : c ≤ y.val) :
    (partOf L cs).cellOf x ≠ (partOf L cs).cellOf y := fun h =>
  (partOf_same_iff cs hxy).1 h c hc ⟨h1, h2⟩

theorem exists_cut_of_not_same (cs : List PP.Iv) {x y : Fin L} (hxy : x.val ≤ y.val)
    (h : (partOf L cs).cellOf x ≠ (partOf L cs).cellOf y) :
    ∃ c ∈ cutSet L cs, x.val < c ∧ c ≤ y.val := by
  by_contra hc
  push Not at hc
  exact h ((partOf_same_iff cs hxy).2 fun c hc' hc'' => absurd hc''.2 (not_le.2 (hc c hc' hc''.1)))

/-- **A cell inside `clip L Q` is the same cell for both lists**: if the cell of `x` for `cs` lies in
`clip L Q`, the sites in one cell with `x` are the same for `cs` and `cs'`. -/
theorem same_iff_of_sub {cs cs' : List PP.Iv} {Q : PP.Iv} (hcs : ∀ d, d.Meets Q → (d ∈ cs ↔ d ∈ cs'))
    (x : Fin L) (hsub : (partOf L cs).cell ((partOf L cs).cellOf x) ⊆ clip L Q) (y : Fin L) :
    (partOf L cs).cellOf y = (partOf L cs).cellOf x ↔
      (partOf L cs').cellOf y = (partOf L cs').cellOf x := by
  have hxQ := mem_clip.1 (hsub ((partOf L cs).mem_cellOf x))
  have agree : ∀ c : ℕ, Q.lo ≤ (c : ℤ) → (c : ℤ) ≤ Q.hi + 1 →
      (c ∈ cutSet L cs ↔ c ∈ cutSet L cs') := fun c h1 h2 => cutSet_agree hcs h1 h2
  constructor
  · intro h
    have hyQ := mem_clip.1 (hsub ((mem_cell_cellOf_iff _ x y).2 h))
    rcases le_total x.val y.val with hxy | hxy
    · symm
      refine (partOf_same_iff cs' hxy).2 fun c hc hc' => ?_
      exact (partOf_same_iff cs hxy).1 h.symm c
        ((agree c (by omega) (by omega)).2 hc) hc'
    · refine (partOf_same_iff cs' hxy).2 fun c hc hc' => ?_
      exact (partOf_same_iff cs hxy).1 h c ((agree c (by omega) (by omega)).2 hc) hc'
  · intro h
    by_contra hne
    rcases le_total x.val y.val with hxy | hxy
    · obtain ⟨c, hc, hc1, hc2⟩ := exists_cut_of_not_same cs hxy (Ne.symm hne)
      by_cases hyQ : (y.val : ℤ) ≤ Q.hi
      · exact not_same_of_cut cs' hxy ((agree c (by omega) (by omega)).1 hc) hc1 hc2 h.symm
      · -- the site `w = Q.hi + 1` is not in the cell of `x`
        have hwL : (Q.hi + 1).toNat < L := by omega
        let w : Fin L := ⟨(Q.hi + 1).toNat, hwL⟩
        have hw : (w.val : ℤ) = Q.hi + 1 := Int.toNat_of_nonneg (by omega)
        have hxw : x.val ≤ w.val := by omega
        have hnot : (partOf L cs).cellOf x ≠ (partOf L cs).cellOf w := by
          intro hs
          have := mem_clip.1 (hsub ((mem_cell_cellOf_iff _ x w).2 hs.symm))
          omega
        obtain ⟨c', hc', hc'1, hc'2⟩ := exists_cut_of_not_same cs hxw hnot
        exact not_same_of_cut cs' hxy ((agree c' (by omega) (by omega)).1 hc') hc'1
          (by omega) h.symm
    · obtain ⟨c, hc, hc1, hc2⟩ := exists_cut_of_not_same cs hxy hne
      by_cases hyQ : Q.lo ≤ (y.val : ℤ)
      · exact not_same_of_cut cs' hxy ((agree c (by omega) (by omega)).1 hc) hc1 hc2 h
      · -- the site `w = Q.lo - 1` is not in the cell of `x`
        have hwL : (Q.lo - 1).toNat < L := by omega
        let w : Fin L := ⟨(Q.lo - 1).toNat, hwL⟩
        have hw : (w.val : ℤ) = Q.lo - 1 := Int.toNat_of_nonneg (by omega)
        have hwx : w.val ≤ x.val := by omega
        have hnot : (partOf L cs).cellOf w ≠ (partOf L cs).cellOf x := by
          intro hs
          have := mem_clip.1 (hsub ((mem_cell_cellOf_iff _ x w).2 hs))
          omega
        obtain ⟨c', hc', hc'1, hc'2⟩ := exists_cut_of_not_same cs hwx hnot
        exact not_same_of_cut cs' hxy ((agree c' (by omega) (by omega)).1 hc') (by omega)
          hc'2 h

/-- **The partitions of two lists of stored cells with the same members meeting `Q` have the same cells
inside `clip L Q`, with the same flags.** -/
theorem partOf_cellsAgree {cs cs' : List PP.Iv} {Q : PP.Iv} (hcs : ∀ d, d.Meets Q → (d ∈ cs ↔ d ∈ cs')) :
    CellsAgree (clip L Q) (partOf L cs) (flagOf L cs (partOf L cs)) (partOf L cs')
      (flagOf L cs' (partOf L cs')) := by
  have hcs' : ∀ d, d.Meets Q → (d ∈ cs' ↔ d ∈ cs) := fun d hd => (hcs d hd).symm
  -- one direction, for any two such lists
  have one : ∀ (l l' : List PP.Iv), (∀ d, d.Meets Q → (d ∈ l ↔ d ∈ l')) →
      ∀ S : Finset (Fin L), S ⊆ clip L Q → ∀ b : Bool,
        (∃ c, (partOf L l).cell c = S ∧ flagOf L l (partOf L l) c = b) →
        (∃ c, (partOf L l').cell c = S ∧ flagOf L l' (partOf L l') c = b) := by
    intro l l' hl S hS b ⟨c, hc, hb⟩
    obtain ⟨x, hx⟩ := (partOf L l).cell_nonempty c
    have hcx : (partOf L l).cellOf x = c := (partOf L l).cellOf_eq hx
    have hsub : (partOf L l).cell ((partOf L l).cellOf x) ⊆ clip L Q := by rw [hcx, hc]; exact hS
    have hcell : (partOf L l').cell ((partOf L l').cellOf x) = S := by
      ext y
      rw [mem_cell_cellOf_iff, ← same_iff_of_sub hl x hsub y, ← mem_cell_cellOf_iff, hcx, hc]
    refine ⟨(partOf L l').cellOf x, hcell, ?_⟩
    rw [← hb]
    unfold flagOf
    rw [hcell, ← hcx, ← hc, ← hcx]
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨d, hd, s, hs⟩
      rw [Finset.mem_inter] at hs
      have hsQ := mem_clip.1 (hsub hs.1)
      have hsd := mem_clip.1 hs.2
      exact ⟨d, (hl d ⟨by omega, by omega⟩).2 hd, s, Finset.mem_inter.2 hs⟩
    · rintro ⟨d, hd, s, hs⟩
      rw [Finset.mem_inter] at hs
      have hsQ := mem_clip.1 (hsub hs.1)
      have hsd := mem_clip.1 hs.2
      exact ⟨d, (hl d ⟨by omega, by omega⟩).1 hd, s, Finset.mem_inter.2 hs⟩
  intro S hS b
  exact ⟨one cs cs' hcs S hS b, one cs' cs hcs' S hS b⟩

theorem cellsAgree_mono {K K' : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (h : CellsAgree K P1 f1 P2 f2) (hK : K' ⊆ K) : CellsAgree K' P1 f1 P2 f2 :=
  fun S hS b => h S (hS.trans hK) b

end I1RLReg
