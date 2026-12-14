import imbrie.RSAdm
import imbrie.RSPart
import imbrie.RSRot
import imbrie.PWStepPres

/-! # RS · the rule's strong step is a gated step (`RS_workorder.md`, batches H, G)

**`rule_isGated`**: for every diagonalisation rule `D` and every gate, the step `ruleData` of
`RSDefs` on the intermediate state of the pass on `Y` with register `R` is `PW.IsGated`, given

* `Sched P par` (the schedule link: a condition on the parameters),
* `InterWF P ω o (gpass P Y).inter` and `PendInter P (gpass P Y)` (the invariants of the
  intermediate state, which T1′ of `PW` proves along every gated run),
* `RInv par Y R` (the register invariant inside the state, preserved by the step: `RSInv`).

The theorem is proved here from the items below. Items marked (proved) are closed; the others are
frozen with `sorry`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PX.RS

open MBL Matrix ImbrieModel PX.PW

variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {par : PP.RegParams} (D : Diag L)
  (gate : GateRule L) {Y : GState L} {R : PP.Reg}

/-! ## Clauses that hold by definition (proved) -/

/-- G-13a (proved). S5′, assigned: origin retired, grade `< b`. -/
theorem rule_asg (q : (gpass P Y).st.pend.idx) (τ : (ruleData P par D gate Y R).tIdx)
    (h : (ruleData P par D gate Y R).asgQ q = some τ) :
    (ruleData P par D gate Y R).ret ((gpass P Y).orig q) = true ∧
      ((gpass P Y).st.pend.entry q).grade < P.b (gpass P Y).st.k := by
  dsimp only [ruleData, ruleStrong, ret] at h ⊢
  by_cases hex : ∃ τ : TIdx P par gate Y R, AsgPend P (gpass P Y) (bC τ) q
  · have hs := Classical.choose_spec hex
    exact ⟨decide_eq_true ⟨hs.2.1, _, hs.2.2⟩, hs.1⟩
  · rw [dite_eq_right hex] at h
    exact absurd h (by simp)

/-- G-13b (proved). S5′, released: origin retired, grade `≥ b`, not assigned. -/
theorem rule_rel (q : (gpass P Y).st.pend.idx) (h : (ruleData P par D gate Y R).rel q = true) :
    (ruleData P par D gate Y R).ret ((gpass P Y).orig q) = true ∧
      P.b (gpass P Y).st.k ≤ ((gpass P Y).st.pend.entry q).grade ∧
      (ruleData P par D gate Y R).asgQ q = none := by
  dsimp only [ruleData, ruleStrong] at h ⊢
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, h.1, ?_⟩
  rw [dite_eq_right]
  rintro ⟨τ, hτ⟩
  have := hτ.1
  omega

/-- G-13c (proved). S5′, whole retirement. -/
theorem rule_whole (q : (gpass P Y).st.pend.idx)
    (h : (ruleData P par D gate Y R).ret ((gpass P Y).orig q) = true) :
    ((ruleData P par D gate Y R).asgQ q).isSome ∨ (ruleData P par D gate Y R).rel q = true := by
  dsimp only [ruleData, ruleStrong] at h ⊢
  have h' := h
  unfold ret at h'
  rw [decide_eq_true_eq] at h'
  obtain ⟨hl, τ, hτ⟩ := h'
  by_cases hg : ((gpass P Y).st.pend.entry q).grade < P.b (gpass P Y).st.k
  · left
    have hex : ∃ τ : TIdx P par gate Y R, AsgPend P (gpass P Y) (bC τ) q := ⟨τ, hg, hl, hτ⟩
    rw [dite_eq_left hex]
    rfl
  · right
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h⟩

/-- G-13d (proved). Only live origins are retired. -/
theorem rule_retLive (o' : (gpass P Y).geo.oIdx)
    (h : (ruleData P par D gate Y R).ret o' = true) : (gpass P Y).geo.live o' = true := by
  have h' : decide ((gpass P Y).geo.live o' = true ∧
      ∃ τ : TIdx P par gate Y R, ((gpass P Y).geo.origin o').I ⊆ clip L (bC τ)) = true := h
  rw [decide_eq_true_eq] at h'
  exact h'.1

/-- G-3 (proved). (S2), second half: `T = 1` on a cell without a new table. -/
theorem rule_T_one (c' : Fin (part' P par gate Y R).n)
    (h : ∀ τ, tCell P par gate Y R τ ≠ c') :
    (ruleStrong P par D gate Y R).T c' = 1 := by
  unfold ruleStrong
  dsimp only
  rw [dite_eq_right]
  rintro ⟨τ, hτ⟩
  exact h τ hτ

/-- H-1 (proved). The pass does not change the cells: `PCoh` of the intermediate state. -/
theorem gpass_pcoh (hR : RInv par Y R) : PCoh (gpass P Y).st R :=
  ⟨hR.part.stored, hR.part.free⟩

/-! ## Helpers (no hypotheses) -/

theorem rsG_meets_of_mem {L : ℕ} {I J : PP.Iv} {i : Fin L} (h1 : i ∈ clip L I)
    (h2 : i ∈ clip L J) : I.Meets J := by
  rw [mem_clip] at h1 h2
  exact ⟨by omega, by omega⟩

theorem rsG_sub_clip_ivOf {L : ℕ} (S : Finset (Fin L)) : S ⊆ clip L (ivOf S) := by
  intro i hi
  have hne : S.Nonempty := ⟨i, hi⟩
  rw [mem_clip]
  simp only [ivOf, dite_eq_left hne]
  exact ⟨by exact_mod_cast Fin.le_def.1 (S.min'_le i hi),
    by exact_mod_cast Fin.le_def.1 (S.le_max' i hi)⟩

theorem rsG_sub_clip_hullS {L : ℕ} (I : PP.Iv) (S : Finset (Fin L)) : S ⊆ clip L (hullS I S) := by
  by_cases hne : S.Nonempty
  · have h : hullS I S = I.hull (ivOf S) := by simp [hullS, hne]
    rw [h]
    exact (rsG_sub_clip_ivOf S).trans
      (clip_mono ⟨min_le_right _ _, le_max_right _ _⟩)
  · intro i hi
    exact absurd ⟨i, hi⟩ hne

theorem rsG_clip_snap {L : ℕ} {cells : List PP.Iv}
    (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) (I : PP.Iv) :
    clip L I ⊆ clip L (PP.snap cells I) :=
  clip_mono (PP.unionOfCells_snap cells hd I).2

/-- A stored cell meeting `B` lies in `snap B`. -/
theorem rsG_cell_sub_snap {cells : List PP.Iv}
    (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {d B : PP.Iv} (hdm : d ∈ cells)
    (hm : d.Meets B) : d.Sub (PP.snap cells B) := by
  obtain ⟨hu, hs⟩ := PP.unionOfCells_snap cells hd B
  refine hu d hdm ⟨?_, ?_⟩
  · exact hm.1.trans hs.2
  · exact hs.1.trans hm.2

theorem rsG_birth (τ : TIdx P par gate Y R) :
    (bs P par gate Y R).get τ.1 ∈
      births (PP.strongRegLog (cfg par Y.st.k) (oracle P gate Y R) R).2 :=
  List.get_mem _ _

/-- The sites of the guard: the guard contains the bookings of the assigned bare and positive
atoms. -/
theorem rsG_asgSites_sub {Z : GState L} (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B : PP.Iv) : asgSites Z B ⊆ clip L (guardIv Z R B) :=
  (rsG_sub_clip_hullS _ _).trans (rsG_clip_snap hd _)

theorem rsG_snap_sub_guard {Z : GState L} (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B : PP.Iv) : clip L (PP.snap R.cells B) ⊆ clip L (guardIv Z R B) :=
  (clip_mono (sub_hullS _ _)).trans (rsG_clip_snap hd _)

theorem rsG_asg_table {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx} {K : Finset (Fin L)} {ρ : ℝ}
    (hk : (Z.st.atom j).kind = .table K ρ) : AsgAtom Z B j ↔ (K ∩ clip L B).Nonempty := by
  unfold AsgAtom
  rw [hk]

theorem rsG_asg_nontable {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx}
    (hnt : ¬ (Z.st.atom j).IsTable) :
    AsgAtom Z B j ↔ ∃ c ∈ (Z.st.atom j).book, (Z.st.part.cell c ∩ clip L B).Nonempty := by
  unfold AsgAtom
  split
  · rename_i K ρ hk
    exact absurd ⟨K, ρ, hk⟩ hnt
  · exact Iff.rfl

/-- The state cell of a site of a stored cell is the clip of that cell (`PCoh`). -/
theorem rsG_cell_of_stored {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) {d : PP.Iv} (hdm : d ∈ R.cells) {y : Fin L}
    (hy : y ∈ clip L d) : X.part.cell (X.part.cellOf y) = clip L d := by
  have hyc := X.part.mem_cellOf y
  cases hf : X.isPart (X.part.cellOf y)
  · obtain ⟨y', hc, hfree⟩ := hP.free _ hf
    rw [hc, Finset.mem_singleton] at hyc
    subst hyc
    exact absurd hy (hfree d hdm)
  · obtain ⟨d', hd'm, hc⟩ := hP.stored _ hf
    rw [hc] at hyc ⊢
    rw [PP.disj_of_mem hd hd'm hdm (rsG_meets_of_mem hyc hy)]

/-- The snap of the integer interval of a union of state cells which is an interval of sites
clips back to it. -/
theorem rsG_clip_snap_ivOf {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (B : Finset (Fin X.part.n))
    (hint : PKOutputs.IsInterval (X.part.phys B)) (hne : (X.part.phys B).Nonempty) :
    clip L (PP.snap R.cells (ivOf (X.part.phys B))) = X.part.phys B := by
  set I := X.part.phys B with hIdef
  have hcellsub : ∀ y ∈ I, X.part.cell (X.part.cellOf y) ⊆ I := fun y hy =>
    X.part.cell_subset_phys ((X.part.mem_phys).1 hy)
  have hlo : (ivOf I).lo = ((I.min' hne).val : ℤ) := by simp [ivOf, hne]
  have hhi : (ivOf I).hi = ((I.max' hne).val : ℤ) := by simp [ivOf, hne]
  have hmin := I.min'_mem hne
  have hmax := I.max'_mem hne
  apply Finset.Subset.antisymm
  · intro x hx
    rw [mem_clip] at hx
    set m := R.cells.filter (fun c => decide (c.Meets (ivOf I))) with hm
    have hmem : ∀ c, c ∈ m ↔ c ∈ R.cells ∧ c.Meets (ivOf I) := by
      intro c; simp [hm]
    have hSlo : (PP.snap R.cells (ivOf I)).lo = m.foldl (fun m c => min m c.lo) (ivOf I).lo := rfl
    have hShi : (PP.snap R.cells (ivOf I)).hi = m.foldl (fun m c => max m c.hi) (ivOf I).hi := rfl
    by_cases h1 : (x.val : ℤ) < (ivOf I).lo
    · rcases (PP.foldl_min_spec m (ivOf I).lo).2 with h2 | ⟨c, hc, h2⟩
      · omega
      · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
        have hxc : x ∈ clip L c := by
          rw [mem_clip]; unfold PP.Iv.Meets at hc2; omega
        have hmc : I.min' hne ∈ clip L c := by
          rw [mem_clip]; unfold PP.Iv.Meets at hc2; omega
        have := rsG_cell_of_stored hP hd hc1 hmc
        exact hcellsub _ hmin (this ▸ hxc)
    by_cases h3 : (ivOf I).hi < (x.val : ℤ)
    · rcases (PP.foldl_max_spec m (ivOf I).hi).2 with h2 | ⟨c, hc, h2⟩
      · omega
      · obtain ⟨hc1, hc2⟩ := (hmem c).1 hc
        have hxc : x ∈ clip L c := by
          rw [mem_clip]; unfold PP.Iv.Meets at hc2; omega
        have hmc : I.max' hne ∈ clip L c := by
          rw [mem_clip]; unfold PP.Iv.Meets at hc2; omega
        have := rsG_cell_of_stored hP hd hc1 hmc
        exact hcellsub _ hmax (this ▸ hxc)
    · refine hint _ _ x hmin hmax ?_ ?_
      · rw [Fin.le_def]; omega
      · rw [Fin.le_def]; omega
  · exact (rsG_sub_clip_ivOf I).trans (rsG_clip_snap hd _)

/-! ### Counting the cells of a collar (for H-7) -/

theorem rsG_iterR_succ (cells : List PP.Iv) (n : ℕ) :
    ∀ h, PP.iterR cells (n + 1) h = PP.stepR cells (PP.iterR cells n h) := by
  induction n with
  | zero => intro h; rfl
  | succ n ih => intro h; exact ih (PP.stepR cells h)

theorem rsG_iterL_succ (cells : List PP.Iv) (n : ℕ) :
    ∀ l, PP.iterL cells (n + 1) l = PP.stepL cells (PP.iterL cells n l) := by
  induction n with
  | zero => intro l; rfl
  | succ n ih => intro l; exact ih (PP.stepL cells l)

theorem rsG_iterR_mono (cells : List PP.Iv) (h : ℤ) {j j' : ℕ} (hjj : j ≤ j') :
    PP.iterR cells j h ≤ PP.iterR cells j' h := by
  induction hjj with
  | refl => exact le_rfl
  | step _ ih => rw [rsG_iterR_succ]; exact ih.trans (PP.stepR_gt _ _).le

theorem rsG_iterL_anti (cells : List PP.Iv) (l : ℤ) {j j' : ℕ} (hjj : j ≤ j') :
    PP.iterL cells j' l ≤ PP.iterL cells j l := by
  induction hjj with
  | refl => exact le_rfl
  | step _ ih => rw [rsG_iterL_succ]; exact (PP.stepL_lt _ _).le.trans ih

theorem rsG_cellOf_mono (Pt : Partition L) {a b : Fin L} (h : a ≤ b) : Pt.cellOf a ≤ Pt.cellOf b := by
  by_contra hc
  rw [not_le] at hc
  exact absurd h (not_le.2 (Pt.cell_lt hc (Pt.mem_cellOf b) (Pt.mem_cellOf a)))

/-- The state cell of the site right of the right end `h` of a union of cells ends at
`stepR h`. -/
theorem rsG_stepR_cell {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (lo h : ℤ)
    (hg : PP.GoodZ R.cells lo h) (hlo : lo ≤ h) (s : Fin L) (hs : (s.val : ℤ) = h + 1) :
    ∀ y ∈ X.part.cell (X.part.cellOf s), h < (y.val : ℤ) ∧ (y.val : ℤ) ≤ PP.stepR R.cells h := by
  intro y hy
  unfold PP.stepR
  split
  · rename_i c hc
    have hcm := List.mem_of_find?_eq_some hc
    have hcp := List.find?_some hc
    simp only [decide_eq_true_eq] at hcp
    have hsc : s ∈ clip L c := by rw [mem_clip]; omega
    rw [rsG_cell_of_stored hP hd hcm hsc, mem_clip] at hy
    have hclo : h < c.lo := by
      by_contra hcon
      have := hg c hcm ⟨by omega, by omega⟩
      omega
    omega
  · rename_i hn
    have hfree : ∀ d ∈ R.cells, s ∉ clip L d := by
      intro d hdm hsd
      have := List.find?_eq_none.mp hn d hdm
      rw [mem_clip] at hsd
      exact this (by simp only [decide_eq_true_eq]; omega)
    have hsc := X.part.mem_cellOf s
    cases hf : X.isPart (X.part.cellOf s)
    · obtain ⟨s', hc, -⟩ := hP.free _ hf
      rw [hc, Finset.mem_singleton] at hsc hy
      subst hsc
      subst hy
      omega
    · obtain ⟨d, hdm, hc⟩ := hP.stored _ hf
      rw [hc] at hsc
      exact absurd hsc (hfree d hdm)

/-- Mirror of `rsG_stepR_cell`. -/
theorem rsG_stepL_cell {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (l hi : ℤ)
    (hg : PP.GoodZ R.cells l hi) (hl : l ≤ hi) (s : Fin L) (hs : (s.val : ℤ) = l - 1) :
    ∀ y ∈ X.part.cell (X.part.cellOf s), PP.stepL R.cells l ≤ (y.val : ℤ) ∧ (y.val : ℤ) < l := by
  intro y hy
  unfold PP.stepL
  split
  · rename_i c hc
    have hcm := List.mem_of_find?_eq_some hc
    have hcp := List.find?_some hc
    simp only [decide_eq_true_eq] at hcp
    have hsc : s ∈ clip L c := by rw [mem_clip]; omega
    rw [rsG_cell_of_stored hP hd hcm hsc, mem_clip] at hy
    have hchi : c.hi < l := by
      by_contra hcon
      have := hg c hcm ⟨by omega, by omega⟩
      omega
    omega
  · rename_i hn
    have hfree : ∀ d ∈ R.cells, s ∉ clip L d := by
      intro d hdm hsd
      have := List.find?_eq_none.mp hn d hdm
      rw [mem_clip] at hsd
      exact this (by simp only [decide_eq_true_eq]; omega)
    have hsc := X.part.mem_cellOf s
    cases hf : X.isPart (X.part.cellOf s)
    · obtain ⟨s', hc, -⟩ := hP.free _ hf
      rw [hc, Finset.mem_singleton] at hsc hy
      subst hsc
      subst hy
      omega
    · obtain ⟨d, hdm, hc⟩ := hP.stored _ hf
      rw [hc] at hsc
      exact absurd hsc (hfree d hdm)

/-- **Right collar count**: if a booking `Bs` contains a site of `I ⊆ C` and a site `x` beyond the
`N`-th cell to the right of `snap C`, it has at least `N` cells not meeting `I`. -/
theorem rsG_right {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (Bs : Finset (Fin X.part.n)) (hBs : PV.IsIval Bs) (I : Finset (Fin L)) (C : PP.Iv)
    (hI : I ⊆ X.part.phys Bs) (hIC : I ⊆ clip L C) (y0 : Fin L) (hy0 : y0 ∈ I)
    (N : ℕ) (x : Fin L) (hx : x ∈ X.part.phys Bs)
    (hxr : PP.iterR R.cells N (PP.snap R.cells C).hi < (x.val : ℤ)) :
    N ≤ (Bs \ X.part.meeting I).card := by
  have hIS : ∀ y ∈ I, (PP.snap R.cells C).lo ≤ (y.val : ℤ) ∧ (y.val : ℤ) ≤ (PP.snap R.cells C).hi :=
    fun y hy => mem_clip.1 (rsG_clip_snap hd C (hIC hy))
  have hgood : ∀ j, PP.GoodZ R.cells (PP.snap R.cells C).lo
      (PP.iterR R.cells j (PP.snap R.cells C).hi) := fun j =>
    PP.goodZ_iterR R.cells hd _ j _ (PP.snap R.cells C).le (PP.unionOfCells_snap R.cells hd C).1
  have hge : ∀ j, (PP.snap R.cells C).hi ≤ PP.iterR R.cells j (PP.snap R.cells C).hi :=
    fun j => PP.le_iterR _ _ _
  have hy0S := hIS y0 hy0
  have hlt : ∀ j : Fin N, PP.iterR R.cells j (PP.snap R.cells C).hi + 1 < L := by
    intro j
    have h1 := rsG_iterR_mono R.cells (PP.snap R.cells C).hi (Nat.succ_le_of_lt j.2)
    rw [rsG_iterR_succ] at h1
    have h2 := PP.stepR_gt R.cells (PP.iterR R.cells j (PP.snap R.cells C).hi)
    have := x.2
    omega
  let site : Fin N → Fin L := fun j =>
    ⟨(PP.iterR R.cells j (PP.snap R.cells C).hi + 1).toNat, by
      have := hlt j
      have := hge j
      omega⟩
  have hsv : ∀ j, ((site j).val : ℤ) = PP.iterR R.cells j (PP.snap R.cells C).hi + 1 := by
    intro j
    have := hge j
    simp only [site]
    omega
  have hcell : ∀ j : Fin N, ∀ y ∈ X.part.cell (X.part.cellOf (site j)),
      PP.iterR R.cells j (PP.snap R.cells C).hi < (y.val : ℤ) ∧
        (y.val : ℤ) ≤ PP.iterR R.cells (j + 1) (PP.snap R.cells C).hi := by
    intro j
    rw [rsG_iterR_succ]
    exact rsG_stepR_cell hP hd _ _ (hgood j) ((PP.snap R.cells C).le.trans (hge j)) (site j)
      (hsv j)
  have hin0 := (X.part.mem_phys).1 (hI hy0)
  have hinx := (X.part.mem_phys).1 hx
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin N)))
    (t := Bs \ X.part.meeting I) (fun j => X.part.cellOf (site j)) (fun j _ => ?_)
    (fun j _ j' _ hjj => ?_)
  · simpa using this
  · refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · refine hBs _ _ _ hin0 hinx (rsG_cellOf_mono _ ?_) (rsG_cellOf_mono _ ?_)
      · rw [Fin.le_def]; have := hsv j; have := hge j; omega
      · rw [Fin.le_def]
        have h1 := rsG_iterR_mono R.cells (PP.snap R.cells C).hi (Nat.succ_le_of_lt j.2)
        rw [rsG_iterR_succ] at h1
        have h2 := PP.stepR_gt R.cells (PP.iterR R.cells j (PP.snap R.cells C).hi)
        have := hsv j
        omega
    · intro hm
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hm).2
      rw [Finset.mem_inter] at hy
      have h1 := (hcell j y hy.1).1
      have h2 := (hIS y hy.2).2
      have := hge j
      omega
  · have hjj' : ∀ a b : Fin N, a < b → X.part.cellOf (site a) ≠ X.part.cellOf (site b) := by
      intro a b hab heq
      have hb := X.part.mem_cellOf (site b)
      rw [← heq] at hb
      have h1 := (hcell a _ hb).2
      have h2 := rsG_iterR_mono R.cells (PP.snap R.cells C).hi (show (a : ℕ) + 1 ≤ b from hab)
      have := hsv b
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hjj' _ _ h hjj
    · exact hjj' _ _ h hjj.symm

/-- **Left collar count** (mirror of `rsG_right`). -/
theorem rsG_left {X : State L} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (Bs : Finset (Fin X.part.n)) (hBs : PV.IsIval Bs) (I : Finset (Fin L)) (C : PP.Iv)
    (hI : I ⊆ X.part.phys Bs) (hIC : I ⊆ clip L C) (y0 : Fin L) (hy0 : y0 ∈ I)
    (N : ℕ) (x : Fin L) (hx : x ∈ X.part.phys Bs)
    (hxl : (x.val : ℤ) < PP.iterL R.cells N (PP.snap R.cells C).lo) :
    N ≤ (Bs \ X.part.meeting I).card := by
  have hIS : ∀ y ∈ I, (PP.snap R.cells C).lo ≤ (y.val : ℤ) ∧ (y.val : ℤ) ≤ (PP.snap R.cells C).hi :=
    fun y hy => mem_clip.1 (rsG_clip_snap hd C (hIC hy))
  have hgood : ∀ j, PP.GoodZ R.cells (PP.iterL R.cells j (PP.snap R.cells C).lo)
      (PP.snap R.cells C).hi := fun j =>
    PP.goodZ_iterL R.cells hd _ j _ (PP.snap R.cells C).le (PP.unionOfCells_snap R.cells hd C).1
  have hle : ∀ j, PP.iterL R.cells j (PP.snap R.cells C).lo ≤ (PP.snap R.cells C).lo :=
    fun j => PP.iterL_le _ _ _
  have hy0S := hIS y0 hy0
  have hpos : ∀ j : Fin N, 0 ≤ PP.iterL R.cells j (PP.snap R.cells C).lo - 1 := by
    intro j
    have h1 := rsG_iterL_anti R.cells (PP.snap R.cells C).lo (Nat.succ_le_of_lt j.2)
    rw [rsG_iterL_succ] at h1
    have h2 := PP.stepL_lt R.cells (PP.iterL R.cells j (PP.snap R.cells C).lo)
    omega
  let site : Fin N → Fin L := fun j =>
    ⟨(PP.iterL R.cells j (PP.snap R.cells C).lo - 1).toNat, by
      have := hpos j
      have := hle j
      have := y0.2
      omega⟩
  have hsv : ∀ j, ((site j).val : ℤ) = PP.iterL R.cells j (PP.snap R.cells C).lo - 1 := by
    intro j
    have := hpos j
    simp only [site]
    omega
  have hcell : ∀ j : Fin N, ∀ y ∈ X.part.cell (X.part.cellOf (site j)),
      PP.iterL R.cells (j + 1) (PP.snap R.cells C).lo ≤ (y.val : ℤ) ∧
        (y.val : ℤ) < PP.iterL R.cells j (PP.snap R.cells C).lo := by
    intro j
    rw [rsG_iterL_succ]
    exact rsG_stepL_cell hP hd _ _ (hgood j) ((hle j).trans (PP.snap R.cells C).le) (site j)
      (hsv j)
  have hin0 := (X.part.mem_phys).1 (hI hy0)
  have hinx := (X.part.mem_phys).1 hx
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin N)))
    (t := Bs \ X.part.meeting I) (fun j => X.part.cellOf (site j)) (fun j _ => ?_)
    (fun j _ j' _ hjj => ?_)
  · simpa using this
  · refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · refine hBs _ _ _ hinx hin0 (rsG_cellOf_mono _ ?_) (rsG_cellOf_mono _ ?_)
      · rw [Fin.le_def]
        have h1 := rsG_iterL_anti R.cells (PP.snap R.cells C).lo (Nat.succ_le_of_lt j.2)
        rw [rsG_iterL_succ] at h1
        have h2 := PP.stepL_lt R.cells (PP.iterL R.cells j (PP.snap R.cells C).lo)
        have := hsv j
        omega
      · rw [Fin.le_def]; have := hsv j; have := hle j; omega
    · intro hm
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hm).2
      rw [Finset.mem_inter] at hy
      have h1 := (hcell j y hy.1).2
      have h2 := (hIS y hy.2).1
      have := hle j
      omega
  · have hjj' : ∀ a b : Fin N, a < b → X.part.cellOf (site a) ≠ X.part.cellOf (site b) := by
      intro a b hab heq
      have hb := X.part.mem_cellOf (site b)
      rw [← heq] at hb
      have h1 := (hcell a _ hb).1
      have h2 := rsG_iterL_anti R.cells (PP.snap R.cells C).lo (show (a : ℕ) + 1 ≤ b from hab)
      have := hsv b
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hjj' _ _ h hjj
    · exact hjj' _ _ h hjj.symm

theorem rsG_tsum_entry_zero {ι : Type*} (f : ι → Op L) (x y : Config L)
    (h : ∀ i, f i x y = 0) : (∑' i, f i) x y = 0 := by
  by_cases hf : Summable f
  · have h1 := hf.hasSum.map (Matrix.entryAddMonoidHom ℂ x y) (continuous_id.matrix_elem x y)
    have h2 : HasSum (fun i => (Matrix.entryAddMonoidHom ℂ x y) (f i)) 0 := by
      have : (fun i => (Matrix.entryAddMonoidHom ℂ x y) (f i)) = fun _ => 0 := funext h
      rw [this]
      exact hasSum_zero
    exact h1.unique h2
  · rw [tsum_eq_zero_of_not_summable hf]
    rfl

theorem rsG_tsum_supp {ι : Type*} {S : Finset (Fin L)} (f : ι → Op L)
    (h : ∀ i, MFI.SupportedOn S (f i)) : MFI.SupportedOn S (∑' i, f i) :=
  fun j hj Q => (SemiconjBy.tsum_left (fun i => (h i j hj Q).symm)).symm

/-- Conjugation by a product of gates on pairwise disjoint supports, one of which is `(T, U)` and
the others disjoint from `T`, of an operator supported on `T`. -/
theorem rsG_conj_gates (T : Finset (Fin L)) (hT : T.Nonempty) (U : unitaryGroup (Config L) ℂ)
    (X : Op L) (hX : MFI.SupportedOn T X) (hU : MFI.SupportedOn T U.val) :
    ∀ xs : List (BHComponents.Component L), BHComponents.Supported xs →
      xs.Pairwise (fun x y => Disjoint x.1 y.1) →
      (∀ x ∈ xs, (x.1 = T ∧ x.2 = U) ∨ Disjoint x.1 T) →
      ((BHComponents.gates xs : Op L) * X * star (BHComponents.gates xs : Op L) =
        if ∃ x ∈ xs, x.1 = T then U.val * X * star U.val else X)
  | [], _, _, _ => by simp [BHComponents.gates]
  | x :: xs, hs, hpw, hc => by
    have ih := rsG_conj_gates T hT U X hX hU xs (fun y hy => hs y (by simp [hy]))
      (List.pairwise_cons.1 hpw).2 (fun y hy => hc y (by simp [hy]))
    have eq : (BHComponents.gates (x :: xs) : Op L) =
        x.2.val * (BHComponents.gates xs : Op L) := by
      simp [BHComponents.gates]
    have e2 : (BHComponents.gates (x :: xs) : Op L) * X *
        star (BHComponents.gates (x :: xs) : Op L) =
        x.2.val * ((BHComponents.gates xs : Op L) * X * star (BHComponents.gates xs : Op L)) *
          star x.2.val := by
      rw [eq, star_mul]
      simp only [Matrix.mul_assoc]
    rw [e2, ih]
    obtain ⟨i0, hi0⟩ := hT
    rcases hc x (by simp) with ⟨h1, h2⟩ | hd
    · have hno : ¬ ∃ y ∈ xs, y.1 = T := by
        rintro ⟨y, hy, hyT⟩
        have := (List.pairwise_cons.1 hpw).1 y hy
        rw [h1, hyT] at this
        exact Finset.disjoint_left.1 this hi0 hi0
      rw [ite_eq_right hno, ite_eq_left ⟨x, by simp, h1⟩, h2]
    · have hxT : x.1 ≠ T := fun h => Finset.disjoint_left.1 hd (h ▸ hi0) hi0
      have hiff : (∃ y ∈ x :: xs, y.1 = T) ↔ ∃ y ∈ xs, y.1 = T := by
        constructor
        · rintro ⟨y, hy, hyT⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hyT hxT
          · exact ⟨y, hy, hyT⟩
        · rintro ⟨y, hy, hyT⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, hyT⟩
      have hZ : MFI.SupportedOn T (if ∃ y ∈ xs, y.1 = T then U.val * X * star U.val else X) := by
        split_ifs
        · exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hU hX)
            (IntervalAverage.SupportedOn.star' hU)
        · exact hX
      have hcomm := BoundedMBL.commute_supported_disjoint (hs x (by simp)) hZ hd
      rw [hcomm.eq, Matrix.mul_assoc, x.2.property.2, Matrix.mul_one]
      by_cases hex : ∃ y ∈ xs, y.1 = T
      · rw [ite_eq_left hex, ite_eq_left (hiff.2 hex)]
      · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.1 h))]

/-! ## The frozen items -/

section Frozen
variable (hS : Sched P par) (hI : InterWF P ω o (gpass P Y).inter)
  (hp : PendInter P (gpass P Y)) (hR : RInv par Y R)
include hS hI hp hR

theorem rsG_facts : StepFacts par Y.st.k (oracle P gate Y R) R := rule_facts gate hS hI hR

theorem rsG_sub (τ : TIdx P par gate Y R) :
    (bC τ).Sub (bB τ) ∧ (bB τ).Sub (bS τ) ∧ bS τ = guardIv (gpass P Y) R (bB τ) :=
  (rsG_facts gate hS hI hp hR).sub _ (rsG_birth gate τ)

theorem rsG_cells_disj' : (reg' P par gate Y R).cells.Pairwise (fun c c' => ¬ c.Meets c') :=
  regInv_cells_disjoint (rsG_facts gate hS hI hp hR).wf

/-- Two births whose guards share a site of `Λ` are equal (B-9). -/
theorem rsG_eq_of_mem (τ τ' : TIdx P par gate Y R) {i : Fin L} (h1 : i ∈ clip L (bS τ))
    (h2 : i ∈ clip L (bS τ')) : τ = τ' := by
  by_contra hne
  have hne' : τ.1 ≠ τ'.1 := fun h => hne (Subtype.ext h)
  have hg : (bs P par gate Y R).Pairwise (fun e e' => ¬ e.2.2.Meets e'.2.2) :=
    (rsG_facts gate hS hI hp hR).guards
  have hg' := List.pairwise_iff_get.1 hg
  have hm : ((bs P par gate Y R).get τ.1).2.2.Meets ((bs P par gate Y R).get τ'.1).2.2 :=
    rsG_meets_of_mem h1 h2
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact hg' τ.1 τ'.1 hlt hm
  · exact hg' τ'.1 τ.1 hlt ⟨hm.2, hm.1⟩

/-- H-2. Tables and cores after the pass: old atoms keep theirs, promoted atoms are positive. -/
theorem gpass_tcoh : TCoh (gpass P Y).st R := by
  intro j K ρ h
  rcases j with j | j
  · exact hR.table j K ρ h
  · simp [gpass, wstate, Weak.promote] at h

/-- H-3. Origins after the pass and G1: every live origin of the intermediate state that is
nonzero at creation has a nonempty interval (old: `OCoh`; new: (P2) for its record `R_g`) and is
an origin of the register after G1, with its interval. -/
theorem gpass_ocoh : ∀ o', (gpass P Y).geo.live o' = true → ((gpass P Y).geo.origin o').nz = true →
    ((gpass P Y).geo.origin o').I.Nonempty ∧
    ∃ e ∈ R.origins ++ (oracle P gate Y R).seeds.map
        (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)),
      e.live = true ∧ e.nz = true ∧ ((gpass P Y).geo.origin o').I = clip L e.iv := by
  intro o' hl hnz
  rcases o' with o0 | ⟨i, hi⟩
  · obtain ⟨hne, e, he, h1, h2, h3⟩ := hR.orig o0 hl hnz
    exact ⟨hne, e, List.mem_append_left _ he, h1, h2, h3⟩
  · have hq := hp.p2.ival (Sum.inr (Sum.inl ⟨i, hi⟩))
    have hq' : PKOutputs.IsInterval (Y.st.part.phys (Weak.base Y.st i)) ∧
        (Y.st.part.phys (Weak.base Y.st i)).Nonempty := hq
    refine ⟨hq'.2, ⟨(seedOf P Y R i).iv, (seedOf P Y R i).n, true, (seedOf P Y R i).nz⟩, ?_,
      rfl, hnz, ?_⟩
    · exact List.mem_append_right _ (List.mem_map.2 ⟨seedOf P Y R i,
        List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩, rfl⟩)
    · show Y.st.part.phys (Weak.base Y.st i) =
        clip L (PP.snap R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i))))
      exact (rsG_clip_snap_ivOf hR.part (regInv_cells_disjoint hR.reg) _ hq'.1 hq'.2).symm

/-- H-5. The cell of a new table is the clip of its guard. -/
theorem tCell_cell (τ : TIdx P par gate Y R) :
    (part' P par gate Y R).cell (tCell P par gate Y R τ) = clip L (bS τ) := by
  have hF := rsG_facts gate hS hI hp hR
  have hmem : bS τ ∈ (reg' P par gate Y R).cells := hF.cells _ (rsG_birth gate τ)
  have hi : (clip L (bB τ)).min' τ.2 ∈ clip L (bS τ) :=
    clip_mono (rsG_sub gate hS hI hp hR τ).2.1 (Finset.min'_mem _ _)
  exact partOf_stored L _ (rsG_cells_disj' gate hS hI hp hR) _ hmem _ hi

theorem rsG_minB_mem (τ : TIdx P par gate Y R) :
    (clip L (bB τ)).min' τ.2 ∈ clip L (bS τ) :=
  clip_mono (rsG_sub gate hS hI hp hR τ).2.1 (Finset.min'_mem _ _)

/-- H-6. Different births have different cells. -/
theorem tCell_inj (τ τ' : TIdx P par gate Y R)
    (h : tCell P par gate Y R τ = tCell P par gate Y R τ') : τ = τ' := by
  have h1 := rsG_minB_mem gate hS hI hp hR τ
  have h2 : (clip L (bB τ)).min' τ.2 ∈ clip L (bS τ') := by
    rw [← tCell_cell gate hS hI hp hR τ', ← h, tCell_cell gate hS hI hp hR τ]
    exact h1
  exact rsG_eq_of_mem gate hS hI hp hR τ τ' h1 h2

/-- A table assigned to `B` has its core inside `B ∩ Λ` (B-10 with `TCoh`). -/
theorem rsG_table_core (τ : TIdx P par gate Y R) (j : (gpass P Y).st.aIdx) {K : Finset (Fin L)}
    {ρ : ℝ} (hk : ((gpass P Y).st.atom j).kind = .table K ρ) (h : (K ∩ clip L (bB τ)).Nonempty) :
    K ⊆ clip L (bB τ) ∧ K.Nonempty := by
  obtain ⟨Pc, hPc, hK, hne, -⟩ := gpass_tcoh hS hI hp hR j K ρ hk
  obtain ⟨i, hi⟩ := h
  rw [Finset.mem_inter, hK] at hi
  have hsub := (rsG_facts gate hS hI hp hR).noCut _ (rsG_birth gate τ) Pc hPc
    (rsG_meets_of_mem hi.1 hi.2)
  exact ⟨by rw [hK]; exact clip_mono hsub, hne⟩

/-- A bare or positive atom assigned to `B` is booked inside the guard. -/
theorem rsG_book_sub (τ : TIdx P par gate Y R) (j : (gpass P Y).st.aIdx)
    (h : AsgAtom (gpass P Y) (bB τ) j) (hnt : ¬ ((gpass P Y).st.atom j).IsTable) :
    (gpass P Y).st.part.phys ((gpass P Y).st.atom j).book ⊆ clip L (bS τ) := by
  rw [(rsG_sub gate hS hI hp hR τ).2.2]
  refine Subset.trans ?_ (rsG_asgSites_sub (regInv_cells_disjoint hR.reg) _)
  intro i hi
  unfold asgSites
  rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hnt⟩, hi⟩

/-- A bare or positive atom is supported on its booking. -/
theorem rsG_supp_book (j : (gpass P Y).st.aIdx) (hnt : ¬ ((gpass P Y).st.atom j).IsTable) :
    MFI.SupportedOn ((gpass P Y).st.part.phys ((gpass P Y).st.atom j).book)
      ((gpass P Y).st.atom j).op := by
  rcases hk : ((gpass P Y).st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · obtain ⟨h1, h2⟩ := hI.j0.bare j src hk
    have h1' : ((gpass P Y).st.atom j).op = bareTerm ω o src := h1
    have h2' : ((gpass P Y).st.atom j).book = (gpass P Y).st.part.meeting (bareSites src) := h2
    rw [h1', h2']
    exact MFI.SupportedOn.mono (bareTerm_supported ω o src) (Partition.subset_phys_meeting _ _)
  · exact (hI.j2.pos j p x α I0 hk).1
  · exact absurd ⟨K, ρ, hk⟩ hnt


/-- H-7. **Isolation, first half** (1.5): an assigned pending record is supported inside `B ∩ Λ`
(its extent lies in the initial collar of `C`). -/
theorem asgPend_base (τ : TIdx P par gate Y R) (q : (gpass P Y).st.pend.idx)
    (h : AsgPend P (gpass P Y) (bC τ) q) :
    (gpass P Y).st.part.phys ((gpass P Y).st.pend.entry q).base ⊆ clip L (bB τ) := by
  have hF := rsG_facts gate hS hI hp hR
  have hd := regInv_cells_disjoint hR.reg
  have hP := gpass_pcoh (P := P) hR
  obtain ⟨hgr, -, hIC⟩ := h
  have hBk : PV.IsIval ((gpass P Y).st.pend.entry q).base := (hI.j2.pend q).2.2.2.2
  obtain ⟨y0, hy0⟩ := (hp.p2.ival q).2
  have hsubI := hp.p2.sub q
  have hcol := hF.collar _ (rsG_birth gate τ)
  -- the arithmetic: fewer cells off `I_o` than the collar
  have hcount : (((gpass P Y).st.pend.entry q).base \
      (gpass P Y).st.part.meeting ((gpass P Y).ori q).I).card < (cfg par Y.st.k).collar := by
    have hreach := hp.p3.reach q
    have hn := hp.p3.npos q
    have hs3 : P.s = 3 := hS.s
    have hb : P.b (gpass P Y).st.k = par.a (Y.st.k + 1) := hS.a (Y.st.k + 1)
    rw [hb] at hgr
    rw [hs3] at hreach
    have hcol3 : 3 * par.a (Y.st.k + 1) ≤ (cfg par Y.st.k).collar := by
      show 3 * par.a (Y.st.k + 1) ≤ ⌈par.K0 * (par.a Y.st.k : ℝ)⌉₊
      have hK0 := par.K0_ge
      have hr := par.hi_ratio Y.st.k
      have ha : (0 : ℝ) ≤ par.a Y.st.k := Nat.cast_nonneg _
      have hs : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
      rw [hs] at hK0
      have h1 : ((3 * par.a (Y.st.k + 1) : ℕ) : ℝ) ≤ par.K0 * (par.a Y.st.k : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right hK0 ha
        linarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  intro x hx
  rw [mem_clip]
  by_contra hxB
  have hxP : ¬ ((PP.preimage R.cells (bC τ) (cfg par Y.st.k).collar).lo ≤ (x.val : ℤ) ∧
      (x.val : ℤ) ≤ (PP.preimage R.cells (bC τ) (cfg par Y.st.k).collar).hi) :=
    fun h => hxB ⟨hcol.1.trans h.1, h.2.trans hcol.2⟩
  rcases not_and_or.1 hxP with h1 | h1
  · have := rsG_left hP hd _ hBk _ (bC τ) hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega
  · have := rsG_right hP hd _ hBk _ (bC τ) hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega

/-- H-8. An assigned atom is supported inside the new cell `S_B ∩ Λ`. -/
theorem asgAtom_supp (τ : TIdx P par gate Y R) (j : (gpass P Y).st.aIdx)
    (h : AsgAtom (gpass P Y) (bB τ) j) :
    MFI.SupportedOn (clip L (bS τ)) ((gpass P Y).st.atom j).op := by
  have hd := regInv_cells_disjoint hR.reg
  by_cases ht : ((gpass P Y).st.atom j).IsTable
  · obtain ⟨K, ρ, hk⟩ := ht
    obtain ⟨i, hi⟩ := (rsG_asg_table hk).1 h
    rw [Finset.mem_inter] at hi
    obtain ⟨c, -, hsupp, hK⟩ := hI.j8.table j K ρ hk
    refine MFI.SupportedOn.mono hsupp ?_
    have hic : i ∈ (gpass P Y).st.part.cell c := hK hi.1
    show (gpass P Y).st.part.cell c ⊆ _
    have hBS := clip_mono (L := L) (rsG_sub gate hS hI hp hR τ).2.1
    cases hf : (gpass P Y).st.isPart c
    · obtain ⟨i', hc, -⟩ := (gpass_pcoh hR).free c hf
      rw [hc] at hic ⊢
      rw [Finset.mem_singleton] at hic
      subst hic
      exact Finset.singleton_subset_iff.2 (hBS hi.2)
    · obtain ⟨d, hdm, hc⟩ := (gpass_pcoh hR).stored c hf
      rw [hc] at hic ⊢
      have hs := rsG_cell_sub_snap hd hdm (rsG_meets_of_mem hic hi.2)
      rw [(rsG_sub gate hS hI hp hR τ).2.2]
      exact (clip_mono hs).trans (rsG_snap_sub_guard hd _)
  · exact MFI.SupportedOn.mono (rsG_supp_book hS hI hp hR j ht)
      (rsG_book_sub gate hS hI hp hR τ j h ht)

/-- H-9. An atom is assigned to at most one birth (the guards are disjoint). -/
theorem asgAtom_unique (τ τ' : TIdx P par gate Y R) (j : (gpass P Y).st.aIdx)
    (h : AsgAtom (gpass P Y) (bB τ) j) (h' : AsgAtom (gpass P Y) (bB τ') j) : τ = τ' := by
  by_cases ht : ((gpass P Y).st.atom j).IsTable
  · obtain ⟨K, ρ, hk⟩ := ht
    obtain ⟨h1, ⟨i, hi⟩⟩ := rsG_table_core gate hS hI hp hR τ j hk ((rsG_asg_table hk).1 h)
    obtain ⟨h2, -⟩ := rsG_table_core gate hS hI hp hR τ' j hk ((rsG_asg_table hk).1 h')
    exact rsG_eq_of_mem gate hS hI hp hR τ τ'
      (clip_mono (rsG_sub gate hS hI hp hR τ).2.1 (h1 hi))
      (clip_mono (rsG_sub gate hS hI hp hR τ').2.1 (h2 hi))
  · obtain ⟨c, hc, -⟩ := (rsG_asg_nontable ht).1 h
    obtain ⟨i, hi⟩ := (gpass P Y).st.part.cell_nonempty c
    have hi' : i ∈ (gpass P Y).st.part.phys ((gpass P Y).st.atom j).book :=
      Finset.mem_biUnion.2 ⟨c, hc, hi⟩
    exact rsG_eq_of_mem gate hS hI hp hR τ τ'
      (rsG_book_sub gate hS hI hp hR τ j h ht hi')
      (rsG_book_sub gate hS hI hp hR τ' j h' ht hi')

/-- H-10. A pending record is assigned to at most one birth. -/
theorem asgPend_unique (τ τ' : TIdx P par gate Y R) (q : (gpass P Y).st.pend.idx)
    (h : AsgPend P (gpass P Y) (bC τ) q) (h' : AsgPend P (gpass P Y) (bC τ') q) : τ = τ' := by
  obtain ⟨i, hi⟩ := (hp.p2.ival q).2
  have hCS : ∀ τ0 : TIdx P par gate Y R, (bC τ0).Sub (bS τ0) := fun τ0 =>
    sub_trans (rsG_sub gate hS hI hp hR τ0).1 (rsG_sub gate hS hI hp hR τ0).2.1
  exact rsG_eq_of_mem gate hS hI hp hR τ τ' (clip_mono (hCS τ) (h.2.2 hi))
    (clip_mono (hCS τ') (h'.2.2 hi))

/-- H-10a (proved from H-9). **The chosen table of an atom is the only one**: `asgA j = some τ`
iff `j` is assigned to the birth `τ`. So no statement about `asgA` depends on the choice. -/
theorem rule_asgA_iff (j : (gpass P Y).st.aIdx) (τ : TIdx P par gate Y R) :
    (ruleStrong P par D gate Y R).asgA j = some τ ↔ AsgAtom (gpass P Y) (bB τ) j := by
  unfold ruleStrong
  dsimp only
  constructor
  · intro h
    by_cases hex : ∃ τ : TIdx P par gate Y R, AsgAtom (gpass P Y) (bB τ) j
    · rw [dite_eq_left hex] at h
      have := Classical.choose_spec hex
      rwa [Option.some.inj h] at this
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · intro h
    have hex : ∃ τ : TIdx P par gate Y R, AsgAtom (gpass P Y) (bB τ) j := ⟨τ, h⟩
    rw [dite_eq_left hex]
    exact congrArg some (asgAtom_unique gate hS hI hp hR _ _ j (Classical.choose_spec hex) h)

/-- H-10b (proved from H-10). The same for pending records. -/
theorem rule_asgQ_iff (q : (gpass P Y).st.pend.idx) (τ : TIdx P par gate Y R) :
    (ruleStrong P par D gate Y R).asgQ q = some τ ↔ AsgPend P (gpass P Y) (bC τ) q := by
  unfold ruleStrong
  dsimp only
  constructor
  · intro h
    by_cases hex : ∃ τ : TIdx P par gate Y R, AsgPend P (gpass P Y) (bC τ) q
    · rw [dite_eq_left hex] at h
      have := Classical.choose_spec hex
      rwa [Option.some.inj h] at this
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · intro h
    have hex : ∃ τ : TIdx P par gate Y R, AsgPend P (gpass P Y) (bC τ) q := ⟨τ, h⟩
    rw [dite_eq_left hex]
    exact congrArg some (asgPend_unique gate hS hI hp hR _ _ q (Classical.choose_spec hex) h)

/-- H-12 (proved from H-6; moved up). The unitary of the cell of a birth is its rotation: the
chosen `τ'` with `tCell τ' = tCell τ` is `τ`. -/
theorem rule_T (τ : TIdx P par gate Y R) :
    (ruleStrong P par D gate Y R).T (tCell P par gate Y R τ) = rot P D Y (bC τ) (bB τ) := by
  unfold ruleStrong
  dsimp only
  have hex : ∃ τ' : TIdx P par gate Y R, tCell P par gate Y R τ' = tCell P par gate Y R τ :=
    ⟨τ, rfl⟩
  rw [dite_eq_left hex]
  rw [tCell_inj gate hS hI hp hR _ _ (Classical.choose_spec hex)]

/-- H-11. The table sum of the interface is the birth matrix. -/
theorem rule_Atab (τ : TIdx P par gate Y R) :
    (ruleStrong P par D gate Y R).Atab τ = birthOp P (gpass P Y) (bC τ) (bB τ) := by
  unfold StrongData.Atab birthOp
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((rule_asgA_iff D gate hS hI hp hR j τ).1 h1) h2
    · exact absurd ((rule_asgA_iff D gate hS hI hp hR j τ).2 h2) h1
    · rfl
  · refine tsum_congr fun q => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((rule_asgQ_iff D gate hS hI hp hR q τ).1 h1) h2
    · exact absurd ((rule_asgQ_iff D gate hS hI hp hR q τ).2 h2) h1
    · rfl

/-- H-13. The flips of the birth matrix lie in `B ∩ Λ` (atoms are diagonal, H-7). -/
theorem birthOp_flips (τ : TIdx P par gate Y R) :
    BHFibers.flips (birthOp P (gpass P Y) (bC τ) (bB τ)) ⊆ clip L (bB τ) := by
  intro j hj
  by_contra hjB
  obtain ⟨x, y, hxy, hj'⟩ := (Finset.mem_filter.1 hj).2
  apply hxy
  have hne : x ≠ y := fun h => hj' (h ▸ rfl)
  unfold birthOp
  rw [Matrix.add_apply, Matrix.sum_apply]
  have h1 : ∑ k ∈ univ.filter (fun k => AsgAtom (gpass P Y) (bB τ) k),
      ((gpass P Y).st.atom k).op x y = 0 :=
    Finset.sum_eq_zero fun k _ => hI.j9.diag k hne
  rw [h1, zero_add]
  apply rsG_tsum_entry_zero
  intro q
  split_ifs with hq
  · have hfl := flips_subset_of_supported (MFI.SupportedOn.mono (hI.j2.pend q).1
      (asgPend_base gate hS hI hp hR τ q hq))
    by_contra hz
    exact hjB (hfl (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, hz, hj'⟩))
  · rfl

/-- H-14. The birth matrix is supported on `S_B ∩ Λ` (H-7, H-8). -/
theorem birthOp_supp (τ : TIdx P par gate Y R) :
    MFI.SupportedOn (clip L (bS τ)) (birthOp P (gpass P Y) (bC τ) (bB τ)) := by
  unfold birthOp
  refine IntervalAverage.SupportedOn.add' ?_ ?_
  · exact IntervalAverage.SupportedOn.sum' _ fun j hj =>
      asgAtom_supp gate hS hI hp hR τ j (Finset.mem_filter.1 hj).2
  · refine rsG_tsum_supp _ fun q => ?_
    split_ifs with hq
    · exact MFI.SupportedOn.mono (hI.j2.pend q).1
        ((asgPend_base gate hS hI hp hR τ q hq).trans
          (clip_mono (rsG_sub gate hS hI hp hR τ).2.1))
    · exact IntervalAverage.supportedOn_zero _

/-- H-15. The rotation is supported on `S_B ∩ Λ` (T-3, T-4, H-14). -/
theorem rot_supported (τ : TIdx P par gate Y R) :
    MFI.SupportedOn (clip L (bS τ)) (rot P D Y (bC τ) (bB τ)).val := by
  unfold rot
  apply controlled_supported (clip_mono (rsG_sub gate hS hI hp hR τ).2.1)
  intro e e' hee
  rw [slice_congr (birthOp_supp gate hS hI hp hR τ) e e' hee]

/-- H-16. The rotation of a birth commutes with every atom not assigned to it: bare and positive
atoms by their bookings, tables by A2b and (X2) (`TCoh`), with T-5. -/
theorem rot_commute (τ : TIdx P par gate Y R) (j : (gpass P Y).st.aIdx)
    (h : ¬ AsgAtom (gpass P Y) (bB τ) j) :
    Commute (rot P D Y (bC τ) (bB τ)).val ((gpass P Y).st.atom j).op := by
  unfold rot
  by_cases ht : ((gpass P Y).st.atom j).IsTable
  · obtain ⟨K, ρ, hk⟩ := ht
    obtain ⟨Pc, hPc, hK, hne, hsupp⟩ := gpass_tcoh hS hI hp hR j K ρ hk
    refine controlled_commute_diag ?_ _ _ (hI.j9.diag j) hsupp
    rw [Finset.disjoint_left]
    intro i hi hiB
    apply h
    rw [rsG_asg_table hk]
    have hsub := (rsG_facts gate hS hI hp hR).a2b _ (rsG_birth gate τ) Pc hPc
      (rsG_meets_of_mem hi hiB)
    obtain ⟨i0, hi0⟩ := hne
    refine ⟨i0, Finset.mem_inter.2 ⟨hi0, ?_⟩⟩
    rw [hK] at hi0
    exact clip_mono hsub hi0
  · refine controlled_commute_diag ?_ _ _ (hI.j9.diag j) (rsG_supp_book hS hI hp hR j ht)
    rw [Finset.disjoint_left]
    intro i hi hiB
    apply h
    rw [rsG_asg_nontable ht]
    exact ⟨_, ((gpass P Y).st.part.mem_phys).1 hi, i,
      Finset.mem_inter.2 ⟨Partition.mem_cellOf _ i, hiB⟩⟩

/-- G-2 (as a lemma, used by H-17). -/
theorem rsG_T_supp (c' : Fin (part' P par gate Y R).n) :
    MFI.SupportedOn ((part' P par gate Y R).cell c') ((ruleStrong P par D gate Y R).T c').val := by
  by_cases hex : ∃ τ, tCell P par gate Y R τ = c'
  · obtain ⟨τ, rfl⟩ := hex
    rw [rule_T D gate hS hI hp hR τ, tCell_cell gate hS hI hp hR τ]
    exact rot_supported D gate hS hI hp hR τ
  · rw [rule_T_one D gate c' (fun τ h => hex ⟨τ, h⟩)]
    exact fun _ _ _ => Commute.one_right _

/-- H-17. Conjugation of the table sum by the whole `T` is conjugation by its own rotation. -/
theorem rule_Ftab (τ : TIdx P par gate Y R) :
    (ruleStrong P par D gate Y R).Ftab τ =
      (rot P D Y (bC τ) (bB τ)).val * birthOp P (gpass P Y) (bC τ) (bB τ) *
        star (rot P D Y (bC τ) (bB τ)).val := by
  unfold StrongData.Ftab StrongData.Tall
  rw [rule_Atab D gate hS hI hp hR τ]
  have hT := tCell_cell gate hS hI hp hR τ
  have key := rsG_conj_gates (clip L (bS τ)) ⟨_, rsG_minB_mem gate hS hI hp hR τ⟩
    (rot P D Y (bC τ) (bB τ)) (birthOp P (gpass P Y) (bC τ) (bB τ))
    (birthOp_supp gate hS hI hp hR τ) (rot_supported D gate hS hI hp hR τ)
    ((part' P par gate Y R).parts (ruleStrong P par D gate Y R).T)
    (Partition.parts_supported _ _ (rsG_T_supp D gate hS hI hp hR))
    (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      dsimp only
      by_cases hc : c' = tCell P par gate Y R τ
      · subst hc
        refine Or.inl ⟨hT, ?_⟩
        exact rule_T D gate hS hI hp hR τ
      · right
        rw [← hT]
        exact (part' P par gate Y R).cell_disjoint hc)
  refine key.trans (ite_eq_left ⟨_, List.mem_ofFn.2 ⟨tCell P par gate Y R τ, rfl⟩, hT⟩)

/-- G-1. (S1): the old partition refines the new one. -/
theorem rule_coarsen : (gpass P Y).st.part.Refines (part' P par gate Y R) := by
  have hF := rsG_facts gate hS hI hp hR
  refine partOf_refines L R.cells _ (rsG_cells_disj' gate hS hI hp hR) ?_ _ ?_
  · intro d hd
    rcases gen_cells_old (cfg par Y.st.k) (oracle P gate Y R) R d hd with h | ⟨e, he, hsub⟩
    · exact ⟨d, h, le_rfl, le_rfl⟩
    · exact ⟨e.2.2, hF.cells e he, hsub⟩
  · intro c
    cases hf : (gpass P Y).st.isPart c
    · obtain ⟨i, hc, -⟩ := (gpass_pcoh hR).free c hf
      exact Or.inr ⟨i, hc⟩
    · exact Or.inl ((gpass_pcoh hR).stored c hf)

/-- G-2. (S2): `T_{c′}` is supported on `c′`. -/
theorem rule_T_supp (c' : Fin (part' P par gate Y R).n) :
    MFI.SupportedOn ((part' P par gate Y R).cell c') ((ruleStrong P par D gate Y R).T c').val := by
  exact rsG_T_supp D gate hS hI hp hR c'

/-- G-4. (S3): the table sum is Hermitian (each assigned item is). -/
theorem rule_herm (τ : TIdx P par gate Y R) :
    ((ruleStrong P par D gate Y R).Atab τ).IsHermitian := by
  rw [rule_Atab D gate hS hI hp hR τ]
  unfold birthOp
  refine Matrix.IsHermitian.add ?_ ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => hI.j0.atom_herm j
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_tsum]
    refine tsum_congr fun q => ?_
    split_ifs with hq
    · exact (hI.j0.pend q).1
    · exact Matrix.conjTranspose_zero

/-- G-5. (S3): the rotated table sum is diagonal (T-1, H-11, H-13, H-17). -/
theorem rule_diag (τ : TIdx P par gate Y R) : ((ruleStrong P par D gate Y R).Ftab τ).IsDiag := by
  rw [rule_Ftab D gate hS hI hp hR τ]
  have hh := rule_herm D gate hS hI hp hR τ
  rw [rule_Atab D gate hS hI hp hR τ] at hh
  unfold rot
  exact controlled_diag D (clip L (bB τ)) _ hh (birthOp_flips gate hS hI hp hR τ)

/-- G-6. (S3): the new table is supported on its cell. -/
theorem rule_supp (τ : TIdx P par gate Y R) :
    MFI.SupportedOn ((part' P par gate Y R).cell (tCell P par gate Y R τ))
      ((ruleStrong P par D gate Y R).Ftab τ) := by
  rw [rule_Ftab D gate hS hI hp hR τ, tCell_cell gate hS hI hp hR τ]
  have hU := rot_supported D gate hS hI hp hR τ
  exact IntervalAverage.SupportedOn.mul'
    (IntervalAverage.SupportedOn.mul' hU (birthOp_supp gate hS hI hp hR τ))
    (IntervalAverage.SupportedOn.star' hU)

/-- G-7. (S3): the quantum interval lies in the cell. -/
theorem rule_core (τ : TIdx P par gate Y R) :
    clip L (bB τ) ⊆ (part' P par gate Y R).cell (tCell P par gate Y R τ) := by
  rw [tCell_cell gate hS hI hp hR τ]
  exact clip_mono (rsG_sub gate hS hI hp hR τ).2.1

/-- G-8. (S4): `T` commutes with every unassigned atom. -/
theorem rule_comm (j : (gpass P Y).st.aIdx) (h : (ruleStrong P par D gate Y R).asgA j = none) :
    Commute ((ruleStrong P par D gate Y R).Tall : Op L) ((gpass P Y).st.atom j).op := by
  unfold StrongData.Tall
  apply PMControls.commute_gates_of_forall
  intro x hx
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
  dsimp only
  by_cases hex : ∃ τ, tCell P par gate Y R τ = c'
  · obtain ⟨τ, rfl⟩ := hex
    rw [rule_T D gate hS hI hp hR τ]
    refine rot_commute D gate hS hI hp hR τ j fun ha => ?_
    rw [← rule_asgA_iff D gate hS hI hp hR j τ, h] at ha
    exact absurd ha (by simp)
  · rw [rule_T_one D gate c' (fun τ h => hex ⟨τ, h⟩)]
    exact Commute.one_left _

/-- G-10. (S8): the booking of an assigned atom meets the cell of its table. -/
theorem rule_locA (j : (gpass P Y).st.aIdx) (τ : TIdx P par gate Y R)
    (h : (ruleStrong P par D gate Y R).asgA j = some τ) :
    ((gpass P Y).st.part.phys ((gpass P Y).st.atom j).book ∩
      (part' P par gate Y R).cell (tCell P par gate Y R τ)).Nonempty := by
  have ha := (rule_asgA_iff D gate hS hI hp hR j τ).1 h
  rw [tCell_cell gate hS hI hp hR τ]
  have hBS := clip_mono (L := L) (rsG_sub gate hS hI hp hR τ).2.1
  by_cases ht : ((gpass P Y).st.atom j).IsTable
  · obtain ⟨K, ρ, hk⟩ := ht
    obtain ⟨i, hi⟩ := (rsG_asg_table hk).1 ha
    rw [Finset.mem_inter] at hi
    obtain ⟨c, hc, -, hK⟩ := hI.j8.table j K ρ hk
    refine ⟨i, Finset.mem_inter.2 ⟨?_, hBS hi.2⟩⟩
    have hc' : ((gpass P Y).st.atom j).book = {c} := hc
    rw [hc']
    exact Finset.mem_biUnion.2 ⟨c, Finset.mem_singleton_self _, hK hi.1⟩
  · obtain ⟨c, hc, i, hi⟩ := (rsG_asg_nontable ht).1 ha
    rw [Finset.mem_inter] at hi
    exact ⟨i, Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hi.1⟩, hBS hi.2⟩⟩

/-- G-11. (S8): the extent of an assigned pending record lies in the cell of its table. -/
theorem rule_locQ (q : (gpass P Y).st.pend.idx) (τ : TIdx P par gate Y R)
    (h : (ruleStrong P par D gate Y R).asgQ q = some τ) :
    (gpass P Y).st.part.phys ((gpass P Y).st.pend.entry q).base ⊆
      (part' P par gate Y R).cell (tCell P par gate Y R τ) := by
  rw [tCell_cell gate hS hI hp hR τ]
  exact (asgPend_base gate hS hI hp hR τ q ((rule_asgQ_iff D gate hS hI hp hR q τ).1 h)).trans
    (clip_mono (rsG_sub gate hS hI hp hR τ).2.1)

/-- G-12. (S2′) flags. -/
theorem rule_flag : FlagOk (ruleStrong P par D gate Y R) := by
  intro c' hc'
  have hF := rsG_facts gate hS hI hp hR
  have hd' := rsG_cells_disj' gate hS hI hp hR
  have hc'' : flagOf L (reg' P par gate Y R).cells (partOf L (reg' P par gate Y R).cells) c' =
      false := hc'
  rcases partOf_cases L _ hd' c' with ⟨hf, -⟩ | ⟨-, i, hci, hfree⟩
  · rw [hf] at hc''
    exact absurd hc'' (by simp)
  have hci' : (part' P par gate Y R).cell c' = {i} := hci
  refine ⟨?_, ?_, ?_⟩
  · show ((part' P par gate Y R).cell c').card = 1
    rw [hci', Finset.card_singleton]
  · refine rule_T_one D gate c' fun τ hτ => ?_
    have h1 := tCell_cell gate hS hI hp hR τ
    rw [hτ, hci'] at h1
    exact hfree _ (hF.cells _ (rsG_birth gate τ)) (h1 ▸ Finset.mem_singleton_self i)
  · have hi := (gpass P Y).st.part.mem_cellOf i
    refine ⟨(gpass P Y).st.part.cellOf i, ?_⟩
    cases hf : (gpass P Y).st.isPart ((gpass P Y).st.part.cellOf i)
    · obtain ⟨i', hc, -⟩ := (gpass_pcoh hR).free _ hf
      rw [hc, Finset.mem_singleton] at hi
      subst hi
      exact ⟨hc.trans hci'.symm, hf⟩
    · exfalso
      obtain ⟨d, hdm, hc⟩ := (gpass_pcoh hR).stored _ hf
      rw [hc] at hi
      rcases gen_cells_old (cfg par Y.st.k) (oracle P gate Y R) R d hdm with h | ⟨e, he, hsub⟩
      · exact hfree d h hi
      · exact hfree _ (hF.cells e he) (clip_mono hsub hi)

/-- G-14. S6′: the interval of a retired origin lies in one new cell. -/
theorem rule_retCell (o' : (gpass P Y).geo.oIdx)
    (h : (ruleData P par D gate Y R).ret o' = true) :
    ∃ c', ((gpass P Y).geo.origin o').I ⊆ (part' P par gate Y R).cell c' := by
  have h' : decide ((gpass P Y).geo.live o' = true ∧
      ∃ τ : TIdx P par gate Y R, ((gpass P Y).geo.origin o').I ⊆ clip L (bC τ)) = true := h
  rw [decide_eq_true_eq] at h'
  obtain ⟨-, τ, hτ⟩ := h'
  refine ⟨tCell P par gate Y R τ, ?_⟩
  rw [tCell_cell gate hS hI hp hR τ]
  exact hτ.trans (clip_mono (sub_trans (rsG_sub gate hS hI hp hR τ).1
    (rsG_sub gate hS hI hp hR τ).2.1))

/-- G-15. (O) of the output: every live origin that was nonzero at creation waits. -/
theorem rule_waits (o' : (ruleData P par D gate Y R).geo'.oIdx)
    (h1 : (ruleData P par D gate Y R).geo'.live o' = true)
    (h2 : ((ruleData P par D gate Y R).geo'.origin o').nz = true) :
    ∃ w, ((ruleData P par D gate Y R).geo'.origin o').I ⊆
      (ruleData P par D gate Y R).geo'.wInt w := by
  have hF := rsG_facts gate hS hI hp hR
  have hwf : PP.WFReg par Y.st.k (reg' P par gate Y R) := hF.wf
  have h1' : ((gpass P Y).geo.live o' && !ret P par gate Y R o') = true := h1
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h1'
  obtain ⟨hl, hret⟩ := h1'
  have h2' : ((gpass P Y).geo.origin o').nz = true := h2
  obtain ⟨hne, e, he, hel, hen, hI'⟩ := gpass_ocoh gate hS hI hp hR o' hl h2'
  have hno : ∀ e' ∈ births (PP.strongRegLog (cfg par Y.st.k) (oracle P gate Y R) R).2,
      ¬ e.iv.Sub e'.1 := by
    intro e' he' hsub
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 he'
    have hCB := (hF.sub _ he').1
    obtain ⟨i, hi⟩ := hne
    rw [hI'] at hi
    have hiC : i ∈ clip L ((bs P par gate Y R).get k).1 := clip_mono hsub hi
    let τ : TIdx P par gate Y R := ⟨k, ⟨i, clip_mono hCB hiC⟩⟩
    have : ret P par gate Y R o' = true := by
      unfold ret
      rw [decide_eq_true_eq]
      refine ⟨hl, τ, ?_⟩
      rw [hI']
      exact clip_mono hsub
    rw [hret] at this
    exact absurd this (by simp)
  have hmem := gen_origins (cfg par Y.st.k) (oracle P gate Y R) R e he hno
  obtain ⟨w, hw, hsub⟩ := hwf.o e hmem hel hen
  obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hw
  refine ⟨n, ?_⟩
  show ((gpass P Y).geo.origin o').I ⊆ clip L ((reg' P par gate Y R).waiting.get n).iv
  rw [hI']
  exact clip_mono hsub

/-- G-16. (W) of the output: every waiting mass exceeds `a_k`. -/
theorem rule_floor (w : (ruleData P par D gate Y R).geo'.wIdx) :
    P.a (gpass P Y).st.k < (ruleData P par D gate Y R).geo'.mass w := by
  have hwf : PP.WFReg par Y.st.k (reg' P par gate Y R) := (rsG_facts gate hS hI hp hR).wf
  have hw := hwf.w _ (List.get_mem _ w)
  show P.a Y.st.k < max _ _
  rw [hS.a]
  exact lt_of_lt_of_le hw (le_max_right _ _)

/-- **The rule's strong step is a gated step.** -/
theorem rule_isGated : IsGated P (ruleData P par D gate Y R) where
  strong :=
    { coarsen := rule_coarsen gate hS hI hp hR
      T_supp := rule_T_supp D gate hS hI hp hR
      T_one := fun c' _ h => rule_T_one D gate c' h
      herm := rule_herm D gate hS hI hp hR
      diag := rule_diag D gate hS hI hp hR
      supp := rule_supp D gate hS hI hp hR
      core := rule_core gate hS hI hp hR
      comm := rule_comm D gate hS hI hp hR
      seedBase := fun i R' hR' => by simp [GState.inter] at hR'
      locA := rule_locA D gate hS hI hp hR
      locQ := rule_locQ D gate hS hI hp hR }
  flag := rule_flag D gate hS hI hp hR
  asg := rule_asg D gate
  rel := rule_rel D gate
  whole := rule_whole D gate
  retLive := rule_retLive D gate
  retCell := rule_retCell D gate hS hI hp hR
  onto := fun o' => ⟨o', rfl⟩
  origin' := fun _ => rfl
  live' := fun _ => rfl
  waits' := rule_waits D gate hS hI hp hR
  floor' := rule_floor D gate hS hI hp hR

end Frozen

end PX.RS
