import imbrie.RSReg

/-! # RS · batch A: the oracles read from the state are admissible (`RS_workorder.md`)

`PP.Oracle.Admissible` for `RSDefs.oracle`: seeds and guards are unions of cells for **every**
interval `B` because both are defined as a `snap` (`PP_log.md` §6 item 5 is not an obstacle); the
guard contains the cells meeting `B` by definition; the reach of the guard (`guard_reach`, the
only clause with content) is (J3), (J4) for positive atoms of the intermediate state: a positive
atom has grade `< b` and at most `s·p` cells. -/

noncomputable section
open scoped Classical

namespace PX.RS

open ImbrieModel PX.PW

/-- The stored cells of a register with `RegInv` are pairwise disjoint (proved). -/
theorem regInv_cells_disjoint {par : PP.RegParams} {k : ℕ} {R : PP.Reg} (h : RegInv par k R) :
    R.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  cases k with
  | zero =>
    have h' : R = emptyReg := h
    subst h'
    exact List.Pairwise.nil
  | succ k => exact (show PP.WFReg par k R from h).cells_disjoint

theorem sub_hullS {L : ℕ} (I : PP.Iv) (S : Finset (Fin L)) : I.Sub (hullS I S) := by
  unfold hullS
  split_ifs
  · constructor
    · show min I.lo (ivOf S).lo ≤ I.lo
      exact min_le_left _ _
    · show I.hi ≤ max I.hi (ivOf S).hi
      exact le_max_left _ _
  · exact ⟨le_rfl, le_rfl⟩

theorem sub_trans {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- Counting step, right side: if the sites of `(H, i]` have fewer than `d` distinct cells, then
`i` is not beyond `d` cells to the right of `H`. -/
theorem rsA_right {cells : List PP.Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo H i : ℤ) (d : ℕ) (hlo : lo ≤ H) (hg : PP.GoodZ cells lo H)
    (hi : PP.iterR cells d H < i)
    (hn : ((Finset.Icc (H + 1) i).image (PP.cellIdx cells)).card < d) : False := by
  have h1 := PP.A0.q_iterR hd lo d H hlo hg
  rw [PP.A0.qcountZ_card hd, PP.A0.qcountZ_card hd] at h1
  have h2 : ((Finset.Icc lo i).image (PP.cellIdx cells)).card ≤
      ((Finset.Icc lo H).image (PP.cellIdx cells)).card +
        ((Finset.Icc (H + 1) i).image (PP.cellIdx cells)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro y hy
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_union] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases h : x ≤ H
    · exact Or.inl ⟨x, ⟨hx.1, h⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨by omega, hx.2⟩, rfl⟩
  have h3 : ((Finset.Icc lo (PP.iterR cells d H)).image (PP.cellIdx cells)).card ≤
      ((Finset.Icc lo i).image (PP.cellIdx cells)).card := by
    refine Finset.card_le_card ?_
    apply Finset.image_subset_image
    exact Finset.Icc_subset_Icc le_rfl hi.le
  omega

/-- Counting step, left side. -/
theorem rsA_left {cells : List PP.Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo H i : ℤ) (d : ℕ) (hlo : lo ≤ H) (hg : PP.GoodZ cells lo H)
    (hi : i < PP.iterL cells d lo)
    (hn : ((Finset.Icc i (lo - 1)).image (PP.cellIdx cells)).card < d) : False := by
  have h1 := PP.A0.q_iterL hd H d lo hlo hg
  rw [PP.A0.qcountZ_card hd, PP.A0.qcountZ_card hd] at h1
  have h2 : ((Finset.Icc i H).image (PP.cellIdx cells)).card ≤
      ((Finset.Icc lo H).image (PP.cellIdx cells)).card +
        ((Finset.Icc i (lo - 1)).image (PP.cellIdx cells)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro y hy
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_union] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases h : lo ≤ x
    · exact Or.inl ⟨x, ⟨h, hx.2⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx.1, by omega⟩, rfl⟩
  have h3 : ((Finset.Icc (PP.iterL cells d lo) H).image (PP.cellIdx cells)).card ≤
      ((Finset.Icc i H).image (PP.cellIdx cells)).card := by
    refine Finset.card_le_card ?_
    apply Finset.image_subset_image
    exact Finset.Icc_subset_Icc hi.le le_rfl
  omega

section Cells
variable {L : ℕ} {X : State L} {R : PP.Reg}

/-- All sites of one state cell have the same register cell. -/
theorem rsA_cellIdx (hC : PCoh X R) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (c : Fin X.part.n) {y z : Fin L} (hy : y ∈ X.part.cell c) (hz : z ∈ X.part.cell c) :
    PP.cellIdx R.cells (y.val : ℤ) = PP.cellIdx R.cells (z.val : ℤ) := by
  by_cases hp : X.isPart c = true
  · obtain ⟨d, hdm, hcell⟩ := hC.stored c hp
    rw [hcell, mem_clip] at hy hz
    exact (PP.A0.cellIdx_eq_iff hd _ _).2 (Or.inr ⟨d, hdm, hy, hz⟩)
  · obtain ⟨i, hcell, -⟩ := hC.free c (by simpa using hp)
    rw [hcell, Finset.mem_singleton] at hy hz
    rw [hy, hz]

/-- A state cell meeting `B` lies in `snap B`. -/
theorem rsA_cell_snap (hC : PCoh X R) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B : PP.Iv) (c0 : Fin X.part.n) {x0 : Fin L} (hx0 : x0 ∈ X.part.cell c0)
    (hxB : x0 ∈ clip L B) {y : Fin L} (hy : y ∈ X.part.cell c0) :
    (PP.snap R.cells B).lo ≤ (y.val : ℤ) ∧ (y.val : ℤ) ≤ (PP.snap R.cells B).hi := by
  obtain ⟨hU, hsub⟩ := PP.unionOfCells_snap R.cells hd B
  rw [mem_clip] at hxB
  by_cases hp : X.isPart c0 = true
  · obtain ⟨d, hdm, hcell⟩ := hC.stored c0 hp
    rw [hcell, mem_clip] at hx0 hy
    have hm : d.Meets (PP.snap R.cells B) := by
      unfold PP.Iv.Meets
      obtain ⟨h1, h2⟩ := hsub
      omega
    obtain ⟨h1, h2⟩ := hU d hdm hm
    omega
  · obtain ⟨i, hcell, -⟩ := hC.free c0 (by simpa using hp)
    rw [hcell, Finset.mem_singleton] at hx0 hy
    obtain ⟨h1, h2⟩ := hsub
    rw [hy, ← hx0]
    omega

/-- The sites right of `snap B` reached by a booking containing a cell meeting `B` have fewer
cells than the booking. -/
theorem rsA_site_right (hC : PCoh X R) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B : PP.Iv) {book : Finset (Fin X.part.n)} (hb : X.part.IsBooking book)
    {c0 : Fin X.part.n} (hc0 : c0 ∈ book) {x0 : Fin L} (hx0 : x0 ∈ X.part.cell c0)
    (hxB : x0 ∈ clip L B) (i : Fin L) (hi : i ∈ X.part.phys book)
    (_hlt : (PP.snap R.cells B).hi < (i.val : ℤ)) :
    ((Finset.Icc ((PP.snap R.cells B).hi + 1) (i.val : ℤ)).image (PP.cellIdx R.cells)).card + 1
      ≤ book.card := by
  set H := (PP.snap R.cells B).hi with hH
  have hx0H := (rsA_cell_snap hC hd B c0 hx0 hxB hx0).2
  rw [← hH] at hx0H
  have hx0n : (0 : ℤ) ≤ (x0.val : ℤ) := by positivity
  let f : Fin X.part.n → ℤ × ℤ := fun c =>
    PP.cellIdx R.cells ((Classical.choose (X.part.cell_nonempty c)).val : ℤ)
  have hsub : (Finset.Icc (H + 1) (i.val : ℤ)).image (PP.cellIdx R.cells) ⊆
      (book.erase c0).image f := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_Icc] at hy
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hy
    have hxL : x.toNat < L := by have := i.isLt; omega
    let x' : Fin L := ⟨x.toNat, hxL⟩
    have hx' : (x'.val : ℤ) = x := by show (x.toNat : ℤ) = x; omega
    have hmem : x' ∈ X.part.cell (X.part.cellOf x') := X.part.mem_cellOf x'
    have hne : X.part.cellOf x' ≠ c0 := by
      intro h
      rw [h] at hmem
      have := (rsA_cell_snap hC hd B c0 hx0 hxB hmem).2
      rw [← hH] at this
      omega
    have h1 : c0 ≤ X.part.cellOf x' := by
      by_contra hc
      have := X.part.cell_lt (not_le.1 hc) hmem hx0
      have : (x'.val : ℤ) < x0.val := by exact_mod_cast this
      omega
    have h2 : X.part.cellOf x' ≤ X.part.cellOf i := by
      by_contra hc
      have := X.part.cell_lt (not_le.1 hc) (X.part.mem_cellOf i) hmem
      have : (i.val : ℤ) < x'.val := by exact_mod_cast this
      omega
    have hc1 : X.part.cellOf i ∈ book := (X.part.mem_phys).1 hi
    have hcb : X.part.cellOf x' ∈ book := hb.2 c0 _ _ hc0 hc1 h1 h2
    refine Finset.mem_image.2 ⟨X.part.cellOf x', Finset.mem_erase.2 ⟨hne, hcb⟩, ?_⟩
    show PP.cellIdx R.cells _ = _
    rw [← hx']
    exact rsA_cellIdx hC hd _ (Classical.choose_spec (X.part.cell_nonempty _)) hmem
  have := Finset.card_le_card hsub
  have h3 := Finset.card_image_le (s := book.erase c0) (f := f)
  have h4 := Finset.card_erase_of_mem hc0
  have h5 : 0 < book.card := Finset.card_pos.2 ⟨c0, hc0⟩
  omega

theorem rsA_site_left (hC : PCoh X R) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B : PP.Iv) {book : Finset (Fin X.part.n)} (hb : X.part.IsBooking book)
    {c0 : Fin X.part.n} (hc0 : c0 ∈ book) {x0 : Fin L} (hx0 : x0 ∈ X.part.cell c0)
    (hxB : x0 ∈ clip L B) (i : Fin L) (hi : i ∈ X.part.phys book)
    (_hlt : (i.val : ℤ) < (PP.snap R.cells B).lo) :
    ((Finset.Icc (i.val : ℤ) ((PP.snap R.cells B).lo - 1)).image (PP.cellIdx R.cells)).card + 1
      ≤ book.card := by
  set l := (PP.snap R.cells B).lo with hl
  have hx0H := (rsA_cell_snap hC hd B c0 hx0 hxB hx0).1
  rw [← hl] at hx0H
  let f : Fin X.part.n → ℤ × ℤ := fun c =>
    PP.cellIdx R.cells ((Classical.choose (X.part.cell_nonempty c)).val : ℤ)
  have hsub : (Finset.Icc (i.val : ℤ) (l - 1)).image (PP.cellIdx R.cells) ⊆
      (book.erase c0).image f := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_Icc] at hy
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hy
    have hxL : x.toNat < L := by have := x0.isLt; have : (0 : ℤ) ≤ i.val := by positivity
                                 omega
    let x' : Fin L := ⟨x.toNat, hxL⟩
    have hx' : (x'.val : ℤ) = x := by
      show (x.toNat : ℤ) = x
      have : (0 : ℤ) ≤ i.val := by positivity
      omega
    have hmem : x' ∈ X.part.cell (X.part.cellOf x') := X.part.mem_cellOf x'
    have hne : X.part.cellOf x' ≠ c0 := by
      intro h
      rw [h] at hmem
      have := (rsA_cell_snap hC hd B c0 hx0 hxB hmem).1
      rw [← hl] at this
      omega
    have h1 : X.part.cellOf x' ≤ c0 := by
      by_contra hc
      have := X.part.cell_lt (not_le.1 hc) hx0 hmem
      have : (x0.val : ℤ) < x'.val := by exact_mod_cast this
      omega
    have h2 : X.part.cellOf i ≤ X.part.cellOf x' := by
      by_contra hc
      have := X.part.cell_lt (not_le.1 hc) hmem (X.part.mem_cellOf i)
      have : (x'.val : ℤ) < i.val := by exact_mod_cast this
      omega
    have hc1 : X.part.cellOf i ∈ book := (X.part.mem_phys).1 hi
    have hcb : X.part.cellOf x' ∈ book := hb.2 _ c0 _ hc1 hc0 h2 h1
    refine Finset.mem_image.2 ⟨X.part.cellOf x', Finset.mem_erase.2 ⟨hne, hcb⟩, ?_⟩
    show PP.cellIdx R.cells _ = _
    rw [← hx']
    exact rsA_cellIdx hC hd _ (Classical.choose_spec (X.part.cell_nonempty _)) hmem
  have := Finset.card_le_card hsub
  have h3 := Finset.card_image_le (s := book.erase c0) (f := f)
  have h4 := Finset.card_erase_of_mem hc0
  have h5 : 0 < book.card := Finset.card_pos.2 ⟨c0, hc0⟩
  omega

end Cells

/-- `snap` of a subinterval of a union of cells stays inside it. -/
theorem rsA_snap_sub {cells : List PP.Iv} {I J : PP.Iv} (hJ : PP.UnionOfCells cells J)
    (h : I.Sub J) : (PP.snap cells I).Sub J := by
  have hmem : ∀ c ∈ cells.filter (fun c => decide (c.Meets I)), c.Sub J := by
    intro c hc
    simp only [List.mem_filter, decide_eq_true_eq] at hc
    apply hJ c hc.1
    obtain ⟨hc1, hc2⟩ := hc.2
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, by omega⟩
  obtain ⟨-, h2⟩ := PP.foldl_min_spec (cells.filter (fun c => decide (c.Meets I))) I.lo
  obtain ⟨-, h4⟩ := PP.foldl_max_spec (cells.filter (fun c => decide (c.Meets I))) I.hi
  refine ⟨?_, ?_⟩
  · show J.lo ≤ PP.snapLo cells I
    unfold PP.snapLo
    rcases h2 with e | ⟨c, hc, e⟩
    · rw [e]; exact h.1
    · rw [e]; exact (hmem c hc).1
  · show PP.snapHi cells I ≤ J.hi
    unfold PP.snapHi
    rcases h4 with e | ⟨c, hc, e⟩
    · rw [e]; exact h.2
    · rw [e]; exact (hmem c hc).2

/-- The booking of a bare atom: at most two cells, consecutive when nonempty. -/
theorem rsA_bare_book {L : ℕ} (X : State L) (src : Fin L ⊕ Fin (L + 1))
    (hne : (X.part.meeting (bareSites src)).Nonempty) :
    (X.part.meeting (bareSites src)).card ≤ 2 ∧ X.part.IsBooking (X.part.meeting (bareSites src)) := by
  have hS : (bareSites src).card ≤ 2 := by
    cases src with
    | inl i => simp [bareSites]
    | inr k =>
      have h1 : (bareSites (L := L) (.inr k)).map ⟨Fin.val, Fin.val_injective⟩ ⊆
          Finset.Icc (k.val - 1) k.val := by
        intro y hy
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [mem_bareSites_inr] at hx
        rw [Finset.mem_Icc]
        omega
      have := Finset.card_le_card h1
      rw [Finset.card_map, Nat.card_Icc] at this
      omega
  have hSne : (bareSites src).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hc).2
    exact ⟨x, (Finset.mem_inter.1 hx).2⟩
  refine ⟨?_, ?_⟩
  · have : X.part.meeting (bareSites src) ⊆ (bareSites src).image X.part.cellOf := by
      intro c hc
      obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hc).2
      rw [Finset.mem_inter] at hx
      exact Finset.mem_image.2 ⟨x, hx.2, X.part.cellOf_eq hx.1⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans hS)
  · apply X.part.meeting_isBooking hSne
    cases src with
    | inl i =>
      intro x y z hx hy hxz hzy
      simp only [bareSites, Finset.mem_singleton] at hx hy ⊢
      subst hx; subst hy
      exact le_antisymm hzy hxz
    | inr k =>
      intro x y z hx hy hxz hzy
      rw [mem_bareSites_inr] at hx hy ⊢
      have := Fin.le_def.1 hxz
      have := Fin.le_def.1 hzy
      omega

section
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {par : PP.RegParams} (gate : GateRule L)
  {Y : GState L} {R : PP.Reg}

/-- A-1 (proved). Seeds are unions of cells: a seed interval is a `snap`. -/
theorem adm_seed_cells (hR : RInv par Y R) :
    ∀ s ∈ (oracle P gate Y R).seeds, PP.UnionOfCells R.cells s.iv := by
  intro s hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hs
  exact (PP.unionOfCells_snap R.cells (regInv_cells_disjoint hR.reg) _).1

/-- A-2 (proved). The guard of every interval is a union of cells: it is a `snap`. -/
theorem adm_guard_cells (hR : RInv par Y R) (B : PP.Iv) :
    PP.UnionOfCells R.cells ((oracle P gate Y R).guard B) :=
  (PP.unionOfCells_snap R.cells (regInv_cells_disjoint hR.reg) _).1

/-- A-3 (proved). The guard contains every cell meeting `B`. -/
theorem adm_guard_contains (hR : RInv par Y R) (B : PP.Iv) :
    (PP.snap R.cells B).Sub ((oracle P gate Y R).guard B) :=
  sub_trans (sub_hullS _ _) (PP.unionOfCells_snap R.cells (regInv_cells_disjoint hR.reg) _).2

/-- A-4. **The reach of the guard**, for every `B`: every cell of `S_B` is within `s·b + 1` cells
of a cell meeting `B`. -/
theorem adm_guard_reach (hS : Sched P par) (hI : InterWF P ω o (gpass P Y).inter)
    (hR : RInv par Y R) (B : PP.Iv) :
    ((oracle P gate Y R).guard B).Sub
      (PP.preimage R.cells B (PP.sCells * (cfg par Y.st.k).b + 1)) := by
  have hd := regInv_cells_disjoint hR.reg
  have hC : PCoh (gpass P Y).st R := ⟨hR.part.stored, hR.part.free⟩
  obtain ⟨hUN, hsN⟩ := PP.unionOfCells_preimage R.cells hd B (PP.sCells * (cfg par Y.st.k).b + 1)
  have hUN' := (PP.unionOfCells_snap R.cells hd B).1
  have hs3 : PP.sCells = 3 := rfl
  have hb1 : 0 < (cfg par Y.st.k).b := par.a_pos _
  set d := PP.sCells * (cfg par Y.st.k).b + 1 with hdd
  set N := PP.preimage R.cells B d with hN
  have hsite : ∀ i ∈ asgSites (gpass P Y) B, N.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ N.hi := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.1 hj).2
    have hbk : (gpass P Y).st.part.IsBooking ((gpass P Y).st.atom j).book ∧
        ((gpass P Y).st.atom j).book.card ≤ d ∧
        ∃ c0 ∈ ((gpass P Y).st.atom j).book, ∃ x0 ∈ (gpass P Y).st.part.cell c0,
          x0 ∈ clip L B := by
      unfold AsgAtom at hj1
      rcases hk : ((gpass P Y).st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
      · rw [hk] at hj1
        obtain ⟨c0, hc0, x0, hx0⟩ := hj1
        have hbare : ((gpass P Y).st.atom j).op = bareTerm ω o src ∧
            ((gpass P Y).st.atom j).book = (gpass P Y).st.part.meeting (bareSites src) :=
          hI.j0.bare j src hk
        have hbk := rsA_bare_book (gpass P Y).st src (hbare.2 ▸ ⟨c0, hc0⟩)
        rw [← hbare.2] at hbk
        refine ⟨hbk.2, ?_, c0, hc0, x0, (Finset.mem_inter.1 hx0).1, (Finset.mem_inter.1 hx0).2⟩
        have := hbk.1
        rw [hdd, hs3]
        omega
      · rw [hk] at hj1
        obtain ⟨c0, hc0, x0, hx0⟩ := hj1
        have h2 : (gpass P Y).st.part.IsBooking ((gpass P Y).st.atom j).book :=
          (hI.j2.pos j p x α I0 hk).2.2.1
        have h3 : ((gpass P Y).st.atom j).book.card ≤ P.s * p := hI.j3pos j p x α I0 hk
        have h4 : p < P.b (gpass P Y).st.k := hI.j4pos j p x α I0 hk
        rw [hS.s] at h3
        have h5 : P.b (gpass P Y).st.k = (cfg par Y.st.k).b := by
          show P.a ((gpass P Y).st.k + 1) = par.a (Y.st.k + 1)
          exact hS.a _
        rw [h5] at h4
        refine ⟨h2, ?_, c0, hc0, x0, (Finset.mem_inter.1 hx0).1, (Finset.mem_inter.1 hx0).2⟩
        rw [hdd, hs3]
        rw [hs3] at h3
        omega
      · exact absurd ⟨K, ρ, hk⟩ hj2
    obtain ⟨hb, hcard, c0, hc0, x0, hx0, hxB⟩ := hbk
    have hg : PP.GoodZ R.cells (PP.snap R.cells B).lo (PP.snap R.cells B).hi := hUN'
    have hlo := (PP.snap R.cells B).le
    constructor
    · by_contra hc
      have hc' : (i.val : ℤ) < PP.iterL R.cells d (PP.snap R.cells B).lo := not_le.1 hc
      have hi' : (i.val : ℤ) < (PP.snap R.cells B).lo :=
        lt_of_lt_of_le hc' (PP.iterL_le _ _ _)
      have := rsA_site_left hC hd B hb hc0 hx0 hxB i hij hi'
      exact rsA_left hd _ _ _ d hlo hg hc' (by omega)
    · by_contra hc
      have hc' : PP.iterR R.cells d (PP.snap R.cells B).hi < (i.val : ℤ) := not_le.1 hc
      have hi' : (PP.snap R.cells B).hi < (i.val : ℤ) :=
        lt_of_le_of_lt (PP.le_iterR _ _ _) hc'
      have := rsA_site_right hC hd B hb hc0 hx0 hxB i hij hi'
      exact rsA_right hd _ _ _ d hlo hg hc' (by omega)
  show (PP.snap R.cells (hullS (PP.snap R.cells B) (asgSites (gpass P Y) B))).Sub N
  apply rsA_snap_sub hUN
  unfold hullS
  split_ifs with hne
  · obtain ⟨h1, h2⟩ := hsN
    have hmin := hsite _ (Finset.min'_mem _ hne)
    have hmax := hsite _ (Finset.max'_mem _ hne)
    unfold ivOf
    simp only [hne, ↓reduceDIte]
    constructor
    · show N.lo ≤ min _ _
      exact le_min h1 hmin.1
    · show max _ _ ≤ N.hi
      exact max_le h2 hmax.2
  · exact hsN

/-- **The oracles of the rule are admissible** (proved from A-1 … A-4). -/
theorem rule_admissible (hS : Sched P par) (hI : InterWF P ω o (gpass P Y).inter)
    (hR : RInv par Y R) : (oracle P gate Y R).Admissible (cfg par Y.st.k) R where
  seed_cells := adm_seed_cells gate hR
  guard_cells := adm_guard_cells gate hR
  guard_contains := adm_guard_contains gate hR
  guard_reach := adm_guard_reach gate hS hI hR

/-- **The facts of the rule's register step** (proved). -/
theorem rule_facts (hS : Sched P par) (hI : InterWF P ω o (gpass P Y).inter)
    (hR : RInv par Y R) : StepFacts par Y.st.k (oracle P gate Y R) R :=
  stepFacts par Y.st.k _ R hR.reg (rule_admissible gate hS hI hR)

end

end PX.RS
