import imbrie.QFEgLd

/-! # QFEgBare · persistence of a bare field atom along the provider run copy (task T6-bare)

* §1 `bare_persist` [Lean]: if the start state has a bare atom of source `src`, and at every clock below `N`
  no atom of that source is assigned to a birth of the clock (state after the pass), then the state at clock `N`
  has a bare atom of source `src`.
* §2 `Useq`, `book_invariant`, `hun_of_disjoint`, `disjoint_of_bare` [Lean]: the booking of a bare atom of source
  `src` covers `Useq k` (`{s}` at the start, then the union of the cells of the new partition meeting the old
  cover); `hun` of `bare_persist` holds iff `Useq k` misses the clip of every birth of clock `k`.
* §3 `Useq_single` [Lean]: if `s` lies in the guard `S` of no birth of a clock `< N`, `Useq N = {s}`.
* §4 `BookAvoid`, `bare_row_iff_avoid` [Lean]: at a row, the bare atom of `s'` is present at the row's clock iff
  `BookAvoid`; `bare_rowC_free`: from `hfree` and the guard hypothesis `hS` (new); `hat_bare_of_avoid`: the shape
  of `hat` of `QFEgAuditR4.frozenGR_free`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFEgBare

section Persist
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun QUO2aRun QUO2a PX.FC

variable {L : ℕ}

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- **A strong step keeps a bare atom that no birth of the step is assigned**: it is unassigned, hence only
rebooked (same kind). -/
theorem bare_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {src : Fin L ⊕ Fin (L + 1)} (j : Z.st.aIdx)
    (hk : (Z.st.atom j).kind = .bare src) (hun : ∀ τ : TIx L bs, ¬ AsgAtom Z (tB τ) j) :
    ∃ j', ((outR (stepDataT P Z R' bs t) cn).st.atom j').kind = .bare src := by
  have hna : (stepDataT P Z R' bs t).asgA j = none := by
    show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none
    have hex : ¬ ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := by
      rintro ⟨τ, hτ⟩
      exact hun τ hτ
    simp only [hex, ↓reduceDIte]
  exact ⟨.inl ⟨j, hna⟩, hk⟩

end Step

theorem bare_persist (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode)
    (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (src : Fin L ⊕ Fin (L + 1)) (N : ℕ)
    (h0 : ∃ j, ((QUO2aRun.wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).kind = .bare src)
    (hun : ∀ k < N, ∀ j : (FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)).st.aIdx,
      ((FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)).st.atom j).kind = .bare src →
        ∀ τ : TIx L (I1OpRun.birthsAt H k),
          ¬ AsgAtom (FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)) (tB τ) j) :
    ∃ j, ((QUO2aRun.wRunR par W R cn ω o Y0 F0 H N).Y.st.atom j).kind = .bare src := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    obtain ⟨j, hj⟩ := ih fun k hk => hun k (Nat.lt_succ_of_lt hk)
    have hp : ((FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H N)).st.atom (.inl j)).kind =
        .bare src := hj
    rw [wRunR_succ]
    exact bare_outR W.P _ _ _ _ _ (.inl j) hp (hun N (Nat.lt_succ_self N) (.inl j) hp)

end Persist

/-! ## 2. The booking of a bare atom: the saturation sequence `Useq` -/

section Book
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun QUO2aRun QUO2a PX.FC

variable {L : ℕ}

/-- The union of the cells of `Pt` that meet `U`. -/
def sat (Pt : PX.Partition L) (U : Finset (Fin L)) : Finset (Fin L) := Pt.phys (Pt.meeting U)

/-- **The sites covered by the booking of a bare atom**: `U0` at the start, then at each clock the union of
the cells of the new partition that meet the old set (`PX.Atom.rebook`). -/
def Useq (run : ℕ → WSt L) (U0 : Finset (Fin L)) : ℕ → Finset (Fin L)
  | 0 => U0
  | N + 1 => sat (run (N + 1)).Y.st.part (Useq run U0 N)

theorem phys_book_eq (Pt : PX.Partition L) (B : Finset (Fin Pt.n)) (U : Finset (Fin L))
    (h : Pt.phys B = U) {c : Finset (Fin L)} :
    (∃ k ∈ B, (Pt.cell k ∩ c).Nonempty) ↔ (U ∩ c).Nonempty := by
  subst h
  constructor
  · rintro ⟨k, hk, i, hi⟩
    rw [Finset.mem_inter] at hi
    refine ⟨i, Finset.mem_inter.2 ⟨?_, hi.2⟩⟩
    rw [PX.Partition.mem_phys, Pt.cellOf_eq hi.1]
    exact hk
  · rintro ⟨i, hi⟩
    rw [Finset.mem_inter, PX.Partition.mem_phys] at hi
    exact ⟨_, hi.1, i, Finset.mem_inter.2 ⟨PX.Partition.mem_cellOf _ _, hi.2⟩⟩

/-- **A strong step: the booking of a surviving bare atom covers the saturation of the old cover.** -/
theorem outR_book {Z : GState L} (P : PX.Params) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {src : Fin L ⊕ Fin (L + 1)}
    (j' : (outR (stepDataT P Z R' bs t) cn).st.aIdx)
    (hk : ((outR (stepDataT P Z R' bs t) cn).st.atom j').kind = .bare src) :
    ∃ j : Z.st.aIdx, (Z.st.atom j).kind = .bare src ∧
      (outR (stepDataT P Z R' bs t) cn).st.part.phys ((outR (stepDataT P Z R' bs t) cn).st.atom j').book =
        sat (outR (stepDataT P Z R' bs t) cn).st.part (Z.st.part.phys (Z.st.atom j).book) := by
  rcases j' with j | τ
  · exact ⟨j.1, hk, rfl⟩
  · exact absurd ((QFEgLd.outAtom_inr_kind (stepDataT P Z R' bs t) cn τ).symm.trans hk)
      (by intro h'; cases h')

/-- **The invariant**: at every clock every bare atom of source `src` has a booking covering `Useq`. -/
theorem book_invariant (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (src : Fin L ⊕ Fin (L + 1)) (U0 : Finset (Fin L))
    (h0 : ∀ j, ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).kind = .bare src →
      (wRunR par W R cn ω o Y0 F0 H 0).Y.st.part.phys ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).book = U0)
    (N : ℕ) :
    ∀ j, ((wRunR par W R cn ω o Y0 F0 H N).Y.st.atom j).kind = .bare src →
      (wRunR par W R cn ω o Y0 F0 H N).Y.st.part.phys ((wRunR par W R cn ω o Y0 F0 H N).Y.st.atom j).book =
        Useq (wRunR par W R cn ω o Y0 F0 H) U0 N := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    intro j' hk
    obtain ⟨j, hjk, hj⟩ := outR_book (Z := FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)) W.P
      (cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H N).Y.st.k)
        (wRunR par W R cn ω o Y0 F0 H N).F (birthsAt H N)))
      (birthsAt H N)
      (fun i => R N ((birthsAt H N).get i) (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)))
      (fun τ => cn N ((birthsAt H N).get τ.1)) j' hk
    have hU : (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)).st.part.phys
        ((FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)).st.atom j).book =
        Useq (wRunR par W R cn ω o Y0 F0 H) U0 N := by
      rcases j with j0 | i
      · exact ih j0 hjk
      · exact absurd hjk (by intro h'; cases h')
    refine hj.trans ?_
    show _ = sat _ (Useq (wRunR par W R cn ω o Y0 F0 H) U0 N)
    rw [hU]
    rfl


/-- **`hun` from the disjointness of the cover**: if at every clock `k < N` the set `Useq k` misses the clip of
every birth of the clock, no bare atom of source `src` is assigned to a birth. -/
theorem hun_of_disjoint (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (src : Fin L ⊕ Fin (L + 1)) (U0 : Finset (Fin L)) (N : ℕ)
    (h0 : ∀ j, ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).kind = .bare src →
      (wRunR par W R cn ω o Y0 F0 H 0).Y.st.part.phys ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).book = U0)
    (hU : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      Disjoint (Useq (wRunR par W R cn ω o Y0 F0 H) U0 k) (clip L (tB τ))) :
    ∀ k < N, ∀ j : (FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)).st.aIdx,
      ((FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)).st.atom j).kind = .bare src →
        ∀ τ : TIx L (I1OpRun.birthsAt H k),
          ¬ AsgAtom (FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H k)) (tB τ) j := by
  intro k hk j hj τ hA
  rcases j with j0 | i
  · have hb := book_invariant par W R cn ω o Y0 F0 H src U0 h0 k j0 hj
    simp only [AsgAtom, hj] at hA
    have hA' : (Useq (wRunR par W R cn ω o Y0 F0 H) U0 k ∩ clip L (tB τ)).Nonempty :=
      (phys_book_eq _ _ _ hb).1 hA
    exact (Finset.not_disjoint_iff_nonempty_inter.2 hA') (hU k hk τ)
  · exact absurd hj (by intro h'; cases h')

end Book


/-! ## 2b. The converse: a bare atom at clock `N` forces the disjointness below `N` -/

section Conv
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun QUO2aRun QUO2a PX.FC

variable {L : ℕ}

/-- A bare atom of the output of a strong step comes from an atom of the intermediate state that no birth of
the step is assigned. -/
theorem outR_unassigned {Z : GState L} (P : PX.Params) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {src : Fin L ⊕ Fin (L + 1)}
    (j' : (outR (stepDataT P Z R' bs t) cn).st.aIdx)
    (hk : ((outR (stepDataT P Z R' bs t) cn).st.atom j').kind = .bare src) :
    ∃ j : Z.st.aIdx, (Z.st.atom j).kind = .bare src ∧ ∀ τ : TIx L bs, ¬ AsgAtom Z (tB τ) j := by
  rcases j' with ⟨j, hna⟩ | τ
  · refine ⟨j, hk, fun τ hτ => ?_⟩
    have hex : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := ⟨τ, hτ⟩
    have hna' : (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none :=
      hna
    simp [hex] at hna'
  · exact absurd ((QFEgLd.outAtom_inr_kind (stepDataT P Z R' bs t) cn τ).symm.trans hk)
      (by intro h'; cases h')

/-- **The converse of `hun_of_disjoint`**: if a bare atom of source `src` is present at clock `N`, then at
every clock `k < N` the cover `Useq k` misses the clip of every birth of the clock. -/
theorem disjoint_of_bare (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (src : Fin L ⊕ Fin (L + 1)) (U0 : Finset (Fin L))
    (h0 : ∀ j, ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).kind = .bare src →
      (wRunR par W R cn ω o Y0 F0 H 0).Y.st.part.phys ((wRunR par W R cn ω o Y0 F0 H 0).Y.st.atom j).book = U0)
    (N : ℕ) (hb : ∃ j, ((wRunR par W R cn ω o Y0 F0 H N).Y.st.atom j).kind = .bare src) :
    ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      Disjoint (Useq (wRunR par W R cn ω o Y0 F0 H) U0 k) (clip L (tB τ)) := by
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    obtain ⟨j', hk'⟩ := hb
    obtain ⟨j, hjk, hna⟩ := outR_unassigned (Z := FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)) W.P
      (cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H N).Y.st.k)
        (wRunR par W R cn ω o Y0 F0 H N).F (birthsAt H N)))
      (birthsAt H N)
      (fun i => R N ((birthsAt H N).get i) (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H N)))
      (fun τ => cn N ((birthsAt H N).get τ.1)) j' hk'
    rcases j with j0 | i
    · have hbN : ∃ j, ((wRunR par W R cn ω o Y0 F0 H N).Y.st.atom j).kind = .bare src := ⟨j0, hjk⟩
      have hbk := book_invariant par W R cn ω o Y0 F0 H src U0 h0 N j0 hjk
      intro k hk τ
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk1 | rfl
      · exact ih hbN k hk1 τ
      · rw [Finset.disjoint_iff_ne] at *
        by_contra hne
        have hne' : ¬ Disjoint (Useq (wRunR par W R cn ω o Y0 F0 H) U0 k) (clip L (tB τ)) := by
          rw [Finset.disjoint_iff_ne]; exact hne
        rw [Finset.not_disjoint_iff_nonempty_inter] at hne'
        refine hna τ ?_
        simp only [AsgAtom, hjk]
        exact (phys_book_eq _ _ _ hbk).2 hne'
    · exact absurd hjk (by intro h'; cases h')

end Conv

/-! ## 3. Sites in no guard: the cover stays `{s}` -/

section Free
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun QUO2aRun QUO2a PX.FC

variable {L : ℕ}

theorem sat_single_of_cell (Pt : PX.Partition L) (s : Fin L) (hf : Pt.cell (Pt.cellOf s) = {s}) :
    sat Pt {s} = {s} := by
  ext i
  unfold sat
  rw [PX.Partition.mem_phys]
  unfold PX.Partition.meeting
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, x, hx⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    obtain ⟨hx1, hx2⟩ := hx
    subst hx2
    have h1 : Pt.cellOf x = Pt.cellOf i := Pt.cellOf_eq hx1
    have h2 : i ∈ Pt.cell (Pt.cellOf x) := by rw [h1]; exact Pt.mem_cellOf i
    rw [hf, Finset.mem_singleton] at h2
    exact h2
  · intro hi
    subst hi
    exact ⟨Finset.mem_univ _, i, Finset.mem_inter.2 ⟨Pt.mem_cellOf i, Finset.mem_singleton_self i⟩⟩

theorem sat_single_partOf (cells : List PP.Iv) (s : Fin L) (hs : ∀ d ∈ cells, s ∉ clip L d) :
    sat (partOf L cells) {s} = {s} :=
  sat_single_of_cell _ s (partOf_free L cells s hs)

theorem sat_single_single (s : Fin L) : sat (PX.Partition.single L) {s} = {s} := by
  apply sat_single_of_cell
  have h1 := (PX.Partition.single L).mem_cellOf s
  rw [PX.Partition.single_cell] at h1
  have h2 : s = (((PX.Partition.single L).cellOf s : Fin (PX.Partition.single L).n) : Fin L) :=
    Finset.mem_singleton.1 h1
  rw [PX.Partition.single_cell]
  exact congrArg (fun x => ({x} : Finset (Fin L))) h2.symm

theorem commitBs_cells (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ (F : PP.Reg), ∀ d ∈ (commitBs c F bs).cells, d ∈ F.cells ∨ ∃ q ∈ bs, d = q.2.2 := by
  induction bs with
  | nil => intro F d hd; exact Or.inl hd
  | cons q bs ih =>
    intro F d hd
    have hd' := ih (F.commitOne c q.1 q.2.1 q.2.2) d hd
    rcases hd' with h | ⟨q', hq', rfl⟩
    · have h2 : d ∈ (F.cells.filter (fun d' => !decide (d'.Sub q.2.2)) ++ [q.2.2]) := h
      rw [List.mem_append, List.mem_filter, List.mem_singleton] at h2
      rcases h2 with ⟨h3, -⟩ | h3
      · exact Or.inl h3
      · exact Or.inr ⟨q, List.mem_cons_self .., h3⟩
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', rfl⟩

theorem cells_inv (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (hF0 : F0.cells = []) (N : ℕ) :
    ∀ d ∈ (wRunR par W R cn ω o Y0 F0 H N).F.cells, ∃ b ∈ H, b.k < N ∧ d = b.S := by
  induction N with
  | zero =>
    intro d hd
    have hd' : d ∈ F0.cells := hd
    rw [hF0] at hd'
    exact absurd hd' (List.not_mem_nil)
  | succ N ih =>
    intro d hd
    have hd' : d ∈ (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H N).Y.st.k)
        (wRunR par W R cn ω o Y0 F0 H N).F (birthsAt H N)).cells := hd
    rcases commitBs_cells _ _ _ d hd' with h | ⟨q, hq, rfl⟩
    · obtain ⟨b, hb, hk, rfl⟩ := ih d h
      exact ⟨b, hb, Nat.lt_succ_of_lt hk, rfl⟩
    · unfold birthsAt at hq
      rw [List.mem_map] at hq
      obtain ⟨β, hβ, rfl⟩ := hq
      rw [List.mem_filter] at hβ
      have hk : β.k = N := by simpa using hβ.2
      exact ⟨β, hβ.1, by omega, rfl⟩

theorem part_eq (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (N : ℕ) : (wRunR par W R cn ω o Y0 F0 H (N + 1)).Y.st.part =
      partOf L (wRunR par W R cn ω o Y0 F0 H (N + 1)).F.cells := rfl

/-- **Sites in no guard**: if `s` lies in the guard `S` of no birth of a clock `< N`, the cover is `{s}` at
clock `N` (the partition never merges the cell of `s`). -/
theorem Useq_single (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L)
    (cn : QUO2aRun.TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (hF0 : F0.cells = []) (s : Fin L) (N : ℕ)
    (hS : ∀ b ∈ H, b.k < N → s ∉ clip L b.S) :
    Useq (wRunR par W R cn ω o Y0 F0 H) {s} N = {s} := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have h1 := ih fun b hb hk => hS b hb (Nat.lt_succ_of_lt hk)
    show sat (wRunR par W R cn ω o Y0 F0 H (N + 1)).Y.st.part
      (Useq (wRunR par W R cn ω o Y0 F0 H) {s} N) = {s}
    rw [h1, part_eq]
    refine sat_single_partOf _ s fun d hd => ?_
    obtain ⟨b, hb, hk, rfl⟩ := cells_inv par W R cn ω o Y0 F0 H hF0 (N + 1) d hd
    exact hS b hb hk

/-- A birth of the list of clock `k` is a birth `(C, B, S)` of a record of the history of that clock. -/
theorem mem_birthsAt {H : I1Hist.Hist} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ birthsAt H k) :
    ∃ b ∈ H, b.k = k ∧ q.2.1 = b.B := by
  unfold birthsAt at hq
  rw [List.mem_map] at hq
  obtain ⟨β, hβ, rfl⟩ := hq
  rw [List.mem_filter] at hβ
  exact ⟨β, hβ.1, by simpa using hβ.2, rfl⟩

end Free


/-! ## 4. At a row -/

section Row
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPRun QRM12N QPBXTCCert QFEgNeed
open QPFRowRad QPGeoFz QPBXTCCertP QPT2Cat QUBxRowsDR

/-- **`BookAvoid` (the named open input, in its sharpest form).** Along the provider run copy `runG` at the
sample `z`, the set of sites covered by the booking of the bare atom of the site `s'` (`Useq`: `{s'}` at the
start, at each clock the union of the cells of the new partition that meet the old set) misses the clip of
every birth of every clock below the row's clock. (The partitions are those of the register, `part_eq`; the
register's update `commitBs` reads neither `R`, `cn` nor `z`, so this is a statement about the history. That
last remark is not proved here.) -/
def BookAvoid (ρ : FormalRow) (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (s' : Fin ρ.L) : Prop :=
  ∀ k < ρ.clock, ∀ τ : TIx ρ.L (birthsAt ρ.hist k),
    Disjoint (Useq (runG ρ R cn z) {s'} k) (clip ρ.L (tB τ))

/-- **(a) + start (generic row).** A bare atom of the site `s'` exists in the run copy at the row's clock if
`BookAvoid` holds. -/
theorem bare_row_of_avoid (ρ : FormalRow) (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (s' : Fin ρ.L)
    (hav : BookAvoid ρ R cn z s') :
    ∃ j0 : (runG ρ R cn z ρ.clock).Y.st.aIdx,
      ((runG ρ R cn z ρ.clock).Y.st.atom j0).kind = .bare (.inl s') := by
  have h0b : ∀ j, ((wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.atom
      j).kind = .bare (.inl s') →
      (wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.part.phys
        ((wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.atom j).book
        = {s'} := by
    rintro (b | i) hk
    · have hk' : AtomKind.bare b = AtomKind.bare (.inl s') := hk
      injection hk' with hb
      subst hb
      exact sat_single_single s'
    · exact absurd hk (by intro h'; cases h')
  exact bare_persist ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist (.inl s') ρ.clock
    ⟨.inl (.inl s'), rfl⟩
    (hun_of_disjoint ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist (.inl s') {s'}
      ρ.clock h0b hav)

theorem start_book_row (ρ : FormalRow) (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (s' : Fin ρ.L) :
    ∀ j, ((wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.atom
      j).kind = .bare (.inl s') →
      (wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.part.phys
        ((wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist 0).Y.st.atom j).book
        = {s'} := by
  rintro (b | i) hk
  · have hk' : AtomKind.bare b = AtomKind.bare (.inl s') := hk
    injection hk' with hb
    subst hb
    exact sat_single_single s'
  · exact absurd hk (by intro h'; cases h')

/-- **`BookAvoid` is exactly the first conjunct of `hat`**: the bare atom of `s'` is present at the row's clock
iff `BookAvoid`. -/
theorem bare_row_iff_avoid (ρ : FormalRow) (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ) (s' : Fin ρ.L) :
    (∃ j0 : (runG ρ R cn z ρ.clock).Y.st.aIdx,
      ((runG ρ R cn z ρ.clock).Y.st.atom j0).kind = .bare (.inl s')) ↔ BookAvoid ρ R cn z s' :=
  ⟨fun hb => disjoint_of_bare ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist (.inl s')
      {s'} (start_book_row ρ R cn z s') ρ.clock hb,
   bare_row_of_avoid ρ R cn z s'⟩

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **(b), reduced**: at geo's row `rowC`, any provider, table modes and sample, the bare field atom of a site
`s` is present at the row's clock if `BookAvoid` holds. -/
theorem bare_rowC_of_avoid {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow) (s : ℤ) (hlt : s.toNat < L)
    (R : Prov L) (cn : TabMode) (z : crd (QuC e) → ℝ)
    (hav : BookAvoid (rowC T F γ sp L e c h) R cn z ⟨s.toNat, hlt⟩) :
    ∃ j0 : (runG (rowC T F γ sp L e c h) R cn z (rowC T F γ sp L e c h).clock).Y.st.aIdx,
      ((runG (rowC T F γ sp L e c h) R cn z (rowC T F γ sp L e c h).clock).Y.st.atom j0).kind =
        .bare (.inl ⟨s.toNat, hlt⟩) :=
  bare_row_of_avoid (rowC T F γ sp L e c h) R cn z ⟨s.toNat, hlt⟩ hav

/-- **(b) with the guard hypothesis.** If the free site `s` lies in the quantum interval of no birth of the
past (`hfree`, the hypothesis of `FreeOwn`) AND in the guard `S` of no birth of the past (`hS`, new), the
bare atom of `s` is present at the row's clock, for any provider, table modes and sample. -/
theorem bare_rowC_free {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow) (s : ℤ) (h0s : 0 ≤ s)
    (hlt : s.toNat < L) (R : Prov L) (cn : TabMode) (z : crd (QuC e) → ℝ)
    (hfree : ∀ b ∈ c.hist, b.k < h.t → ¬ InQ b s)
    (hS : ∀ b ∈ c.hist, b.k < h.t → ¬ (b.S.lo ≤ s ∧ s ≤ b.S.hi)) :
    ∃ j0 : (runG (rowC T F γ sp L e c h) R cn z (rowC T F γ sp L e c h).clock).Y.st.aIdx,
      ((runG (rowC T F γ sp L e c h) R cn z (rowC T F γ sp L e c h).clock).Y.st.atom j0).kind =
        .bare (.inl ⟨s.toNat, hlt⟩) := by
  refine bare_rowC_of_avoid T F γ sp e c h s hlt R cn z ?_
  intro k hk τ
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg h0s
  have hU : Useq (runG (rowC T F γ sp L e c h) R cn z) {(⟨s.toNat, hlt⟩ : Fin L)} k =
      {(⟨s.toNat, hlt⟩ : Fin L)} := by
    refine Useq_single _ _ R cn _ _ _ _ _ rfl _ k fun b hb hbk hmem => ?_
    rw [mem_clip] at hmem
    refine hS b hb (lt_trans (by exact hbk) hk) ?_
    rw [← hsz]
    exact hmem
  rw [hU, Finset.disjoint_singleton_left, mem_clip]
  obtain ⟨b, hb, hbk, hBq⟩ := mem_birthsAt (List.get_mem _ τ.1)
  have hB : tB τ = b.B := hBq
  rw [hB]
  intro hmem
  refine hfree b hb (by rw [hbk]; exact hk) ?_
  show b.B.lo ≤ s ∧ s ≤ b.B.hi
  rw [← hsz]
  exact hmem

/-- **Consumer check**: the first conjunct of `hat` of `QFEgAuditR4.frozenGR_free`, at the all-frozen base
run, from `BookAvoid` at the provider `frzProv (baseFr ..)` and the table modes of the route. -/
theorem hat_bare_of_avoid {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow) (s : ℤ) (hlt : s.toNat < L)
    (x : crd (QuC e) → ℝ)
    (hav : BookAvoid (rowC T F γ sp L e c h) (frzProv (baseFr (QRRA.routeAC (rowC T F γ sp L e c h)) x))
      (QRRA.routeAC (rowC T F γ sp L e c h)).cn x ⟨s.toNat, hlt⟩) :
    ∃ j0 : (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x).Y.st.aIdx,
      ((stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x).Y.st.atom j0).kind = .bare (.inl ⟨s.toNat, hlt⟩) :=
  bare_rowC_of_avoid T F γ sp e c h s hlt _ _ x hav

end Row

end QFEgBare
