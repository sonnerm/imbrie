import imbrie.PKOutputs
import imbrie.PVTelescope

/-! # PX · cells, bookings, rebooking (spec `PX_spec.md` 1.4)

A *partition* of `Fin L` into consecutive nonempty intervals is given by its cut points
`0 = cut 0 < cut 1 < … < cut n = L`; cell `j : Fin n` is `[cut j, cut (j+1))`. Cells are indexed
left to right by `Fin n`, which is exactly the site type of `PV`'s cells-as-sites model.

A *booking* is a `Finset (Fin n)` of cell indices; it is *consecutive* (`IsBooking`) if it is
nonempty and order-convex (`PV.IsIval`). Its physical interval is `phys Σ = ⋃_{c ∈ Σ} cell c`.

*Rebooking* onto a partition `Q`: `rebook P Q Σ = {c' : Q.cell c' ∩ phys Σ ≠ ∅}`. When `P`
refines `Q` (every cell of `P` lies in a cell of `Q`, spec (S1)), the rebooked booking is
consecutive, has no more cells, and its physical interval contains the old one. -/

noncomputable section
open scoped Classical
open Finset

namespace PX

open ImbrieModel

/-- A partition of `Fin L` into `n` consecutive nonempty intervals, by its cut points. -/
structure Partition (L : ℕ) where
  n : ℕ
  cut : Fin (n + 1) → ℕ
  mono : StrictMono cut
  zero : cut 0 = 0
  last : cut (Fin.last n) = L

namespace Partition
variable {L : ℕ} (P : Partition L)

/-- Cell `j`: the sites `cut j ≤ i < cut (j+1)`. -/
def cell (j : Fin P.n) : Finset (Fin L) :=
  univ.filter fun i : Fin L => P.cut j.castSucc ≤ i.val ∧ i.val < P.cut j.succ

theorem mem_cell {j : Fin P.n} {i : Fin L} :
    i ∈ P.cell j ↔ P.cut j.castSucc ≤ i.val ∧ i.val < P.cut j.succ := by
  simp [cell]

private theorem cut_le (k : Fin (P.n + 1)) : P.cut k ≤ L := by
  have := P.mono.monotone (Fin.le_last k)
  rwa [P.last] at this

private theorem cut_castSucc_lt (j : Fin P.n) : P.cut j.castSucc < P.cut j.succ :=
  P.mono (Fin.castSucc_lt_succ)

theorem cell_nonempty (j : Fin P.n) : (P.cell j).Nonempty := by
  have h1 := P.cut_castSucc_lt j
  have h2 := P.cut_le j.succ
  exact ⟨⟨P.cut j.castSucc, by omega⟩, P.mem_cell.2 ⟨le_refl _, h1⟩⟩

theorem cell_interval (j : Fin P.n) : PKOutputs.IsInterval (P.cell j) := by
  intro x y z hx hy hxz hzy
  rw [mem_cell] at hx hy ⊢
  have : x.val ≤ z.val := hxz
  have : z.val ≤ y.val := hzy
  omega

/-- Cells are ordered: every site of an earlier cell is left of every site of a later one. -/
theorem cell_lt {j j' : Fin P.n} (h : j < j') {x y : Fin L} (hx : x ∈ P.cell j)
    (hy : y ∈ P.cell j') : x < y := by
  rw [mem_cell] at hx hy
  have : P.cut j.succ ≤ P.cut j'.castSucc := P.mono.monotone (by
    rw [Fin.le_def]; simp; omega)
  show x.val < y.val
  omega

theorem cell_disjoint {j j' : Fin P.n} (h : j ≠ j') : Disjoint (P.cell j) (P.cell j') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases lt_or_gt_of_ne h with h | h
  · exact lt_irrefl _ (P.cell_lt h hx hx')
  · exact lt_irrefl _ (P.cell_lt h hx' hx)

theorem exists_cell (i : Fin L) : ∃ j, i ∈ P.cell j := by
  set S : Finset (Fin (P.n + 1)) := univ.filter fun k => P.cut k ≤ i.val with hS
  have hne : S.Nonempty := ⟨0, by simp [hS, P.zero]⟩
  have hmem := S.max'_mem hne
  have hle : P.cut (S.max' hne) ≤ i.val := (Finset.mem_filter.1 hmem).2
  have hlast : S.max' hne ≠ Fin.last P.n := by
    intro h
    rw [h, P.last] at hle
    exact absurd i.isLt (by omega)
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hlast
  refine ⟨j, P.mem_cell.2 ⟨by rw [hj]; exact hle, ?_⟩⟩
  by_contra hcon
  have : j.succ ∈ S := by simp [hS]; omega
  have h2 := S.le_max' _ this
  rw [← hj] at h2
  exact absurd h2 (not_le.2 (Fin.castSucc_lt_succ))

/-- The cell containing site `i`. -/
def cellOf (i : Fin L) : Fin P.n := Classical.choose (P.exists_cell i)

theorem mem_cellOf (i : Fin L) : i ∈ P.cell (P.cellOf i) := Classical.choose_spec (P.exists_cell i)

theorem cellOf_eq {i : Fin L} {j : Fin P.n} (h : i ∈ P.cell j) : P.cellOf i = j := by
  by_contra hne
  exact (Finset.disjoint_left.1 (P.cell_disjoint hne)) (P.mem_cellOf i) h

/-! ### Bookings -/

/-- A booking: a nonempty order-convex set of cells. -/
def IsBooking (B : Finset (Fin P.n)) : Prop := B.Nonempty ∧ PV.IsIval B

/-- The physical interval `I(Σ)`. -/
def phys (B : Finset (Fin P.n)) : Finset (Fin L) := B.biUnion P.cell

theorem mem_phys {B : Finset (Fin P.n)} {i : Fin L} : i ∈ P.phys B ↔ P.cellOf i ∈ B := by
  unfold phys
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, hi⟩
    rwa [P.cellOf_eq hi]
  · intro h
    exact ⟨_, h, P.mem_cellOf i⟩

theorem cell_subset_phys {B : Finset (Fin P.n)} {c : Fin P.n} (h : c ∈ B) :
    P.cell c ⊆ P.phys B := subset_biUnion_of_mem P.cell h

theorem phys_mono {B₁ B₂ : Finset (Fin P.n)} (h : B₁ ⊆ B₂) : P.phys B₁ ⊆ P.phys B₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem phys_union (B₁ B₂ : Finset (Fin P.n)) : P.phys (B₁ ∪ B₂) = P.phys B₁ ∪ P.phys B₂ :=
  Finset.union_biUnion

theorem phys_singleton (c : Fin P.n) : P.phys {c} = P.cell c := by simp [phys]

theorem card_phys (B : Finset (Fin P.n)) : (P.phys B).card = ∑ c ∈ B, (P.cell c).card :=
  Finset.card_biUnion fun _ _ _ _ hxy => P.cell_disjoint hxy

/-- The physical interval of a booking is an interval. -/
theorem phys_interval {B : Finset (Fin P.n)} (h : P.IsBooking B) :
    PKOutputs.IsInterval (P.phys B) := by
  intro x y z hx hy hxz hzy
  rw [mem_phys] at hx hy ⊢
  have h1 : P.cellOf x ≤ P.cellOf z := by
    by_contra hc
    exact absurd (P.cell_lt (not_le.1 hc) (P.mem_cellOf z) (P.mem_cellOf x)) (not_lt.2 hxz)
  have h2 : P.cellOf z ≤ P.cellOf y := by
    by_contra hc
    exact absurd (P.cell_lt (not_le.1 hc) (P.mem_cellOf y) (P.mem_cellOf z)) (not_lt.2 hzy)
  exact h.2 _ _ _ hx hy h1 h2

theorem phys_nonempty {B : Finset (Fin P.n)} (h : B.Nonempty) : (P.phys B).Nonempty := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨x, hx⟩ := P.cell_nonempty c
  exact ⟨x, P.cell_subset_phys hc hx⟩

/-- Cells meeting a set of sites. -/
def meeting (S : Finset (Fin L)) : Finset (Fin P.n) := univ.filter fun c => (P.cell c ∩ S).Nonempty

theorem subset_phys_meeting (S : Finset (Fin L)) : S ⊆ P.phys (P.meeting S) := by
  intro i hi
  rw [mem_phys]
  exact Finset.mem_filter.2 ⟨mem_univ _, i, Finset.mem_inter.2 ⟨P.mem_cellOf i, hi⟩⟩

theorem meeting_isBooking {S : Finset (Fin L)} (hS : S.Nonempty) (hI : PKOutputs.IsInterval S) :
    P.IsBooking (P.meeting S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hS
    exact ⟨P.cellOf s, Finset.mem_filter.2 ⟨mem_univ _, s, Finset.mem_inter.2 ⟨P.mem_cellOf s, hs⟩⟩⟩
  · intro a b i ha hb hai hib
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hb).2
    rw [Finset.mem_inter] at hx hy
    rcases hai.eq_or_lt with h | h
    · rw [← h]; exact ha
    rcases hib.eq_or_lt with h' | h'
    · rw [h']; exact hb
    obtain ⟨z, hz⟩ := P.cell_nonempty i
    have h1 := P.cell_lt h hx.1 hz
    have h2 := P.cell_lt h' hz hy.1
    exact Finset.mem_filter.2 ⟨mem_univ _, z, Finset.mem_inter.2
      ⟨hz, hI x y z hx.2 hy.2 h1.le h2.le⟩⟩

/-! ### Coarsening and rebooking -/

/-- `P` refines `Q` (`Q` is coarser): every cell of `P` lies in a cell of `Q`. Spec (S1). -/
def Refines (P Q : Partition L) : Prop := ∀ c, ∃ c', P.cell c ⊆ Q.cell c'

theorem Refines.refl : P.Refines P := fun c => ⟨c, subset_rfl⟩

theorem Refines.trans {P Q R : Partition L} (h₁ : P.Refines Q) (h₂ : Q.Refines R) :
    P.Refines R := fun c => by
  obtain ⟨c', h⟩ := h₁ c
  obtain ⟨c'', h'⟩ := h₂ c'
  exact ⟨c'', h.trans h'⟩

/-- Rebooking onto `Q`: the cells of `Q` meeting `I(Σ)`. -/
def rebook (Q : Partition L) (B : Finset (Fin P.n)) : Finset (Fin Q.n) := Q.meeting (P.phys B)

private theorem mem_rebook_iff' {Q : Partition L} (hPQ : P.Refines Q) {B : Finset (Fin P.n)}
    {c' : Fin Q.n} : c' ∈ P.rebook Q B ↔ ∃ c ∈ B, P.cell c ⊆ Q.cell c' := by
  unfold rebook meeting
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, x, hx⟩
    rw [Finset.mem_inter] at hx
    have hx2 := hx.2
    rw [mem_phys] at hx2
    obtain ⟨c'', hc''⟩ := hPQ (P.cellOf x)
    have := Q.cellOf_eq (hc'' (P.mem_cellOf x))
    have h3 := Q.cellOf_eq hx.1
    refine ⟨P.cellOf x, hx2, ?_⟩
    rw [← h3, this]
    exact hc''
  · rintro ⟨c, hc, hsub⟩
    obtain ⟨x, hx⟩ := P.cell_nonempty c
    exact ⟨mem_univ _, x, Finset.mem_inter.2 ⟨hsub hx, P.cell_subset_phys hc hx⟩⟩

/-- Spec 1.4: the rebooked booking is consecutive. -/
theorem rebook_isBooking {Q : Partition L} {B : Finset (Fin P.n)} (h : P.IsBooking B) :
    Q.IsBooking (P.rebook Q B) :=
  Q.meeting_isBooking (P.phys_nonempty h.1) (P.phys_interval h)

/-- Spec 1.4: rebooking onto a coarser partition does not increase the number of cells. -/
theorem card_rebook_le {Q : Partition L} (hPQ : P.Refines Q) (B : Finset (Fin P.n)) :
    (P.rebook Q B).card ≤ B.card := by
  let f : Fin P.n → Fin Q.n := fun c => Q.cellOf (P.cell_nonempty c).choose
  have hsub : P.rebook Q B ⊆ B.image f := by
    intro c' hc'
    obtain ⟨c, hc, hsub⟩ := (P.mem_rebook_iff' hPQ).1 hc'
    exact Finset.mem_image.2 ⟨c, hc, Q.cellOf_eq (hsub (P.cell_nonempty c).choose_spec)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Spec 1.4: the rebooked physical interval contains the old one. -/
theorem phys_subset_rebook (Q : Partition L) (B : Finset (Fin P.n)) :
    P.phys B ⊆ Q.phys (P.rebook Q B) := Q.subset_phys_meeting _

/-- Under refinement, the rebooked physical interval is the union of the coarse cells meeting the
old one; a coarse cell meets `I(Σ)` iff it contains a fine cell of `Σ`. -/
theorem mem_rebook_iff {Q : Partition L} (hPQ : P.Refines Q) {B : Finset (Fin P.n)}
    {c' : Fin Q.n} : c' ∈ P.rebook Q B ↔ ∃ c ∈ B, P.cell c ⊆ Q.cell c' :=
  P.mem_rebook_iff' hPQ

theorem rebook_mono (Q : Partition L) {B₁ B₂ : Finset (Fin P.n)} (h : B₁ ⊆ B₂) :
    P.rebook Q B₁ ⊆ P.rebook Q B₂ := by
  intro c' hc'
  obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hc'
  rw [Finset.mem_inter] at hx
  exact Finset.mem_filter.2 ⟨mem_univ _, x, Finset.mem_inter.2 ⟨hx.1, P.phys_mono h hx.2⟩⟩

theorem rebook_self {B : Finset (Fin P.n)} : P.rebook P B = B := by
  ext c'
  rw [P.mem_rebook_iff (Refines.refl P)]
  constructor
  · rintro ⟨c, hc, hsub⟩
    obtain ⟨x, hx⟩ := P.cell_nonempty c
    rwa [← P.cellOf_eq (hsub hx), P.cellOf_eq hx]
  · intro h
    exact ⟨c', h, subset_rfl⟩

/-- A booking whose physical interval lies in one coarse cell is rebooked on that cell alone. -/
theorem rebook_eq_singleton {Q : Partition L} {B : Finset (Fin P.n)} (h : B.Nonempty)
    {c' : Fin Q.n} (hc : P.phys B ⊆ Q.cell c') : P.rebook Q B = {c'} := by
  ext c''
  rw [Finset.mem_singleton]
  constructor
  · intro hc''
    obtain ⟨-, x, hx⟩ := Finset.mem_filter.1 hc''
    rw [Finset.mem_inter] at hx
    rw [← Q.cellOf_eq hx.1, Q.cellOf_eq (hc hx.2)]
  · rintro rfl
    obtain ⟨x, hx⟩ := P.phys_nonempty h
    exact Finset.mem_filter.2 ⟨mem_univ _, x, Finset.mem_inter.2 ⟨hc hx, hx⟩⟩

/-! ### The singleton partition, and the parts list of `StageOutputs` -/

/-- Every site its own cell (spec 2.4). -/
def single (L : ℕ) : Partition L where
  n := L
  cut := fun j => j.val
  mono := fun _ _ h => h
  zero := rfl
  last := by simp

theorem single_cell (j : Fin (single L).n) : (single L).cell j = {(j : Fin L)} := by
  ext i
  rw [mem_cell]
  have h : i ∈ ({j} : Finset (Fin L)) ↔ i = j := Finset.mem_singleton
  rw [h]
  have e : ∀ a b : Fin L, a.val = b.val → a = b := fun a b h => Fin.ext h
  show _ ≤ i.val ∧ i.val < j.val + 1 ↔ i = (j : Fin L)
  constructor
  · rintro ⟨h1, h2⟩
    have hc : (single L).cut j.castSucc = j.val := rfl
    exact e i (j : Fin L) (by omega)
  · intro h1
    have : i.val = j.val := by rw [h1]
    exact ⟨by show j.val ≤ i.val; omega, by omega⟩

/-- The parts list `(cell, gate)` in the format of `PMLimit.StageOutputs`. -/
def parts (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ) : List (BHComponents.Component L) :=
  List.ofFn fun j => (P.cell j, g j)

theorem parts_interval (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ) :
    ∀ x ∈ P.parts g, PKOutputs.IsInterval x.1 := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  exact P.cell_interval j

theorem parts_pairwise (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ) :
    (P.parts g).Pairwise fun x y => Disjoint x.1 y.1 := by
  unfold parts
  rw [List.pairwise_ofFn]
  intro i j hij
  exact P.cell_disjoint hij.ne

theorem parts_cover (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ) :
    ∀ i : Fin L, ∃ x ∈ P.parts g, i ∈ x.1 := fun i =>
  ⟨(P.cell (P.cellOf i), g (P.cellOf i)), List.mem_ofFn.2 ⟨_, rfl⟩, P.mem_cellOf i⟩

theorem parts_nonempty (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ) :
    ∀ x ∈ P.parts g, x.1.Nonempty := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  exact P.cell_nonempty j

theorem parts_supported (g : Fin P.n → Matrix.unitaryGroup (MBL.Config L) ℂ)
    (h : ∀ j, MFI.SupportedOn (P.cell j) (g j).val) : BHComponents.Supported (P.parts g) := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  exact h j

end Partition

end PX
