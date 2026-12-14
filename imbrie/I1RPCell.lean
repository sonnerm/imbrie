import imbrie.I1RLStepAux
import imbrie.I1QNat

/-! # I1RPCell · cells of two partitions that agree inside `K′`; shell indices over a sub-type of atoms
(stage P-2, tools)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

The weak pass reads cells in three ways that are **not** sets of sites (`I1RP_log.md` P-1 rows 3, 7): the number
of cells of a booking (crowding, the paid grade), the cell **indices** `lo Σ_g`, `hi Σ_g` of the principal's ends,
and the **depth** of a shell, a difference of cell indices. Two partitions with the same cells inside `K′`
(`I1RLDefs.CellsAgree`) number their cells differently, so these are compared here:

* `card_eq`: two bookings with the same sites inside `K′` have the same number of cells;
* `offset_eq`: **differences of cell indices agree** between two sites `s ≤ t` when every cell met on the way lies
  in `K′` (one step at a time: `cellOf_succ`);
* `cellOf_min'`, `cellOf_max'`: the end cells of a booking are the cells of the end sites of its sites;
* `inter_nonempty_iff`, `phys_biUnion`, `phys_foldr`: intersections and unions of bookings as sites.

And a tool for shell indices: `liftSub` identifies the shell indices all of whose connectors satisfy `p` with the
shell indices over the sub-type `{j // p j}` (used with `p = "the atom lies in K′"`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPCell

open PX I1RLStepAux I1QNat

variable {L : ℕ}

/-! ## One partition -/

section One
variable (P : Partition L)

theorem cellOf_mono {s t : Fin L} (h : s ≤ t) : P.cellOf s ≤ P.cellOf t := by
  by_contra hc
  exact absurd (P.cell_lt (not_le.1 hc) (P.mem_cellOf t) (P.mem_cellOf s)) (not_lt.2 h)

theorem mem_iff_cell_sub (B : Finset (Fin P.n)) (c : Fin P.n) : c ∈ B ↔ P.cell c ⊆ P.phys B := by
  constructor
  · exact fun h => P.cell_subset_phys h
  · intro h
    obtain ⟨x, hx⟩ := P.cell_nonempty c
    have hx' := P.mem_phys.1 (h hx)
    rwa [P.cellOf_eq hx] at hx'

theorem cell_injective : Function.Injective P.cell := by
  intro c d h
  obtain ⟨x, hx⟩ := P.cell_nonempty c
  have hx' : x ∈ P.cell d := h ▸ hx
  rw [← P.cellOf_eq hx, P.cellOf_eq hx']

theorem mem_image_cell (B : Finset (Fin P.n)) (S : Finset (Fin L)) :
    S ∈ B.image P.cell ↔ (∃ c, P.cell c = S) ∧ S ⊆ P.phys B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, rfl⟩, P.cell_subset_phys hc⟩
  · rintro ⟨⟨c, rfl⟩, h⟩
    exact ⟨c, (mem_iff_cell_sub P B c).2 h, rfl⟩

theorem inter_nonempty_iff (B C : Finset (Fin P.n)) :
    (B ∩ C).Nonempty ↔ (P.phys B ∩ P.phys C).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    rw [Finset.mem_inter] at hc
    obtain ⟨x, hx⟩ := P.cell_nonempty c
    exact ⟨x, Finset.mem_inter.2 ⟨P.cell_subset_phys hc.1 hx, P.cell_subset_phys hc.2 hx⟩⟩
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨P.cellOf x, Finset.mem_inter.2 ⟨P.mem_phys.1 hx.1, P.mem_phys.1 hx.2⟩⟩

theorem phys_biUnion {ι : Type} (s : Finset ι) (f : ι → Finset (Fin P.n)) :
    P.phys (s.biUnion f) = s.biUnion fun i => P.phys (f i) := by
  unfold Partition.phys
  exact Finset.biUnion_biUnion _ _ _

theorem phys_foldr (l : List (Finset (Fin P.n))) :
    P.phys (l.foldr (· ∪ ·) ∅) = (l.map P.phys).foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => simp only [List.foldr_nil, List.map_nil, Partition.phys, Finset.biUnion_empty]
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, P.phys_union, ih]

/-- The cell of the leftmost site of a booking is its leftmost cell. -/
theorem cellOf_min' {B : Finset (Fin P.n)} (hB : B.Nonempty) :
    P.cellOf ((P.phys B).min' (P.phys_nonempty hB)) = B.min' hB := by
  have hm : P.cellOf ((P.phys B).min' (P.phys_nonempty hB)) ∈ B := P.mem_phys.1 (Finset.min'_mem _ _)
  refine le_antisymm ?_ (Finset.min'_le _ _ hm)
  by_contra hc
  obtain ⟨x, hx⟩ := P.cell_nonempty (B.min' hB)
  have hxB : x ∈ P.phys B := P.cell_subset_phys (Finset.min'_mem _ _) hx
  have h1 := P.cell_lt (not_le.1 hc) hx (P.mem_cellOf _)
  exact absurd (Finset.min'_le _ _ hxB) (not_le.2 h1)

/-- The cell of the rightmost site of a booking is its rightmost cell. -/
theorem cellOf_max' {B : Finset (Fin P.n)} (hB : B.Nonempty) :
    P.cellOf ((P.phys B).max' (P.phys_nonempty hB)) = B.max' hB := by
  have hm : P.cellOf ((P.phys B).max' (P.phys_nonempty hB)) ∈ B := P.mem_phys.1 (Finset.max'_mem _ _)
  refine le_antisymm (Finset.le_max' _ _ hm) ?_
  by_contra hc
  obtain ⟨x, hx⟩ := P.cell_nonempty (B.max' hB)
  have hxB : x ∈ P.phys B := P.cell_subset_phys (Finset.max'_mem _ _) hx
  have h1 := P.cell_lt (not_le.1 hc) (P.mem_cellOf _) hx
  exact absurd (Finset.le_max' _ _ hxB) (not_le.2 h1)

/-- **One step to the right**: the cell index grows by one exactly when the next site starts a new cell. -/
theorem cellOf_succ (m : Fin L) (hm : m.val + 1 < L) :
    (P.cellOf ⟨m.val + 1, hm⟩).val =
      (P.cellOf m).val + if (⟨m.val + 1, hm⟩ : Fin L) ∈ P.cell (P.cellOf m) then 0 else 1 := by
  have hmj := P.mem_cell.1 (P.mem_cellOf m)
  split_ifs with h
  · rw [P.cellOf_eq h, Nat.add_zero]
  · have hcut : P.cut (P.cellOf m).succ = m.val + 1 := by
      by_contra hne
      exact h (P.mem_cell.2 ⟨by show P.cut _ ≤ m.val + 1; omega, by show m.val + 1 < P.cut _; omega⟩)
    have hjn : (P.cellOf m).val + 1 < P.n := by
      by_contra hc
      have hl : (P.cellOf m).succ = Fin.last P.n := by
        ext
        simp only [Fin.val_succ, Fin.val_last]
        have := (P.cellOf m).isLt
        omega
      rw [hl, P.last] at hcut
      omega
    have hc1 : (⟨(P.cellOf m).val + 1, hjn⟩ : Fin P.n).castSucc = (P.cellOf m).succ := Fin.ext rfl
    have hc2 : (⟨(P.cellOf m).val + 1, hjn⟩ : Fin P.n).castSucc <
        (⟨(P.cellOf m).val + 1, hjn⟩ : Fin P.n).succ := Fin.castSucc_lt_succ
    have hmono := P.mono hc2
    have hmem : (⟨m.val + 1, hm⟩ : Fin L) ∈ P.cell ⟨(P.cellOf m).val + 1, hjn⟩ := by
      rw [P.mem_cell, hc1]
      rw [hc1] at hmono
      exact ⟨by show P.cut _ ≤ m.val + 1; omega, by show m.val + 1 < P.cut _; omega⟩
    rw [P.cellOf_eq hmem]

end One

/-! ## Two partitions with the same cells inside `K` -/

section Two
variable {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool} {f2 : Fin P2.n → Bool}

theorem exists_cell_iff (hc : I1RLDefs.CellsAgree K P1 f1 P2 f2) {S : Finset (Fin L)} (hS : S ⊆ K) :
    (∃ c, P1.cell c = S) ↔ (∃ c, P2.cell c = S) := by
  constructor
  · rintro ⟨c, hc'⟩
    obtain ⟨d, hd, -⟩ := (hc S hS (f1 c)).1 ⟨c, hc', rfl⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc', -⟩ := (hc S hS (f2 d)).2 ⟨d, hd, rfl⟩
    exact ⟨c, hc'⟩

/-- **Two bookings with the same sites inside `K` have the same number of cells.** -/
theorem card_eq (hc : I1RLDefs.CellsAgree K P1 f1 P2 f2) {B1 : Finset (Fin P1.n)} {B2 : Finset (Fin P2.n)}
    (h : P2.phys B2 = P1.phys B1) (hK : P1.phys B1 ⊆ K) : B2.card = B1.card := by
  rw [← Finset.card_image_of_injective B1 (cell_injective P1),
    ← Finset.card_image_of_injective B2 (cell_injective P2)]
  congr 1
  ext S
  rw [mem_image_cell, mem_image_cell, h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(exists_cell_iff hc (h2.trans hK)).2 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(exists_cell_iff hc (h2.trans hK)).1 h1, h2⟩

theorem offset_aux (hc : I1RLDefs.CellsAgree K P1 f1 P2 f2) (s : Fin L) :
    ∀ (d : ℕ) (t : Fin L), t.val = s.val + d →
      (∀ m : Fin L, s ≤ m → m < t → P1.cell (P1.cellOf m) ⊆ K) →
      ((P1.cellOf t).val : ℤ) - (P1.cellOf s).val = ((P2.cellOf t).val : ℤ) - (P2.cellOf s).val := by
  intro d
  induction d with
  | zero =>
    intro t ht _
    have hts : t = s := Fin.ext (by omega)
    subst hts
    ring
  | succ d ih =>
    intro t ht hK
    have hm : s.val + d + 1 < L := by have := t.isLt; omega
    have hmL : s.val + d < L := by omega
    have htm : t = ⟨(⟨s.val + d, hmL⟩ : Fin L).val + 1, hm⟩ := Fin.ext (by simp only; omega)
    have hlt : (⟨s.val + d, hmL⟩ : Fin L) < t := by rw [Fin.lt_def]; simp only; omega
    have ih' := ih ⟨s.val + d, hmL⟩ rfl (fun m' h1 h2 => hK m' h1 (lt_trans h2 hlt))
    have hmK : P1.cell (P1.cellOf ⟨s.val + d, hmL⟩) ⊆ K :=
      hK _ (by rw [Fin.le_def]; simp only; omega) hlt
    have hcell := cell_agree hc ⟨s.val + d, hmL⟩ hmK
    rw [htm, cellOf_succ P1 _ hm, cellOf_succ P2 _ hm, hcell]
    split_ifs <;> push_cast <;> linarith

/-- **Differences of cell indices agree** between two sites when every cell met on the way lies in `K`. -/
theorem offset_eq (hc : I1RLDefs.CellsAgree K P1 f1 P2 f2) {s t : Fin L} (hst : s ≤ t)
    (hK : ∀ m : Fin L, s ≤ m → m < t → P1.cell (P1.cellOf m) ⊆ K) :
    ((P1.cellOf t).val : ℤ) - (P1.cellOf s).val = ((P2.cellOf t).val : ℤ) - (P2.cellOf s).val :=
  offset_aux hc s (t.val - s.val) t (by rw [Fin.le_def] at hst; omega) hK

end Two

/-! ## Shell indices over a sub-type of atoms -/

section Lift
variable {ι : Type} (p : ι → Prop)

/-- A shell index all of whose connectors satisfy `p`, as a shell index over `{j // p j}`. -/
def liftSh : (t : ShellIx ι) → (∀ j ∈ t.conns, p j) → ShellIx {j // p j}
  | .base, _ => .base
  | .oneL l j, h => .oneL l ⟨j, h j List.mem_cons_self⟩
  | .oneR r j, h => .oneR r ⟨j, h j List.mem_cons_self⟩
  | .mixD l r j, h => .mixD l r ⟨j, h j List.mem_cons_self⟩
  | .mixBC l r j k, h => .mixBC l r ⟨j, h j List.mem_cons_self⟩
      ⟨k, h k (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | .mixBE l r j k, h => .mixBE l r ⟨j, h j List.mem_cons_self⟩
      ⟨k, h k (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem smap_liftSh (t : ShellIx ι) (h : ∀ j ∈ t.conns, p j) : smap Subtype.val (liftSh p t h) = t := by
  cases t <;> rfl

theorem liftSh_smap (u : ShellIx {j // p j}) (h : ∀ j ∈ (smap Subtype.val u).conns, p j) :
    liftSh p (smap Subtype.val u) h = u := by
  cases u <;> rfl

/-- **Shell indices whose connectors satisfy `p` are shell indices over `{j // p j}`.** -/
def liftSub (S : ShellIx ι → Prop) (h : ∀ t, S t → ∀ j ∈ t.conns, p j) :
    {t // S t} ≃ {u : ShellIx {j // p j} // S (smap Subtype.val u)} where
  toFun t := ⟨liftSh p t.1 (h t.1 t.2), by rw [smap_liftSh]; exact t.2⟩
  invFun u := ⟨smap Subtype.val u.1, u.2⟩
  left_inv t := Subtype.ext (smap_liftSh p t.1 _)
  right_inv u := Subtype.ext (liftSh_smap p u.1 _)

theorem liftSub_val (S : ShellIx ι → Prop) (h : ∀ t, S t → ∀ j ∈ t.conns, p j) (t : {t // S t}) :
    smap Subtype.val (liftSub p S h t).1 = t.1 :=
  smap_liftSh p t.1 _

end Lift

end I1RPCell
