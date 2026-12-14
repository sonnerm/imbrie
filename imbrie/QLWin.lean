import imbrie.I1RLDefs
import imbrie.I1RPCell
import imbrie.I1RPShell

/-! # QLWin · the PV windows of a principal as sets of sites (Lemma RL (iv), stage 1a: change of partition)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §1.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv) (l.865–871), (X1) row "inverse and shells" (l.895–902).
The PV frame of a principal `g` (`PX.Weak.frame`, `PVTelescope.Frame`) is written in **cell coordinates** of the
partition of the state: its windows are `win l r = {cells c : lo Σ_g − l ≤ c ≤ hi Σ_g + r}`. Two states that have
the same cells inside a set of sites `K` number these cells differently. Here:

* `wcells Pt B l r` (the window, cells), `winS Pt B l r` (the same window as a set of sites);
* `WinIn K Pt B l r`: the window `(l, r)` is not clipped by the ends of the chain and every cell of it lies in `K`;
* **`winS_eq`**: two partitions with the same cells inside `K` (`I1RLDefs.CellsAgree`), two nonempty bookings with
  the same sites, `WinIn K` for the first: **the two windows `(l, r)` are the same set of sites**;
* `dl`, `dr` (the largest window a shell index reads) and **`winIn_of_admQ`**: an admissible shell index of a
  principal inside `K` whose connectors lie in `K` has its largest window inside `K`.

Hypotheses and where they hold: `CellsAgree` is a field of `LocIso`; `Book` is (J2) (`I1RPRun.nearInv_of_ginv`,
`LR.MInv.nearInv`); the connectors of a principal inside the inner set lie in `K` by `I1RPShell.conns_in`
(`PosClos`). Nothing here reads a value. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QLWin

open PX PX.PW I1RLDefs I1RPCell I1RPShell

variable {L : ℕ}

/-! ## Windows -/

/-- The cells of the window `(l, r)` of a booking `B` (`PV.Frame.win` of `State.pvFrame B`). -/
def wcells (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) : Finset (Fin Pt.n) :=
  Finset.univ.filter fun i : Fin Pt.n => lo B ≤ i.val + l ∧ i.val ≤ hi B + r

/-- The window `(l, r)` of a booking as a set of sites. -/
def winS (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) : Finset (Fin L) := Pt.phys (wcells Pt B l r)

theorem mem_winS {Pt : Partition L} {B : Finset (Fin Pt.n)} {l r : ℕ} {s : Fin L} :
    s ∈ winS Pt B l r ↔ lo B ≤ (Pt.cellOf s).val + l ∧ (Pt.cellOf s).val ≤ hi B + r := by
  unfold winS wcells
  rw [Pt.mem_phys, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- The left part of a window lies in `K` and is not clipped. -/
def LeftIn (K : Finset (Fin L)) (Pt : Partition L) (B : Finset (Fin Pt.n)) (l : ℕ) : Prop :=
  l ≤ lo B ∧ ∀ c : Fin Pt.n, lo B ≤ c.val + l → c.val ≤ hi B → Pt.cell c ⊆ K

/-- The right part of a window lies in `K` and is not clipped. -/
def RightIn (K : Finset (Fin L)) (Pt : Partition L) (B : Finset (Fin Pt.n)) (r : ℕ) : Prop :=
  hi B + r < Pt.n ∧ ∀ c : Fin Pt.n, lo B ≤ c.val → c.val ≤ hi B + r → Pt.cell c ⊆ K

/-- **The window `(l, r)` lies in `K`** and is not clipped by the ends of the chain. -/
def WinIn (K : Finset (Fin L)) (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) : Prop :=
  LeftIn K Pt B l ∧ RightIn K Pt B r

theorem lo_le_hi {n : ℕ} {B : Finset (Fin n)} (h : B.Nonempty) : lo B ≤ hi B := by
  obtain ⟨i, hi'⟩ := h
  have := lohi_of_mem hi'
  omega

theorem WinIn.sub {K : Finset (Fin L)} {Pt : Partition L} {B : Finset (Fin Pt.n)} {l r : ℕ}
    (h : WinIn K Pt B l r) (hB : B.Nonempty) (c : Fin Pt.n) (h1 : lo B ≤ c.val + l) (h2 : c.val ≤ hi B + r) :
    Pt.cell c ⊆ K := by
  by_cases hc : c.val ≤ hi B
  · exact h.1.2 c h1 hc
  · exact h.2.2 c (by have := lo_le_hi hB; omega) h2

theorem LeftIn.mono {K : Finset (Fin L)} {Pt : Partition L} {B : Finset (Fin Pt.n)} {l l' : ℕ}
    (h : LeftIn K Pt B l) (hl : l' ≤ l) : LeftIn K Pt B l' :=
  ⟨hl.trans h.1, fun c h1 h2 => h.2 c (by omega) h2⟩

theorem RightIn.mono {K : Finset (Fin L)} {Pt : Partition L} {B : Finset (Fin Pt.n)} {r r' : ℕ}
    (h : RightIn K Pt B r) (hr : r' ≤ r) : RightIn K Pt B r' :=
  ⟨by have := h.1; omega, fun c h1 h2 => h.2 c h1 (by omega)⟩

theorem WinIn.mono {K : Finset (Fin L)} {Pt : Partition L} {B : Finset (Fin Pt.n)} {l r l' r' : ℕ}
    (h : WinIn K Pt B l r) (hl : l' ≤ l) (hr : r' ≤ r) : WinIn K Pt B l' r' :=
  ⟨h.1.mono hl, h.2.mono hr⟩

theorem hi_lt {n : ℕ} {B : Finset (Fin n)} (h : B.Nonempty) : hi B < n := by
  rw [hi_eq h]; exact (B.max' h).isLt

/-- The window `(0, 0)` of a booking inside `K`. -/
theorem winIn_zero {K : Finset (Fin L)} {Pt : Partition L} {B : Finset (Fin Pt.n)} (hB : Pt.IsBooking B)
    (hK : Pt.phys B ⊆ K) : WinIn K Pt B 0 0 := by
  have hsub : ∀ c : Fin Pt.n, lo B ≤ c.val → c.val ≤ hi B → Pt.cell c ⊆ K := fun c h1 h2 =>
    (Pt.cell_subset_phys (mem_of_lohi hB ⟨h1, h2⟩)).trans hK
  exact ⟨⟨Nat.zero_le _, fun c h1 h2 => hsub c (by omega) h2⟩, ⟨by have := hi_lt hB.1; omega,
    fun c h1 h2 => hsub c h1 (by omega)⟩⟩

/-! ## Two partitions with the same cells inside `K` -/

section Two
variable {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool} {f2 : Fin P2.n → Bool}
  {B1 : Finset (Fin P1.n)} {B2 : Finset (Fin P2.n)}

theorem lo_cellOf (Pt : Partition L) {B : Finset (Fin Pt.n)} (hB : B.Nonempty) :
    (Pt.cellOf ((Pt.phys B).min' (Pt.phys_nonempty hB))).val = lo B := by
  rw [cellOf_min' Pt hB, lo_eq hB]

theorem hi_cellOf (Pt : Partition L) {B : Finset (Fin Pt.n)} (hB : B.Nonempty) :
    (Pt.cellOf ((Pt.phys B).max' (Pt.phys_nonempty hB))).val = hi B := by
  rw [cellOf_max' Pt hB, hi_eq hB]

theorem lo_cellOf' (hB1 : B1.Nonempty) (hB2 : B2.Nonempty) (h : P2.phys B2 = P1.phys B1) :
    (P2.cellOf ((P1.phys B1).min' (P1.phys_nonempty hB1))).val = lo B2 := by
  rw [min'_congr (P1.phys_nonempty hB1) (P2.phys_nonempty hB2) h.symm]
  exact lo_cellOf P2 hB2

theorem hi_cellOf' (hB1 : B1.Nonempty) (hB2 : B2.Nonempty) (h : P2.phys B2 = P1.phys B1) :
    (P2.cellOf ((P1.phys B1).max' (P1.phys_nonempty hB1))).val = hi B2 := by
  rw [max'_congr (P1.phys_nonempty hB1) (P2.phys_nonempty hB2) h.symm]
  exact hi_cellOf P2 hB2

/-- Left of the booking, inside the window: the depth is the same in the two partitions. -/
theorem left_count (hc : CellsAgree K P1 f1 P2 f2) (hB1 : B1.Nonempty) (hB2 : B2.Nonempty)
    (h : P2.phys B2 = P1.phys B1) {l : ℕ} (hw : LeftIn K P1 B1 l) {s : Fin L}
    (hs : s ≤ (P1.phys B1).min' (P1.phys_nonempty hB1)) (hsw : lo B1 ≤ (P1.cellOf s).val + l) :
    (lo B1 : ℤ) - (P1.cellOf s).val = (lo B2 : ℤ) - (P2.cellOf s).val := by
  have hK : ∀ m : Fin L, s ≤ m → m < (P1.phys B1).min' (P1.phys_nonempty hB1) →
      P1.cell (P1.cellOf m) ⊆ K := by
    intro m h1 h2
    have hm1 : (P1.cellOf s).val ≤ (P1.cellOf m).val := Fin.le_def.1 (cellOf_mono P1 h1)
    have hm2 : (P1.cellOf m).val ≤ lo B1 := by
      rw [← lo_cellOf P1 hB1]; exact Fin.le_def.1 (cellOf_mono P1 h2.le)
    exact hw.2 _ (by omega) (by have := lo_le_hi hB1; omega)
  have hoff := offset_eq hc hs hK
  rw [lo_cellOf P1 hB1, lo_cellOf' hB1 hB2 h] at hoff
  exact hoff

/-- Right of the booking, inside the window: the depth is the same in the two partitions. -/
theorem right_count (hc : CellsAgree K P1 f1 P2 f2) (hB1 : B1.Nonempty) (hB2 : B2.Nonempty)
    (h : P2.phys B2 = P1.phys B1) {r : ℕ} (hw : RightIn K P1 B1 r) {s : Fin L}
    (hs : (P1.phys B1).max' (P1.phys_nonempty hB1) ≤ s) (hsw : (P1.cellOf s).val ≤ hi B1 + r) :
    ((P1.cellOf s).val : ℤ) - hi B1 = ((P2.cellOf s).val : ℤ) - hi B2 := by
  have hK : ∀ m : Fin L, (P1.phys B1).max' (P1.phys_nonempty hB1) ≤ m → m < s →
      P1.cell (P1.cellOf m) ⊆ K := by
    intro m h1 h2
    have hm1 : hi B1 ≤ (P1.cellOf m).val := by
      rw [← hi_cellOf P1 hB1]; exact Fin.le_def.1 (cellOf_mono P1 h1)
    have hm2 : (P1.cellOf m).val ≤ (P1.cellOf s).val := Fin.le_def.1 (cellOf_mono P1 h2.le)
    exact hw.2 _ (by have := lo_le_hi hB1; omega) (by omega)
  have hoff := offset_eq hc hs hK
  rw [hi_cellOf P1 hB1, hi_cellOf' hB1 hB2 h] at hoff
  exact hoff

theorem winS_sub (hc : CellsAgree K P1 f1 P2 f2) (hB1 : B1.Nonempty) (hB2 : B2.Nonempty)
    (h : P2.phys B2 = P1.phys B1) {l r : ℕ} (hw : WinIn K P1 B1 l r) :
    winS P1 B1 l r ⊆ winS P2 B2 l r := by
  intro s hs
  rw [mem_winS] at hs ⊢
  have hlh2 := lo_le_hi hB2
  by_cases h1 : s ≤ (P1.phys B1).min' (P1.phys_nonempty hB1)
  · have hcnt := left_count hc hB1 hB2 h hw.1 h1 hs.1
    have hle : (P2.cellOf s).val ≤ lo B2 := by
      rw [← lo_cellOf' hB1 hB2 h]; exact Fin.le_def.1 (cellOf_mono P2 h1)
    omega
  · by_cases h2 : (P1.phys B1).max' (P1.phys_nonempty hB1) ≤ s
    · have hcnt := right_count hc hB1 hB2 h hw.2 h2 hs.2
      have hle : hi B2 ≤ (P2.cellOf s).val := by
        rw [← hi_cellOf' hB1 hB2 h]; exact Fin.le_def.1 (cellOf_mono P2 h2)
      omega
    · have hle1 : lo B2 ≤ (P2.cellOf s).val := by
        rw [← lo_cellOf' hB1 hB2 h]; exact Fin.le_def.1 (cellOf_mono P2 (not_le.1 h1).le)
      have hle2 : (P2.cellOf s).val ≤ hi B2 := by
        rw [← hi_cellOf' hB1 hB2 h]; exact Fin.le_def.1 (cellOf_mono P2 (not_le.1 h2).le)
      omega

theorem cellOf_ne_of_cell (hc : CellsAgree K P1 f1 P2 f2) {s s0 : Fin L}
    (hs0 : P1.cell (P1.cellOf s0) ⊆ K) (hne : P1.cellOf s ≠ P1.cellOf s0) : P2.cellOf s ≠ P2.cellOf s0 := by
  intro heq
  have hca := I1RLStepAux.cell_agree hc s0 hs0
  have hmem : s ∈ P1.cell (P1.cellOf s0) := by
    rw [← hca, ← heq]; exact P2.mem_cellOf s
  exact hne (P1.cellOf_eq hmem)

/-- **The window `(l, r)` is the same set of sites in the two partitions.** -/
theorem winS_eq (hc : CellsAgree K P1 f1 P2 f2) (hB1 : B1.Nonempty) (hB2 : B2.Nonempty)
    (h : P2.phys B2 = P1.phys B1) {l r : ℕ} (hw : WinIn K P1 B1 l r) :
    winS P2 B2 l r = winS P1 B1 l r := by
  refine Finset.Subset.antisymm ?_ (winS_sub hc hB1 hB2 h hw)
  intro s hs2
  by_contra hs1
  rw [mem_winS] at hs1 hs2
  have hlh1 := lo_le_hi hB1
  have hlo1 : lo B1 < P1.n := lt_of_le_of_lt hlh1 (hi_lt hB1)
  rw [not_and_or] at hs1
  rcases hs1 with hL | hR
  · -- `s` is left of the window of `P1`
    have hL' : (P1.cellOf s).val + l < lo B1 := not_le.1 hL
    obtain ⟨s0, hs0a, hs0c⟩ : ∃ s0 : Fin L, s0 ≤ (P1.phys B1).min' (P1.phys_nonempty hB1) ∧
        (P1.cellOf s0).val = lo B1 - l := by
      obtain ⟨x, hx⟩ := P1.cell_nonempty ⟨lo B1 - l, by omega⟩
      have hxc : (P1.cellOf x).val = lo B1 - l := by rw [P1.cellOf_eq hx]
      by_cases hxa : x ≤ (P1.phys B1).min' (P1.phys_nonempty hB1)
      · exact ⟨x, hxa, hxc⟩
      · refine ⟨_, le_rfl, ?_⟩
        have h3 := Fin.le_def.1 (cellOf_mono P1 (not_le.1 hxa).le)
        rw [lo_cellOf P1 hB1] at h3 ⊢
        omega
    have hl := hw.1.1
    have hcnt := left_count hc hB1 hB2 h hw.1 hs0a (by omega)
    have hs0K : P1.cell (P1.cellOf s0) ⊆ K := hw.1.2 _ (by omega) (by omega)
    have hne := cellOf_ne_of_cell hc (s := s) hs0K (by intro he; rw [he] at hL'; omega)
    have hlt : s < s0 := by
      by_contra hge
      have := Fin.le_def.1 (cellOf_mono P1 (not_lt.1 hge))
      omega
    have hle := Fin.le_def.1 (cellOf_mono P2 hlt.le)
    have hne' : (P2.cellOf s).val ≠ (P2.cellOf s0).val := fun he => hne (Fin.ext he)
    omega
  · have hR' : hi B1 + r < (P1.cellOf s).val := not_le.1 hR
    obtain ⟨s0, hs0a, hs0c⟩ : ∃ s0 : Fin L, (P1.phys B1).max' (P1.phys_nonempty hB1) ≤ s0 ∧
        (P1.cellOf s0).val = hi B1 + r := by
      obtain ⟨x, hx⟩ := P1.cell_nonempty ⟨hi B1 + r, hw.2.1⟩
      have hxc : (P1.cellOf x).val = hi B1 + r := by rw [P1.cellOf_eq hx]
      by_cases hxa : (P1.phys B1).max' (P1.phys_nonempty hB1) ≤ x
      · exact ⟨x, hxa, hxc⟩
      · refine ⟨_, le_rfl, ?_⟩
        have h3 := Fin.le_def.1 (cellOf_mono P1 (not_le.1 hxa).le)
        rw [hi_cellOf P1 hB1] at h3 ⊢
        omega
    have hcnt := right_count hc hB1 hB2 h hw.2 hs0a (by omega)
    have hs0K : P1.cell (P1.cellOf s0) ⊆ K := hw.2.2 _ (by omega) (by omega)
    have hne := cellOf_ne_of_cell hc (s := s) hs0K (by intro he; rw [he] at hR'; omega)
    have hlt : s0 < s := by
      by_contra hge
      have := Fin.le_def.1 (cellOf_mono P1 (not_lt.1 hge))
      omega
    have hle := Fin.le_def.1 (cellOf_mono P2 hlt.le)
    have hne' : (P2.cellOf s).val ≠ (P2.cellOf s0).val := fun he => hne (Fin.ext he)
    omega

end Two

/-! ## The largest window of a shell index -/

/-- The largest left depth read by a shell index. -/
def dl {ι : Type} : ShellIx ι → ℕ
  | .base => 0
  | .oneL l _ => l + 1
  | .oneR _ _ => 0
  | .mixD l _ _ => l + 1
  | .mixBC l _ _ _ => l + 1
  | .mixBE l _ _ _ => l + 1

/-- The largest right depth read by a shell index. -/
def dr {ι : Type} : ShellIx ι → ℕ
  | .base => 0
  | .oneL _ _ => 0
  | .oneR r _ => r + 1
  | .mixD _ r _ => r + 1
  | .mixBC _ r _ _ => r + 1
  | .mixBE _ r _ _ => r + 1

section Adm
variable {K : Finset (Fin L)} {Y : GState L}

/-- A connector reaching `l + 1` cells left of the principal covers the left window `l + 1`. -/
theorem leftIn_of_RL (hb : Book Y) (g : OSub K Y) (j : ASub K Y) {l : ℕ}
    (hcn : j.1 ∈ Weak.conn Y.st g.1) (h : RL Y.st g.1 j.1 l) :
    LeftIn K Y.st.part (Y.st.ord.entry g.1).book (l + 1) := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  refine ⟨by omega, fun c h1 h2 => ?_⟩
  by_cases hc : lo (Y.st.ord.entry g.1).book ≤ c.val
  · exact (Y.st.part.cell_subset_phys (mem_of_lohi (hb.ord g.1) ⟨hc, h2⟩)).trans (book_sub g)
  · have hmem : c ∈ (Y.st.atom j.1).book :=
      (hb.pos j.1 hp).2 i i2 c hiB hi2 (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
    exact (Y.st.part.cell_subset_phys hmem).trans (Finset.subset_union_left.trans j.2)

/-- A connector reaching `r + 1` cells right of the principal covers the right window `r + 1`. -/
theorem rightIn_of_RR (hb : Book Y) (g : OSub K Y) (j : ASub K Y) {r : ℕ}
    (hcn : j.1 ∈ Weak.conn Y.st g.1) (h : RR Y.st g.1 j.1 r) :
    RightIn K Y.st.part (Y.st.ord.entry g.1).book (r + 1) := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  refine ⟨by have := i.isLt; omega, fun c h1 h2 => ?_⟩
  by_cases hc : c.val ≤ hi (Y.st.ord.entry g.1).book
  · exact (Y.st.part.cell_subset_phys (mem_of_lohi (hb.ord g.1) ⟨h1, hc⟩)).trans (book_sub g)
  · have hmem : c ∈ (Y.st.atom j.1).book :=
      (hb.pos j.1 hp).2 i2 i c hi2 hiB (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
    exact (Y.st.part.cell_subset_phys hmem).trans (Finset.subset_union_left.trans j.2)

/-- **The largest window of an admissible shell index over atoms inside `K`, of a principal inside `K`, lies
in `K`.** -/
theorem winIn_of_admQ (hb : Book Y) (g : OSub K Y) (u : ShellIx (ASub K Y))
    (h : AdmQ Y.st g.1 (I1QNat.smap Subtype.val u)) :
    WinIn K Y.st.part (Y.st.ord.entry g.1).book (dl u) (dr u) := by
  have h0 := winIn_zero (hb.ord g.1) (book_sub g)
  cases u with
  | base => exact h0
  | oneL l j => exact ⟨leftIn_of_RL hb g j h.1 h.2, h0.2⟩
  | oneR r j => exact ⟨h0.1, rightIn_of_RR hb g j h.1 h.2⟩
  | mixD l r j => exact ⟨leftIn_of_RL hb g j h.1 h.2.1, rightIn_of_RR hb g j h.1 h.2.2⟩
  | mixBC l r j k => exact ⟨leftIn_of_RL hb g k h.1.2 h.2.2, rightIn_of_RR hb g j h.1.1 h.2.1⟩
  | mixBE l r j k => exact ⟨leftIn_of_RL hb g k h.1.2 h.2.2, rightIn_of_RR hb g j h.1.1 h.2.1⟩

end Adm

end QLWin
