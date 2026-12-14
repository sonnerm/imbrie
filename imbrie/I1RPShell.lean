import imbrie.I1RPCell
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1JPass

/-! # I1RPShell · the shells of a principal inside `K` are local; (f3) refusal is local (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

**Source.** `formal_run.md` §7.2, (X1) rows "selection, long, crowded … `𝒯_k(Φ_g)` … inverse and shells" (l.895–902);
`I1RP_log.md` P-1 rows 5–12. The PV frame of a principal `g` (`Weak.frame`) reads the cell **indices** of the ends
of `Σ_g` and of the connectors' bookings; a shell index `oneL l j` says that the booking of the connector `j`
contains the cell `l + 1` places left of `Σ_g`.

* `PosClos K K′ Y` (**the reach of one pass**): every positive atom of `Y` that meets `K` lies (support) in `K′`.
* `Book Y`: the (J2) clauses the pass reads: ordinary bookings and positive bookings consecutive, anchors in the
  booking (`PX.J2`; hypotheses here).
* `mem_shells_iff`: `𝒯(g)` written with the connectors and the depths only (`AdmQ`; the bounds `l < p`,
  `r < n − 1 − q` of `ShellIx.admissible` are implied).
* `admQ_iff`: for two states with the same names inside `K′` (`I1RLDefs.LocIso K′`) and a principal `g` inside
  `K′`, a shell index over atoms inside `K′` is admissible for `g` iff its image is admissible for the image of `g`
  (depths through `I1RPCell.offset_eq`).
* **`shellE`**: for `g` with `I(Σ_g) ⊆ K` under `PosClos K K′` on both sides, the shells of `g` and of its image
  correspond, with the same grade, weight and booking as sites (`shellE_tGrade`, `shellE_tWeight`, `shellE_tBook`).
* **`isLongF_iff`**: the refusal of the formal run with (f3) of `g` and of its image agree (no answer hypothesis:
  (f3) reads only metadata). `crowded_iff`, `reset_eq`, `isLongPhys_iff`, `admittedF_iff`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPShell

open PX PX.PW I1RLDefs I1QNat I1RPCell I1JPass

variable {L : ℕ}

/-! ## The hypotheses -/

/-- **The reach of one pass**: every positive atom of `Y` meeting `K` has its support inside `K′`. -/
def PosClos (K K' : Finset (Fin L)) (Y : GState L) : Prop :=
  ∀ j, (Y.st.atom j).IsPos → (Y.st.part.phys (Y.st.atom j).book ∩ K).Nonempty → aSupp Y j ⊆ K'

/-- **The (J2) clauses the pass reads**: consecutive ordinary and positive bookings, anchors in the booking. -/
structure Book (Y : GState L) : Prop where
  ord : ∀ i, Y.st.part.IsBooking (Y.st.ord.entry i).book
  anchor : ∀ i, (Y.st.ord.entry i).anchor ∈ Y.st.part.phys (Y.st.ord.entry i).book
  pos : ∀ j, (Y.st.atom j).IsPos → Y.st.part.IsBooking (Y.st.atom j).book

/-! ## The frame of a principal, cell by cell -/

theorem lo_eq {n : ℕ} {B : Finset (Fin n)} (h : B.Nonempty) : lo B = (B.min' h).val := by
  simp only [lo, h, ↓reduceDIte]

theorem hi_eq {n : ℕ} {B : Finset (Fin n)} (h : B.Nonempty) : hi B = (B.max' h).val := by
  simp only [hi, h, ↓reduceDIte]

theorem lohi_of_mem {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hiB : i ∈ B) :
    lo B ≤ i.val ∧ i.val ≤ hi B := by
  rw [lo_eq ⟨i, hiB⟩, hi_eq ⟨i, hiB⟩]
  exact ⟨Fin.le_def.1 (Finset.min'_le B i hiB), Fin.le_def.1 (Finset.le_max' B i hiB)⟩

theorem mem_of_lohi {n : ℕ} {B : Finset (Fin n)} (hB : B.Nonempty ∧ PV.IsIval B) {i : Fin n}
    (h : lo B ≤ i.val ∧ i.val ≤ hi B) : i ∈ B := by
  rw [lo_eq hB.1, hi_eq hB.1] at h
  exact hB.2 _ _ i (Finset.min'_mem _ _) (Finset.max'_mem _ _) (Fin.le_def.2 h.1) (Fin.le_def.2 h.2)

theorem mem_conn (X : State L) (g : X.ord.idx) (j : X.aIdx) :
    j ∈ Weak.conn X g ↔ (X.atom j).IsPos ∧
      ∃ i ∈ (X.atom j).book, lo (X.ord.entry g).book ≤ i.val ∧ i.val ≤ hi (X.ord.entry g).book := by
  unfold Weak.conn PV.Frame.conn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PV.Frame.P, PV.Frame.win, add_zero]
  rfl

/-- Kinds with erased budgets determine positivity, grade and weight (atoms on two partitions). -/
theorem atom_meta' {n n' : ℕ} {d : Atom L n} {d' : Atom L n'} (h : I1ZDefs.eraseρ d'.kind = I1ZDefs.eraseρ d.kind) :
    (d'.IsPos ↔ d.IsPos) ∧ d'.grade = d.grade ∧ d'.weight = d.weight := by
  obtain ⟨op, k, b⟩ := d
  obtain ⟨op', k', b'⟩ := d'
  cases k <;> cases k' <;> simp_all [I1ZDefs.eraseρ, Atom.IsPos, Atom.grade, Atom.weight]

/-- A connector meets the principal (sites). -/
theorem conn_meets {X : State L} {g : X.ord.idx} (hg : X.part.IsBooking (X.ord.entry g).book)
    {j : X.aIdx} (h : j ∈ Weak.conn X g) :
    (X.atom j).IsPos ∧ (X.part.phys (X.atom j).book ∩ X.part.phys (X.ord.entry g).book).Nonempty := by
  obtain ⟨hp, i, hi, hlh⟩ := (mem_conn X g j).1 h
  exact ⟨hp, (inter_nonempty_iff X.part _ _).1 ⟨i, Finset.mem_inter.2 ⟨hi, mem_of_lohi hg hlh⟩⟩⟩

/-- The connector `j` reaches `l + 1` cells left of the principal. -/
def RL (X : State L) (g : X.ord.idx) (j : X.aIdx) (l : ℕ) : Prop :=
  ∃ i ∈ (X.atom j).book, i.val + l + 1 = lo (X.ord.entry g).book

/-- The connector `j` reaches `r + 1` cells right of the principal. -/
def RR (X : State L) (g : X.ord.idx) (j : X.aIdx) (r : ℕ) : Prop :=
  ∃ i ∈ (X.atom j).book, i.val = hi (X.ord.entry g).book + r + 1

/-- **The shell index set of `g`, constructor by constructor** (no bounds: they are implied). -/
def AdmQ (X : State L) (g : X.ord.idx) : ShellIx X.aIdx → Prop
  | .base => True
  | .oneL l j => j ∈ Weak.conn X g ∧ RL X g j l
  | .oneR r j => j ∈ Weak.conn X g ∧ RR X g j r
  | .mixD l r j => j ∈ Weak.conn X g ∧ RL X g j l ∧ RR X g j r
  | .mixBC l r j k => (j ∈ Weak.conn X g ∧ k ∈ Weak.conn X g) ∧ RR X g j r ∧ RL X g k l
  | .mixBE l r j k => (j ∈ Weak.conn X g ∧ k ∈ Weak.conn X g) ∧ RR X g j r ∧ RL X g k l

theorem mem_shells_iff (X : State L) (g : X.ord.idx) (t : ShellIx X.aIdx) :
    t ∈ Weak.shells X g ↔ AdmQ X g t := by
  unfold Weak.shells
  rw [mem_admissible]
  cases t with
  | base => exact Iff.rfl
  | oneL l j =>
    show ((l < lo _ ∧ _) ∧ ∃ i ∈ (X.atom j).book, i.val + l + 1 = lo _) ↔ _
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, ⟨i, hi, h2⟩⟩; exact ⟨⟨by omega, h1⟩, i, hi, h2⟩
  | oneR r j =>
    show ((r < X.part.n - 1 - hi _ ∧ _) ∧ ∃ i ∈ (X.atom j).book, i.val = hi _ + r + 1) ↔ _
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, ⟨i, hi, h2⟩⟩; exact ⟨⟨by have := i.isLt; omega, h1⟩, i, hi, h2⟩
  | mixD l r j =>
    show ((l < lo _ ∧ r < X.part.n - 1 - hi _ ∧ _) ∧ (∃ i ∈ (X.atom j).book, i.val + l + 1 = lo _) ∧
      ∃ i ∈ (X.atom j).book, i.val = hi _ + r + 1) ↔ _
    constructor
    · rintro ⟨⟨-, -, h1⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, ⟨i, hi, h2⟩, ⟨i', hi', h3⟩⟩
      exact ⟨⟨by omega, by have := i'.isLt; omega, h1⟩, ⟨i, hi, h2⟩, i', hi', h3⟩
  | mixBC l r j k =>
    show ((l < lo _ ∧ r < X.part.n - 1 - hi _ ∧ _ ∧ _) ∧ (∃ i ∈ (X.atom j).book, i.val = hi _ + r + 1) ∧
      ∃ i ∈ (X.atom k).book, i.val + l + 1 = lo _) ↔ _
    constructor
    · rintro ⟨⟨-, -, h1, h1'⟩, h2, h3⟩; exact ⟨⟨h1, h1'⟩, h2, h3⟩
    · rintro ⟨⟨h1, h1'⟩, ⟨i, hi, h2⟩, ⟨i', hi', h3⟩⟩
      exact ⟨⟨by omega, by have := i.isLt; omega, h1, h1'⟩, ⟨i, hi, h2⟩, i', hi', h3⟩
  | mixBE l r j k =>
    show ((l < lo _ ∧ r < X.part.n - 1 - hi _ ∧ _ ∧ _) ∧ (∃ i ∈ (X.atom j).book, i.val = hi _ + r + 1) ∧
      ∃ i ∈ (X.atom k).book, i.val + l + 1 = lo _) ↔ _
    constructor
    · rintro ⟨⟨-, -, h1, h1'⟩, h2, h3⟩; exact ⟨⟨h1, h1'⟩, h2, h3⟩
    · rintro ⟨⟨h1, h1'⟩, ⟨i, hi, h2⟩, ⟨i', hi', h3⟩⟩
      exact ⟨⟨by omega, by have := i.isLt; omega, h1, h1'⟩, ⟨i, hi, h2⟩, i', hi', h3⟩

/-- Every connector of an admissible shell index is a connector of the principal. -/
theorem conn_of_admQ {X : State L} {g : X.ord.idx} {t : ShellIx X.aIdx} (h : AdmQ X g t) :
    ∀ j ∈ t.conns, j ∈ Weak.conn X g := by
  intro j hj
  cases t with
  | base => exact absurd hj List.not_mem_nil
  | oneL l j' => rw [List.mem_singleton.1 hj]; exact h.1
  | oneR r j' => rw [List.mem_singleton.1 hj]; exact h.1
  | mixD l r j' => rw [List.mem_singleton.1 hj]; exact h.1
  | mixBC l r j' k' =>
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact h.1.1
    · rw [List.mem_singleton.1 hj']; exact h.1.2
  | mixBE l r j' k' =>
    rcases List.mem_cons.1 hj with rfl | hj'
    · exact h.1.1
    · rw [List.mem_singleton.1 hj']; exact h.1.2

/-! ## Transfer along the local relation -/

section Transfer
variable {K K' : Finset (Fin L)} {Y Y' : GState L}

theorem min'_congr {n : ℕ} {S T : Finset (Fin n)} (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) :
    S.min' hS = T.min' hT := by
  subst h; rfl

theorem max'_congr {n : ℕ} {S T : Finset (Fin n)} (hS : S.Nonempty) (hT : T.Nonempty) (h : S = T) :
    S.max' hS = T.max' hT := by
  subst h; rfl

theorem book_sub (g : OSub K' Y) : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K' :=
  (Finset.subset_insert _ _).trans g.2

theorem nonempty_of_phys {Pt : Partition L} {B : Finset (Fin Pt.n)} (h : (Pt.phys B).Nonempty) :
    B.Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨Pt.cellOf x, Pt.mem_phys.1 hx⟩

theorem conn_transfer (e : LocIso K' Y Y') (hb : Book Y) (g : OSub K' Y) (j : ASub K' Y)
    (h : j.1 ∈ Weak.conn Y.st g.1) : (e.ea j).1 ∈ Weak.conn Y'.st (e.eo g).1 := by
  obtain ⟨hp, s, hs⟩ := conn_meets (hb.ord g.1) h
  rw [Finset.mem_inter] at hs
  have hp' : (Y'.st.atom (e.ea j).1).IsPos := (atom_meta' (e.ea_kind j)).1.2 hp
  have hs1 : s ∈ Y'.st.part.phys (Y'.st.atom (e.ea j).1).book := by rw [e.ea_book]; exact hs.1
  have hs2 : s ∈ Y'.st.part.phys (Y'.st.ord.entry (e.eo g).1).book := by rw [e.eo_book]; exact hs.2
  exact (mem_conn _ _ _).2 ⟨hp', _, Y'.st.part.mem_phys.1 hs1,
    lohi_of_mem (Y'.st.part.mem_phys.1 hs2)⟩

theorem rl_transfer (e : LocIso K' Y Y') (hb : Book Y) (g : OSub K' Y) (j : ASub K' Y) {l : ℕ}
    (hcn : j.1 ∈ Weak.conn Y.st g.1) (h : RL Y.st g.1 j.1 l) : RL Y'.st (e.eo g).1 (e.ea j).1 l := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  have hBn : (Y.st.ord.entry g.1).book.Nonempty := (hb.ord g.1).1
  have hphys := e.eo_book g
  have hBn' : (Y'.st.ord.entry (e.eo g).1).book.Nonempty :=
    nonempty_of_phys (hphys ▸ Y.st.part.phys_nonempty hBn)
  obtain ⟨s, hs⟩ := Y.st.part.cell_nonempty i
  have hsj : s ∈ Y.st.part.phys (Y.st.atom j.1).book := Y.st.part.cell_subset_phys hiB hs
  have hu := cellOf_min' Y.st.part hBn
  have hsi : Y.st.part.cellOf s = i := Y.st.part.cellOf_eq hs
  rw [lo_eq hBn] at heq hlh2
  have hlt : Y.st.part.cellOf s < Y.st.part.cellOf ((Y.st.part.phys (Y.st.ord.entry g.1).book).min'
      (Y.st.part.phys_nonempty hBn)) := by
    rw [hsi, hu, Fin.lt_def]; omega
  have hsu : s ≤ (Y.st.part.phys (Y.st.ord.entry g.1).book).min' (Y.st.part.phys_nonempty hBn) := by
    by_contra hc
    exact absurd (cellOf_mono Y.st.part (not_le.1 hc).le) (not_le.2 hlt)
  have hK : ∀ m : Fin L, s ≤ m → m < (Y.st.part.phys (Y.st.ord.entry g.1).book).min'
      (Y.st.part.phys_nonempty hBn) → Y.st.part.cell (Y.st.part.cellOf m) ⊆ K' := by
    intro m h1 h2
    have hm1 : i ≤ Y.st.part.cellOf m := hsi ▸ cellOf_mono Y.st.part h1
    have hm2 : Y.st.part.cellOf m ≤ (Y.st.ord.entry g.1).book.min' hBn := hu ▸ cellOf_mono Y.st.part h2.le
    have hmem : Y.st.part.cellOf m ∈ (Y.st.atom j.1).book :=
      (hb.pos j.1 hp).2 i i2 _ hiB hi2 hm1 (hm2.trans (Fin.le_def.2 hlh2.1))
    exact (Y.st.part.cell_subset_phys hmem).trans (Finset.subset_union_left.trans j.2)
  have hoff := offset_eq e.cells hsu hK
  have hu' : Y'.st.part.cellOf ((Y.st.part.phys (Y.st.ord.entry g.1).book).min'
      (Y.st.part.phys_nonempty hBn)) = (Y'.st.ord.entry (e.eo g).1).book.min' hBn' := by
    rw [min'_congr (Y.st.part.phys_nonempty hBn) (Y'.st.part.phys_nonempty hBn') hphys.symm]
    exact cellOf_min' Y'.st.part hBn'
  refine ⟨Y'.st.part.cellOf s, Y'.st.part.mem_phys.1 (by rw [e.ea_book]; exact hsj), ?_⟩
  rw [lo_eq hBn']
  rw [hu, hsi, hu'] at hoff
  omega

theorem rr_transfer (e : LocIso K' Y Y') (hb : Book Y) (g : OSub K' Y) (j : ASub K' Y) {r : ℕ}
    (hcn : j.1 ∈ Weak.conn Y.st g.1) (h : RR Y.st g.1 j.1 r) : RR Y'.st (e.eo g).1 (e.ea j).1 r := by
  obtain ⟨i, hiB, heq⟩ := h
  obtain ⟨hp, i2, hi2, hlh2⟩ := (mem_conn _ _ _).1 hcn
  have hBn : (Y.st.ord.entry g.1).book.Nonempty := (hb.ord g.1).1
  have hphys := e.eo_book g
  have hBn' : (Y'.st.ord.entry (e.eo g).1).book.Nonempty :=
    nonempty_of_phys (hphys ▸ Y.st.part.phys_nonempty hBn)
  obtain ⟨s, hs⟩ := Y.st.part.cell_nonempty i
  have hsj : s ∈ Y.st.part.phys (Y.st.atom j.1).book := Y.st.part.cell_subset_phys hiB hs
  have hv := cellOf_max' Y.st.part hBn
  have hsi : Y.st.part.cellOf s = i := Y.st.part.cellOf_eq hs
  rw [hi_eq hBn] at heq hlh2
  have hlt : Y.st.part.cellOf ((Y.st.part.phys (Y.st.ord.entry g.1).book).max'
      (Y.st.part.phys_nonempty hBn)) < Y.st.part.cellOf s := by
    rw [hsi, hv, Fin.lt_def]; omega
  have hvs : (Y.st.part.phys (Y.st.ord.entry g.1).book).max' (Y.st.part.phys_nonempty hBn) ≤ s := by
    by_contra hc
    exact absurd (cellOf_mono Y.st.part (not_le.1 hc).le) (not_le.2 hlt)
  have hK : ∀ m : Fin L, (Y.st.part.phys (Y.st.ord.entry g.1).book).max'
      (Y.st.part.phys_nonempty hBn) ≤ m → m < s → Y.st.part.cell (Y.st.part.cellOf m) ⊆ K' := by
    intro m h1 h2
    have hm1 : (Y.st.ord.entry g.1).book.max' hBn ≤ Y.st.part.cellOf m := hv ▸ cellOf_mono Y.st.part h1
    have hm2 : Y.st.part.cellOf m ≤ i := hsi ▸ cellOf_mono Y.st.part h2.le
    have hmem : Y.st.part.cellOf m ∈ (Y.st.atom j.1).book :=
      (hb.pos j.1 hp).2 i2 i _ hi2 hiB ((Fin.le_def.2 hlh2.2).trans hm1) hm2
    exact (Y.st.part.cell_subset_phys hmem).trans (Finset.subset_union_left.trans j.2)
  have hoff := offset_eq e.cells hvs hK
  have hv' : Y'.st.part.cellOf ((Y.st.part.phys (Y.st.ord.entry g.1).book).max'
      (Y.st.part.phys_nonempty hBn)) = (Y'.st.ord.entry (e.eo g).1).book.max' hBn' := by
    rw [max'_congr (Y.st.part.phys_nonempty hBn) (Y'.st.part.phys_nonempty hBn') hphys.symm]
    exact cellOf_max' Y'.st.part hBn'
  refine ⟨Y'.st.part.cellOf s, Y'.st.part.mem_phys.1 (by rw [e.ea_book]; exact hsj), ?_⟩
  rw [hi_eq hBn']
  rw [hv, hsi, hv'] at hoff
  omega

theorem admQ_transfer (e : LocIso K' Y Y') (hb : Book Y) (g : OSub K' Y) (u : ShellIx (ASub K' Y))
    (h : AdmQ Y.st g.1 (smap Subtype.val u)) :
    AdmQ Y'.st (e.eo g).1 (smap (fun j => (e.ea j).1) u) := by
  cases u with
  | base => trivial
  | oneL l j => exact ⟨conn_transfer e hb g j h.1, rl_transfer e hb g j h.1 h.2⟩
  | oneR r j => exact ⟨conn_transfer e hb g j h.1, rr_transfer e hb g j h.1 h.2⟩
  | mixD l r j =>
    exact ⟨conn_transfer e hb g j h.1, rl_transfer e hb g j h.1 h.2.1, rr_transfer e hb g j h.1 h.2.2⟩
  | mixBC l r j k =>
    exact ⟨⟨conn_transfer e hb g j h.1.1, conn_transfer e hb g k h.1.2⟩,
      rr_transfer e hb g j h.1.1 h.2.1, rl_transfer e hb g k h.1.2 h.2.2⟩
  | mixBE l r j k =>
    exact ⟨⟨conn_transfer e hb g j h.1.1, conn_transfer e hb g k h.1.2⟩,
      rr_transfer e hb g j h.1.1 h.2.1, rl_transfer e hb g k h.1.2 h.2.2⟩

theorem symm_eo (e : LocIso K' Y Y') (g : OSub K' Y) : e.symm.eo (e.eo g) = g :=
  Equiv.symm_apply_apply e.eo g

theorem symm_ea (e : LocIso K' Y Y') (j : ASub K' Y) : e.symm.ea (e.ea j) = j :=
  Equiv.symm_apply_apply e.ea j

/-- **Admissibility is carried both ways.** -/
theorem admQ_iff (e : LocIso K' Y Y') (hb : Book Y) (hb' : Book Y') (g : OSub K' Y)
    (u : ShellIx (ASub K' Y)) :
    AdmQ Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) ↔ AdmQ Y.st g.1 (smap Subtype.val u) := by
  have h1 : smap Subtype.val (smapEquiv e.ea u) = smap (fun j => (e.ea j).1) u := smap_smap _ _ _
  rw [h1]
  refine ⟨fun h => ?_, admQ_transfer e hb g u⟩
  have h2 := admQ_transfer e.symm hb' (e.eo g) (smapEquiv e.ea u) (by rw [h1]; exact h)
  have h3 : smap (fun j => (e.symm.ea j).1) (smapEquiv e.ea u) = smap Subtype.val u := by
    show smap (fun j => (e.symm.ea j).1) (smap e.ea u) = smap Subtype.val u
    rw [smap_smap]
    congr 1
    funext j
    rw [symm_ea]
  rw [h3, symm_eo] at h2
  exact h2

end Transfer

/-! ## The shells of a principal inside `K` -/

section Shells
variable {K K' : Finset (Fin L)} {Y Y' : GState L}

/-- Under `PosClos`, the connectors of a principal inside `K` lie in `K′`. -/
theorem conns_in (hcl : PosClos K K' Y) (hb : Book Y) (g : Y.st.ord.idx)
    (hg : Y.st.part.phys (Y.st.ord.entry g).book ⊆ K) :
    ∀ t, t ∈ Weak.shells Y.st g → ∀ j ∈ t.conns, aSupp Y j ⊆ K' := by
  intro t ht j hj
  have hcn := conn_of_admQ ((mem_shells_iff _ _ _).1 ht) j hj
  obtain ⟨hp, s, hs⟩ := conn_meets (hb.ord g) hcn
  rw [Finset.mem_inter] at hs
  exact hcl j hp ⟨s, Finset.mem_inter.2 ⟨hs.1, hg hs.2⟩⟩

theorem phys_book_eq (e : LocIso K' Y Y') (g : OSub K' Y) :
    Y'.st.part.phys (Y'.st.ord.entry (e.eo g).1).book = Y.st.part.phys (Y.st.ord.entry g.1).book :=
  e.eo_book g

/-- **The shells of `g` and of its image correspond.** -/
def shellE (e : LocIso K' Y Y') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    {t // t ∈ Weak.shells Y.st g.1} ≃ {t' // t' ∈ Weak.shells Y'.st (e.eo g).1} :=
  (liftSub (fun j => aSupp Y j ⊆ K') (· ∈ Weak.shells Y.st g.1) (conns_in hcl hb g.1 hg)).trans
    ((Equiv.subtypeEquiv (smapEquiv e.ea) fun u => by
        show smap Subtype.val u ∈ Weak.shells Y.st g.1 ↔
          smap Subtype.val (smapEquiv e.ea u) ∈ Weak.shells Y'.st (e.eo g).1
        rw [mem_shells_iff, mem_shells_iff, admQ_iff e hb hb' g u]).trans
      (liftSub (fun j => aSupp Y' j ⊆ K') (· ∈ Weak.shells Y'.st (e.eo g).1)
        (conns_in hcl' hb' (e.eo g).1 (by rw [phys_book_eq]; exact hg))).symm)

theorem shellE_val (e : LocIso K' Y Y') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (g : OSub K' Y) (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
    (t : {t // t ∈ Weak.shells Y.st g.1}) :
    ∃ u : ShellIx (ASub K' Y), t.1 = smap Subtype.val u ∧
      (shellE e hb hb' hcl hcl' g hg t).1 = smap Subtype.val (smapEquiv e.ea u) :=
  ⟨(liftSub (fun j => aSupp Y j ⊆ K') (· ∈ Weak.shells Y.st g.1) (conns_in hcl hb g.1 hg) t).1,
    (liftSub_val _ _ _ t).symm, rfl⟩

end Shells

/-! ## The data of a principal and of its shells -/

section Data
variable {K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

theorem card_book_eq (e : LocIso K' Y Y') (g : OSub K' Y) :
    (Y'.st.ord.entry (e.eo g).1).book.card = (Y.st.ord.entry g.1).book.card :=
  card_eq e.cells (e.eo_book g) (book_sub g)

theorem crowded_iff (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) :
    Weak.Crowded P' Y'.st (e.eo g).1 ↔ Weak.Crowded P Y.st g.1 := by
  unfold Weak.Crowded
  rw [hm.kc, e.k_eq, hm.s, hm.β, e.eo_grade, card_book_eq e g]

theorem reset_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) :
    Weak.reset P' Y'.st (e.eo g).1 = Weak.reset P Y.st g.1 := by
  by_cases hc : Weak.Crowded P Y.st g.1
  · have hc' := (crowded_iff e hm g).2 hc
    simp only [Weak.reset, hc, hc', ↓reduceIte]
    rw [card_book_eq e g, hm.s, hm.ashell, e.k_eq]
  · have hc' : ¬ Weak.Crowded P' Y'.st (e.eo g).1 := fun h => hc ((crowded_iff e hm g).1 h)
    simp only [Weak.reset, hc, hc', ↓reduceIte]
    exact e.eo_grade g

theorem isLongPhys_iff (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) :
    Weak.IsLongPhys P' Y'.st (e.eo g).1 ↔ Weak.IsLongPhys P Y.st g.1 := by
  unfold Weak.IsLongPhys
  rw [hm.Cph, e.eo_grade, e.eo_book]

theorem tGrade_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) (u : ShellIx (ASub K' Y)) :
    Weak.tGrade P' Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) =
      Weak.tGrade P Y.st g.1 (smap Subtype.val u) := by
  unfold Weak.tGrade
  rw [reset_eq e hm g]
  congr 1
  show ((smap Subtype.val (smap e.ea u)).conns.map fun j => (Y'.st.atom j).grade).sum =
    ((smap Subtype.val u).conns.map fun j => (Y.st.atom j).grade).sum
  rw [conns_smap, conns_smap, conns_smap, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact (atom_meta' (e.ea_kind j)).2.1

theorem tWeight_eq (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) (u : ShellIx (ASub K' Y)) :
    Weak.tWeight P' Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) =
      Weak.tWeight P Y.st g.1 (smap Subtype.val u) := by
  unfold Weak.tWeight
  rw [reset_eq e hm g, hm.Ksh, hm.δaux, e.eo_grade, e.eo_weight]
  congr 1
  show ((smap Subtype.val (smap e.ea u)).conns.map fun j => (Y'.st.atom j).weight).prod =
    ((smap Subtype.val u).conns.map fun j => (Y.st.atom j).weight).prod
  rw [conns_smap, conns_smap, conns_smap, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact (atom_meta' (e.ea_kind j)).2.2

theorem tBook_eq (e : LocIso K' Y Y') (g : OSub K' Y) (u : ShellIx (ASub K' Y)) :
    Y'.st.part.phys (Weak.tBook Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u))) =
      Y.st.part.phys (Weak.tBook Y.st g.1 (smap Subtype.val u)) := by
  unfold Weak.tBook
  rw [Partition.phys_union, Partition.phys_union, phys_foldr, phys_foldr, e.eo_book]
  congr 1
  show ((((smap Subtype.val (smap e.ea u)).conns.map fun j => (Y'.st.atom j).book)).map
      Y'.st.part.phys).foldr (· ∪ ·) ∅ =
    ((((smap Subtype.val u).conns.map fun j => (Y.st.atom j).book)).map Y.st.part.phys).foldr (· ∪ ·) ∅
  rw [conns_smap, conns_smap, conns_smap, List.map_map, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact e.ea_book j

theorem accepted_iff (e : LocIso K' Y Y') (hm : SameMeta P P') (g : OSub K' Y) (u : ShellIx (ASub K' Y)) :
    Weak.Accepted P' Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) ↔
      Weak.Accepted P Y.st g.1 (smap Subtype.val u) := by
  unfold Weak.Accepted
  rw [tBook_eq e g u, tGrade_eq e hm g u, hm.Cph]

end Data

section Refusal
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

theorem shellE_data (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) (t : {t // t ∈ Weak.shells Y.st g.1}) :
    Weak.tGrade P' Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 = Weak.tGrade P Y.st g.1 t.1 ∧
      Weak.tWeight P' Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 =
        Weak.tWeight P Y.st g.1 t.1 ∧
      Y'.st.part.phys (Weak.tBook Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1) =
        Y.st.part.phys (Weak.tBook Y.st g.1 t.1) ∧
      (Weak.Accepted P' Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 ↔
        Weak.Accepted P Y.st g.1 t.1) := by
  obtain ⟨u, h1, h2⟩ := shellE_val e hb hb' hcl hcl' g hg t
  rw [h1, h2]
  exact ⟨tGrade_eq e hm g u, tWeight_eq e hm g u, tBook_eq e g u, accepted_iff e hm g u⟩

/-- **The length half of W7ᶜ is local.** -/
theorem admittedF_iff (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    AdmittedF P' Y'.st (e.eo g).1 ↔ AdmittedF P Y.st g.1 := by
  unfold AdmittedF
  let f := shellE e hb hb' hcl hcl' g hg
  constructor
  · intro h t ht
    have hacc := (shellE_data e hm hb hb' hcl hcl' g hg ⟨t, ht⟩).2.2.2
    exact hacc.1 (h (f ⟨t, ht⟩).1 (f ⟨t, ht⟩).2)
  · intro h t' ht'
    let t := f.symm ⟨t', ht'⟩
    have hacc := (shellE_data e hm hb hb' hcl hcl' g hg t).2.2.2
    have hft : (f t).1 = t' := congrArg Subtype.val (f.apply_symm_apply ⟨t', ht'⟩)
    rw [hft] at hacc
    exact hacc.2 (h t.1 t.2)

/-- **The refusal of the formal run with (f3) is local**: it reads only metadata inside `K′` (P-2, the answer
hypothesis discharged for (f3)). -/
theorem isLongF_iff (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    IsLongF P' Y'.st (e.eo g).1 ↔ IsLongF P Y.st g.1 := by
  unfold IsLongF
  rw [isLongPhys_iff e hm g, crowded_iff e hm g, admittedF_iff e hm hb hb' hcl hcl' g hg]

end Refusal

end I1RPShell
