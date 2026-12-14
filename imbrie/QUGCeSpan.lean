import imbrie.QUGCeZone
import imbrie.I1RLDefs
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt

/-! # QUGCeSpan · (H2) from (J2)–(J4) and the coarsening of the partitions (H3)

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md`.

`QUGCeZone.ZoneIn.span` asks the atoms of both local runs at clock `j` to span fewer than `3 a_{j+1}` cells
of the FINAL partition `PF`. Here it is derived from the clauses of `QU_GCB_log.md` (H2) and (H3):

* **coarsening** (`up`, `up_mono`, `up_step`, `up_lip`): if the partition `P` of a state refines `PF`
  (`Partition.Refines`: every cell of `P` inside a cell of `PF`, which is what the register gives: cells only
  merge), the cell map `P → PF` is monotone and 1-Lipschitz on indices (no cell of `PF` fits between two
  adjacent cells of `P`);
* **`spanLt_of_booking`**: a booking of at most `w` cells of `P` spans fewer than `w` cells of `PF`;
* `AtomJ` (every atom booked on a booking of at most `w` cells, its kind reading only its booking),
  **`atomSpan_of`**;
* `H2At` (J2 for every atom; (J3) `|Σ| ≤ s p` and (J4) `p < a_k` for positive atoms; bare atoms and tables
  on at most two cells; kinds inside the booking), **`atomJ_of_H2`** (`s = 3`, `a_k ≥ 1`);
* `ZoneIn2` (= `QUGCeZone.ZoneIn` with `span` replaced by `refines` (H3) and `h2`, `h2'` (H2) on both
  runs), **`zoneIn_of_zoneIn2`**, **`ringInertStmt_F3_H2`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QUGCeSpan

open QUGCeZone I1RLDefs

/-! ## 1. The cell map of a refinement is monotone and 1-Lipschitz -/

section Lip
variable {L : ℕ} {P PF : Partition L}

/-- The cell of `PF` holding the cell `c` of `P`. -/
def up (h : P.Refines PF) (c : Fin P.n) : Fin PF.n := Classical.choose (h c)

theorem up_spec (h : P.Refines PF) (c : Fin P.n) : P.cell c ⊆ PF.cell (up h c) :=
  Classical.choose_spec (h c)

theorem cellOf_up (h : P.Refines PF) {y : Fin L} {c : Fin P.n} (hy : y ∈ P.cell c) :
    PF.cellOf y = up h c :=
  PF.cellOf_eq (up_spec h c hy)

theorem up_mono (h : P.Refines PF) {c d : Fin P.n} (hcd : c ≤ d) : up h c ≤ up h d := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact le_rfl
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨s, hs⟩ := P.cell_nonempty c
  obtain ⟨t, ht⟩ := P.cell_nonempty d
  have h1 : s < t := P.cell_lt hlt hs ht
  have h2 : t < s := PF.cell_lt hgt (up_spec h d ht) (up_spec h c hs)
  exact lt_asymm h1 h2

/-- No cell of `PF` fits between two adjacent cells of `P`. -/
theorem up_step (h : P.Refines PF) {c d : Fin P.n} (hcd : (d : ℕ) = c + 1) :
    (up h d : ℕ) ≤ up h c + 1 := by
  by_contra hgt
  rw [not_le] at hgt
  have hm : (up h c : ℕ) + 1 < PF.n := lt_trans hgt (up h d).isLt
  obtain ⟨u, hu⟩ := PF.cell_nonempty ⟨(up h c : ℕ) + 1, hm⟩
  obtain ⟨k, hk⟩ := P.exists_cell u
  have hku : up h k = ⟨(up h c : ℕ) + 1, hm⟩ := (cellOf_up h hk).symm.trans (PF.cellOf_eq hu)
  have h1 : c < k := by
    by_contra hh
    rw [not_lt] at hh
    have h3 := up_mono h hh
    rw [hku, Fin.le_def] at h3
    simp only at h3
    omega
  have h2 : k < d := by
    by_contra hh
    rw [not_lt] at hh
    have h3 := up_mono h hh
    rw [hku, Fin.le_def] at h3
    simp only at h3
    omega
  rw [Fin.lt_def] at h1 h2
  omega

theorem up_lip (h : P.Refines PF) :
    ∀ (k : ℕ) (c d : Fin P.n), (d : ℕ) = c + k → (up h d : ℕ) ≤ up h c + k := by
  intro k
  induction k with
  | zero =>
    intro c d hcd
    have : d = c := Fin.ext (by omega)
    subst this
    omega
  | succ k ih =>
    intro c d hcd
    have hd1 : (c : ℕ) + k < P.n := by have := d.isLt; omega
    have h1 := ih c ⟨(c : ℕ) + k, hd1⟩ rfl
    have h2 := up_step h (c := ⟨(c : ℕ) + k, hd1⟩) (d := d) (by simp only; omega)
    omega

/-- **A booking of at most `w` cells of `P` spans fewer than `w` cells of a coarser `PF`.** -/
theorem spanLt_of_booking (h : P.Refines PF) {B : Finset (Fin P.n)} (hB : P.IsBooking B) {w : ℕ}
    (hw : B.card ≤ w) : SpanLt PF (P.phys B) w := by
  have key : ∀ c1 c2 : Fin P.n, c1 ∈ B → c2 ∈ B → c1 ≤ c2 →
      Nat.dist (up h c1 : ℕ) (up h c2 : ℕ) < w := by
    intro c1 c2 h1 h2 h12
    have hsub : Finset.Icc c1 c2 ⊆ B := fun i hi =>
      hB.2 c1 c2 i h1 h2 (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Icc] at hc
    have hm := up_mono h h12
    have h12' : (c1 : ℕ) ≤ c2 := h12
    have hl := up_lip h ((c2 : ℕ) - c1) c1 c2 (by omega)
    rw [Fin.le_def] at hm
    unfold Nat.dist
    omega
  intro y hy z hz
  rw [Partition.mem_phys] at hy hz
  rw [cellOf_up h (P.mem_cellOf y), cellOf_up h (P.mem_cellOf z)]
  rcases le_total (P.cellOf y) (P.cellOf z) with h12 | h21
  · exact key _ _ hy hz h12
  · rw [Nat.dist_comm]
    exact key _ _ hz hy h21

end Lip

/-! ## 2. (H2) at a state gives the span in cells of `PF` -/

section Atoms
variable {L : ℕ}

/-- **Every atom on a booking of at most `w` cells, its kind reading only its booking.** -/
structure AtomJ (Y : GState L) (w : ℕ) : Prop where
  bk : ∀ a, Y.st.part.IsBooking (Y.st.atom a).book
  card : ∀ a, (Y.st.atom a).book.card ≤ w
  kind : ∀ a, kindSupp (Y.st.atom a).kind ⊆ Y.st.part.phys (Y.st.atom a).book

/-- **The span of every atom in cells of a coarser partition.** -/
theorem atomSpan_of {PF : Partition L} {Y : GState L} {w : ℕ} (h : Y.st.part.Refines PF)
    (hj : AtomJ Y w) : AtomSpan PF Y w := by
  intro a
  have hs : aSupp Y a = Y.st.part.phys (Y.st.atom a).book := by
    unfold aSupp
    exact Finset.union_eq_left.2 (hj.kind a)
  rw [hs]
  exact spanLt_of_booking h (hj.bk a) (hj.card a)

/-- **(H2) at a state** in the form of `QU_GCB_log.md`: (J2) every atom on a booking; (J3) and (J4) for
the positive atoms; bare atoms and tables on at most two cells; the kind of an atom reads only its
booking (for a promoted atom `I⁰` is its booking at promotion, `Weak.promote`). -/
structure H2At (P : Params) (Y : GState L) : Prop where
  bk : ∀ a, Y.st.part.IsBooking (Y.st.atom a).book
  posJ3 : ∀ a p x α I0, (Y.st.atom a).kind = .pos p x α I0 → (Y.st.atom a).book.card ≤ P.s * p
  posJ4 : ∀ a p x α I0, (Y.st.atom a).kind = .pos p x α I0 → p < P.a Y.st.k
  small : ∀ a, ¬ (Y.st.atom a).IsPos → (Y.st.atom a).book.card ≤ 2
  kind : ∀ a, kindSupp (Y.st.atom a).kind ⊆ Y.st.part.phys (Y.st.atom a).book

/-- **(H2) gives `AtomJ` at the width `3 a_k`** (`s ≤ 3`, `a_k ≥ 1`). -/
theorem atomJ_of_H2 {P : Params} {Y : GState L} (h : H2At P Y) (hs : P.s ≤ 3)
    (ha : 1 ≤ P.a Y.st.k) : AtomJ Y (3 * P.a Y.st.k) where
  bk := h.bk
  card := fun a => by
    by_cases hp : (Y.st.atom a).IsPos
    · obtain ⟨p, x, α, I0, hk⟩ := hp
      have h3 := h.posJ3 a p x α I0 hk
      have h4 := h.posJ4 a p x α I0 hk
      have : P.s * p ≤ 3 * P.a Y.st.k := Nat.mul_le_mul hs h4.le
      omega
    · have := h.small a hp
      omega
  kind := h.kind

end Atoms

/-! ## 3. `ZoneIn` from (H2) and (H3) -/

section Assembly
open QPT1Price QPRLT1 QPRLK QUGCbStmt

variable {L : ℕ}

/-- **`QUGCeZone.ZoneIn` with the span replaced by (H3) and (H2)**: the partition of every state of both
local runs up to the row's clock refines the final partition (cells only merge), and (H2) holds at
every such state of both runs. -/
structure ZoneIn2 (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D' : Diag L) : Prop where
  clock : ∀ j < jOf F.par e, ClockA par' (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
    (QUGCeRun.startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r x)
    (fun j => Kz F par' γ L e r x (j + 1)) j
  refines : ∀ j ≤ jOf F.par e,
    (runLD F par' γ L e r (F.D L) x j).Y.st.part.Refines (partF F par' γ L e r x) ∧
    (runLD F par' γ L e r D' x j).Y.st.part.Refines (partF F par' γ L e r x)
  h2 : ∀ j ≤ jOf F.par e, H2At (F.Pr γ (ofBox e x)) (runLD F par' γ L e r (F.D L) x j).Y
  h2' : ∀ j ≤ jOf F.par e, H2At (F.Pr γ (ofBox e x)) (runLD F par' γ L e r D' x j).Y
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f
  pcoh : PCoh (runL F par' γ L e r x (jOf F.par e)).Y.st (runL F par' γ L e r x (jOf F.par e)).F
  disj : (runL F par' γ L e r x (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c')
  bookF : ∀ i, (runL F par' γ L e r x (jOf F.par e)).Y.st.part.IsBooking
    ((runL F par' γ L e r x (jOf F.par e)).Y.st.ord.entry i).book
  asupF : ∀ a, MFI.SupportedOn (aSupp (runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn (aSupp (runLD F par' γ L e r D' x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r D' x (jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`ZoneIn` from `ZoneIn2`** (`s ≤ 3` and `a_k ≥ 1`; the PX clock of the state of history clock `j`
is `j + 1`). -/
theorem zoneIn_of_zoneIn2 {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {D' : Diag L} (hs : (F.Pr γ (ofBox e x)).s ≤ 3)
    (ha : ∀ k, 1 ≤ (F.Pr γ (ofBox e x)).a k) (h : ZoneIn2 F par' γ L e r x D') :
    ZoneIn F par' γ L e r x D' where
  clock := h.clock
  span := fun j hj => by
    have hk : ∀ D : Diag L, (runLD F par' γ L e r D x j).Y.st.k = j + 1 := fun D => by
      rw [QUGCeRun.runLD_eq, QPLR.wRunC_clock]
      show 1 + j = j + 1
      omega
    refine ⟨?_, ?_⟩
    · have hj2 := atomJ_of_H2 (h.h2 j hj) hs (ha _)
      rw [hk] at hj2
      exact atomSpan_of (h.refines j hj).1 hj2
    · have hj2 := atomJ_of_H2 (h.h2' j hj) hs (ha _)
      rw [hk] at hj2
      exact atomSpan_of (h.refines j hj).2 hj2
  guards := h.guards
  pcoh := h.pcoh
  disj := h.disj
  bookF := h.bookF
  asupF := h.asupF
  asupF' := h.asupF'
  hA := h.hA

/-- **`RingInertStmt` at `F3` from (H2), (H3) and the analytic clock facts** (the induction over passes,
the zone, the count and the spans in Lean). -/
theorem ringInertStmt_F3_H2 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn2 (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_F3 P q par' γ fun L e n r hne x hx D' hag =>
    zoneIn_of_zoneIn2 (le_of_eq (rfl : ((QXFinal3.F3 P q).Pr γ (ofBox e x)).s = 3))
      ((QPDRO1.clockStmt_F3 P q γ).2 _) (hz L e n r hne x hx D' hag)

end Assembly

end QUGCeSpan
