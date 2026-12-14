import imbrie.I1RLDefs
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS5R
import imbrie.QRS5VKz
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aRun
import imbrie.QUZfDefs

/-! # QRS5O · W4/W5 of S5 on the widened boxes `KzO ovRec`: the geometric steps, and the frozen restatements

Round of 2026-12-09, item S5 (truth check of W4/W5 under QRS5R's repair), prefix `QRS5O`. Log:
`imbrie/QR_S5O_log.md`.

**Verdict (paper, log §2).** W4 (`hg` of the own provider) and W5 (`hg` of `ringFrz`) read the zone only
through (a) "the closure `recClos` of a record booked in the box of clock `k+1` lies in the box of clock `k`"
(one atom width `3 a_{k+1}` per pass) and (b) "a guard inside one final cell that meets a zone box lies in it
and is not a ring guard". Both hold on `KzO ovRec` (whose per-pass decrement `3 a_{k+2}` is larger) and need
no guard overhang. QUGCd's overhang (items assigned to a RING birth crossing its guard) is not read by W4/W5 at
all; it lives in `PairIn.asg`'s `out` clause, and on `KzO ovRec` it is absorbed by the radius itself: the box
of the ring birth's clock `j` has radius `rhoO ovRec (j+1) ≥ 3 a_{j+2}`, the width of every item of grade
`< b = a_{j+2}` (the former `ovh_le_rhoO`, removed as unused, now in the attic; `disjoint_boxZ_of_touch`).

Here (all generic in the family, no hypothesis on the run beyond `RowReg`):

* `oSupp_eq_book`: with `Book` (anchor in the booking) `oSupp` IS the booking: it cannot leave it;
* `recClos_sub_boxZ`, **`recClos_sub_KzO`**: step (a) at every provider run, every overhang `ov`;
* `ring_disj_KzO`, **`tested_of_meets_KzO`**: step (b);
* `disjoint_boxZ_of_touch`: a set spanning few cells that touches a cell of the ring misses the box;
* removed as unused (now in the attic): `rhoO_mono`, `KzO_anti`, `guard_sub_KzO`, `mem_KzO_iff`, `KzO_point`,
  `ovh_le_rhoO`, `out_free_KzO`, `mono_F3`;
* frozen: `ProvRGR`, `HgOwnStmtR`, `HgFrzStmtR` (W4/W5 on `KzO ovRec`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel PX PX.PW PX.RS

namespace QRS5O

open I1RLDefs QUO2aRun QPRun QPT1Price QPRLT1 QPRLK
open QUGCbStmt QUGCeZone QUZ

variable {L : ℕ}

/-! ## 1. `oSupp` and the record closure -/

/-- **`oSupp` does not leave the booking**: with `Book` (the anchor is a site of the booking), the support of
an ordinary record is exactly the sites of its booking. -/
theorem oSupp_eq_book {Y : GState L} (hB : I1RPShell.Book Y) (i : Y.st.ord.idx) :
    oSupp Y i = Y.st.part.phys (Y.st.ord.entry i).book := by
  unfold oSupp
  exact Finset.insert_eq_of_mem (hB.anchor i)

/-- **The closure of a record booked in the box of radius `ρ + w` lies in the box of radius `ρ`**, when the
atoms span fewer than `w` cells (`Book` for `oSupp`). -/
theorem recClos_sub_boxZ {PF : Partition L} {RC : Finset (Fin PF.n)} {ρ w : ℕ} {Y : GState L}
    (hB : I1RPShell.Book Y) (hsp : AtomSpan PF Y w) {i : Y.st.ord.idx}
    (hi : Y.st.part.phys (Y.st.ord.entry i).book ⊆ boxZ PF RC (ρ + w)) :
    QULocShell.recClos Y i ⊆ boxZ PF RC ρ := by
  intro z hz
  unfold QULocShell.recClos at hz
  rcases Finset.mem_union.1 hz with hz | hz
  · rw [oSupp_eq_book hB] at hz
    exact boxZ_anti (Nat.le_add_right ρ w) (hi hz)
  · obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_inter] at hu
    have huA : u ∈ aSupp Y j := Finset.mem_union_left _ hu.1
    exact sub_boxZ_of_span (hsp j) huA (fun c hc => le_of_lt (mem_boxZ.1 (hi hu.2) c hc)) hzj

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **Step (a) of W4/W5 on the boxes `KzO ov` (any `ov`, in particular `ovRec`)**: at every provider run and
clock `k < jOf`, the closure of a record booked in `KzO ov (k+1)` lies in `KzO ov k`. Only the atom width
`3 a_{k+1}` (`span0`) is used; the extra decrement `ov k` is room to spare. -/
theorem recClos_sub_KzO {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y) (R : Prov L)
    (cn : TabMode) (ov : ℕ → ℕ)
    (hspan : ∀ k ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y k).Y (3 * aR F γ e y (k + 1)))
    {k : ℕ} (hk : k < jOf F.par e) (i : (runR F par' γ L e r R cn y k).Y.st.ord.idx)
    (hi : (runR F par' γ L e r R cn y k).Y.st.part.phys ((runR F par' γ L e r R cn y k).Y.st.ord.entry i).book
      ⊆ QUGCeLeak.KzO F par' γ L e ov r y (k + 1)) :
    QULocShell.recClos (runR F par' γ L e r R cn y k).Y i ⊆ QUGCeLeak.KzO F par' γ L e ov r y k := by
  have hB := QRS5P.prov_book RR R cn k hk.le
  have hsp := QRS5Z.span_prov RR R cn (hspan k hk.le)
  refine recClos_sub_boxZ hB hsp (hi.trans (boxZ_anti ?_))
  rw [QUGCeLeak.rhoO_succ]
  omega

/-! ## 2. Step (b): guards in one final cell -/

/-- **Ring guards miss every box `KzO ov j`** (so a birth whose guard meets one is not a ring birth). -/
theorem ring_disj_KzO (ov : ℕ → ℕ) {r : RowKey} {y : coords e → ℝ} {j m : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hR : Ring F γ L e r y j q) :
    Disjoint (clip L q.2.2) (QUGCeLeak.KzO F par' γ L e ov r y m) :=
  disjoint_boxZ (ring_mem_ringCells hR)

/-- **A birth of the local history whose guard meets some box `KzO ov m` is tested** (`tested_or_ring`). -/
theorem tested_of_meets_KzO (ov : ℕ → ℕ) {r : RowKey} {y : coords e → ℝ} {j m : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ I1OpRun.birthsAt (decH r.1) j) (hj : j < jOf F.par e)
    (hm : (clip L q.2.2 ∩ QUGCeLeak.KzO F par' γ L e ov r y m).Nonempty) : Tested F γ L e r y j q :=
  (tested_or_ring F γ L e r y hq hj).resolve_right fun hR =>
    Finset.not_disjoint_iff_nonempty_inter.2 hm (ring_disj_KzO (par' := par') ov hR)

/-! ## 3. QUGCd's guard overhang is absorbed by the radius of `KzO ovRec` -/

/-- A set spanning fewer than `w ≤ ρ + 1` cells that touches a cell of `RC` misses the box of radius `ρ`. -/
theorem disjoint_boxZ_of_touch {PF : Partition L} {RC : Finset (Fin PF.n)} {ρ w : ℕ} {T : Finset (Fin L)}
    (hT : SpanLt PF T w) (hw : w ≤ ρ + 1) {t : Fin L} (ht : t ∈ T) (htc : PF.cellOf t ∈ RC) :
    Disjoint T (boxZ PF RC ρ) := by
  rw [Finset.disjoint_left]
  intro z hz hzB
  have h1 := mem_boxZ.1 hzB _ htc
  have h2 := hT z hz t ht
  omega

end Row

/-! ## 4. Frozen: W4 and W5 on the boxes `KzO ovRec` -/

section Frozen
open QRS5R

/-- **FROZEN. `ProvRG` on the widened boxes** (`QRS5V.ProvRG` with `KzO ovRec` in place of `Kz`). -/
structure ProvRGR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) : Prop where
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R (fun _ _ => false) y k)
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
      ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
        QUGCeLeak.KzO F par' γ L e (ovRec F γ e y) r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
        (runR F par' γ L e r R (fun _ _ => false) y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1

/-- **FROZEN (W4R).** The former `QRS5V.HgOwnStmt` (removed as unused, now in the attic) on `KzO ovRec`, with `RecSpanL2` in place of the false `RecSpanL` and
the family's `LegalRunHyp` (as in the work order's theorem `QRS5V.hg_own`; the frozen `HgOwnStmt` omitted it,
but the proof reads the register facts of `QRS5P.RowReg`). -/
def HgOwnStmtR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    QRS5S.PairIn F par' γ L e r.1 y → RecSpanL2 F par' γ L e r.1 y →
    ∀ k < jOf F.par e, ∀ i,
      (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y.st.part.phys
        ((runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
          QUGCeLeak.KzO F par' γ L e (ovRec F γ e y) r.1 y (k + 1) →
      ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).F
          (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).gt,
        (c.1 ∩ QULocShell.recClos (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y i).Nonempty →
          c.2 = 1

/-- **FROZEN (W5R).** The former `QRS5V.HgFrzStmt` (removed as unused, now in the attic) on `KzO ovRec`:`PassLR` in place of `PassL`, `ProvRGR` in place of
`ProvRG`, plus the family's `LegalRunHyp`. -/
def HgFrzStmtR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ T : Bix → Prop,
    (∀ j q', Tested F γ L e r.1 y j q' → T (j, q')) →
    QRS5S.PairIn F par' γ L e r.1 x → QRS5S.PairIn F par' γ L e r.1 y →
    PassLR F par' γ L e r.1 x → PassLR F par' γ L e r.1 y →
    ProvRGR F par' γ L e r.1 x (ownAt F γ L e x) → ProvRGR F par' γ L e r.1 y (ownAt F γ L e y) →
    (∀ k < jOf F.par e,
      RegF (runR F par' γ L e r.1 (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)
        (fun _ _ => false) y k)) →
    ProvRGR F par' γ L e r.1 y (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y)

end Frozen

end QRS5O
