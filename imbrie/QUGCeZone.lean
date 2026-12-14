import imbrie.QUGCeRun
import imbrie.QUGCbBudget

/-! # QUGCeZone · the zone of the ring births and the count

Round of 2026-12-07 20:00, row `QUGCe` (ring births: the induction over passes). Log:
`imbrie/QU_GCE_log.md`.

`QUGCeRun.ringInertStmt_of` reduces `QUGCbStmt.RingInertStmt` to a family of boxes with the clock facts
of the two local runs (`RingClockHyp`). Here the boxes are the ZONE of `QU_GCB_log.md` §1, measured in
cells of the final partition `PF` (the partition of the row's state), and the geometric clauses are
proved:

* `boxZ PF RC ρ`: the sites whose cell of `PF` is more than `ρ` cells from every RING CELL (`ringCells`:
  the cells of `PF` meeting the guard of a ring birth); `K j = boxZ (ρ j)`, `Km j = K (j + 1)`,
  `ρ j = 3 Σ_{1 ≤ k ≤ j} a_k` (one width `3 a_{j+1}` per pass, none per birth);
* **one width per pass** (`sub_boxZ_of_span`, `posClos_zone`, `allClos_zone`): an atom spanning fewer than
  `w` cells of `PF` that meets `boxZ (ρ + w)` lies in `boxZ ρ`; this is `PosClos`/`AllClos`, the reach
  clauses of `QPLR.PassC`;
* **births move nothing** (`sub_boxZ_of_cell`, `boxOK_zone`): a guard inside one cell of `PF` that meets a
  zone box lies in it; this is QULb's `BoxOK` with `K = W = Kv = K (j + 1)`;
* **ring births are far** (`ringFar_zone`): every ring guard misses every zone box;
* **THE COUNT** (`ringCell_far`, `winClos_zone`, `count_F3`): a ring cell is at least `12 a_K` cells of
  `PF` from every cell of the principal's booking (the ring guard has a site outside `ctxG`,
  `QUGCbStmt.chainSite_of_ring`; `QUTreeConn.sites_in_ctx`), so the window atoms of both row states
  (spanning fewer than `3 a_K` cells) lie in `K jOf` as soon as `3 Σ_{1 ≤ k ≤ K} a_k ≤ 12 a_K`
  (`K = jOf + 1`), which holds at `F3` (`QUGCbBudget.chain_lt_collar_aT`);
* `ClockA` (the analytic clock facts: supports, `Book`, `SelFin`, pending bookings, `InterOK`, `GuardSepR`,
  local Lemma G, the window clause `rq`), `ZoneIn` (per row: `ClockA` at every clock, the spans (H2) in
  cells of `PF`, the guards inside cells of `PF` (H3), the final state's `PCoh`, disjoint cells and
  principal bookings, atom supports, (A0)); **`ringClockHyp_zone`**, **`ringInertStmt_zone`**,
  **`ringInertStmt_F3`**: `RingInertStmt` at `F3` from `ZoneIn`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUGCeZone

/-! ## 1. Boxes cut out by the cells of a partition -/

section Zone
variable {L : ℕ} (PF : Partition L)

/-- **The zone box** of radius `ρ` around a set `RC` of cells of `PF`: the sites whose cell is more than
`ρ` cells away from every cell of `RC`. -/
def boxZ (RC : Finset (Fin PF.n)) (ρ : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun y => ∀ c ∈ RC, ρ < Nat.dist (PF.cellOf y : ℕ) (c : ℕ)

/-- **A set of sites spans fewer than `w` cells of `PF`.** -/
def SpanLt (S : Finset (Fin L)) (w : ℕ) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, Nat.dist (PF.cellOf y : ℕ) (PF.cellOf z : ℕ) < w

variable {PF}

theorem mem_boxZ {RC : Finset (Fin PF.n)} {ρ : ℕ} {y : Fin L} :
    y ∈ boxZ PF RC ρ ↔ ∀ c ∈ RC, ρ < Nat.dist (PF.cellOf y : ℕ) (c : ℕ) := by
  unfold boxZ
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem boxZ_anti {RC : Finset (Fin PF.n)} {ρ ρ' : ℕ} (h : ρ ≤ ρ') :
    boxZ PF RC ρ' ⊆ boxZ PF RC ρ := by
  intro y hy
  rw [mem_boxZ] at hy ⊢
  exact fun c hc => lt_of_le_of_lt h (hy c hc)

/-- **One width per pass**: a set spanning fewer than `w` cells, with a site at least `ρ + w` cells
away from every cell of `RC`, lies in the zone box of radius `ρ`. -/
theorem sub_boxZ_of_span {RC : Finset (Fin PF.n)} {ρ w : ℕ} {S : Finset (Fin L)}
    (hs : SpanLt PF S w) {y : Fin L} (hy : y ∈ S)
    (hyc : ∀ c ∈ RC, ρ + w ≤ Nat.dist (PF.cellOf y : ℕ) (c : ℕ)) : S ⊆ boxZ PF RC ρ := by
  intro z hz
  rw [mem_boxZ]
  intro c hc
  have h1 := hyc c hc
  have h2 := hs y hy z hz
  have h3 := Nat.dist.triangle_inequality (PF.cellOf y : ℕ) (PF.cellOf z : ℕ) (c : ℕ)
  omega

/-- **Births move nothing**: a set of sites inside one cell of `PF` that meets a zone box lies in it. -/
theorem sub_boxZ_of_cell {RC : Finset (Fin PF.n)} {ρ : ℕ} {S : Finset (Fin L)} {c : Fin PF.n}
    (hS : S ⊆ PF.cell c) (hm : (S ∩ boxZ PF RC ρ).Nonempty) : S ⊆ boxZ PF RC ρ := by
  obtain ⟨y, hy⟩ := hm
  rw [Finset.mem_inter] at hy
  intro z hz
  have ey : PF.cellOf y = c := PF.cellOf_eq (hS hy.1)
  have ez : PF.cellOf z = c := PF.cellOf_eq (hS hz)
  have hyB := mem_boxZ.1 hy.2
  rw [ey] at hyB
  rw [mem_boxZ, ez]
  exact hyB

/-- A set of sites whose cells all lie in `RC` misses every zone box. -/
theorem disjoint_boxZ {RC : Finset (Fin PF.n)} {ρ : ℕ} {S : Finset (Fin L)}
    (hS : ∀ y ∈ S, PF.cellOf y ∈ RC) : Disjoint S (boxZ PF RC ρ) := by
  rw [Finset.disjoint_left]
  intro y hy hyB
  have h := mem_boxZ.1 hyB _ (hS y hy)
  rw [Nat.dist_self] at h
  exact Nat.not_lt_zero _ h

end Zone

/-! ## 2. The reach clauses, the boxes of the step and the window, from the spans -/

section States
variable {L : ℕ} (PF : Partition L)

/-- **(H2) in cells of `PF`**: every atom of `Y` has its support spanning fewer than `w` cells of `PF`. -/
def AtomSpan (Y : GState L) (w : ℕ) : Prop := ∀ j : Y.st.aIdx, SpanLt PF (I1RLDefs.aSupp Y j) w

variable {PF} {RC : Finset (Fin PF.n)}

/-- The span bound is monotone in the width. -/
theorem atomSpan_mono {Y : GState L} {w w' : ℕ} (h : AtomSpan PF Y w) (hw : w ≤ w') : AtomSpan PF Y w' :=
  fun j y hy z hz => lt_of_lt_of_le (h j y hy z hz) hw

/-- `PosClos` (the reach of one pass, positive atoms) for consecutive zone boxes. -/
theorem posClos_zone {Y : GState L} {ρ w : ℕ} (h : AtomSpan PF Y w) :
    I1RPShell.PosClos (boxZ PF RC (ρ + w)) (boxZ PF RC ρ) Y := by
  intro j _ hm
  obtain ⟨y, hy⟩ := hm
  rw [Finset.mem_inter] at hy
  exact sub_boxZ_of_span (h j) (Finset.mem_union_left _ hy.1)
    fun c hc => le_of_lt (mem_boxZ.1 hy.2 c hc)

/-- `AllClos` (the reach of the values of one pass, every atom) for consecutive zone boxes. -/
theorem allClos_zone {Y : GState L} {ρ w : ℕ} (h : AtomSpan PF Y w) :
    QLShell.AllClos (boxZ PF RC (ρ + w)) (boxZ PF RC ρ) Y := by
  intro j hm
  obtain ⟨y, hy⟩ := hm
  rw [Finset.mem_inter] at hy
  exact sub_boxZ_of_span (h j) (Finset.mem_union_left _ hy.1)
    fun c hc => le_of_lt (mem_boxZ.1 hy.2 c hc)

/-- **The boxes of the strong step** (QULb's `BoxOK` with one box): guards inside cells of `PF`. -/
theorem boxOK_zone {bs : List (PP.Iv × PP.Iv × PP.Iv)} {ρ : ℕ}
    (hg : ∀ c ∈ bs, ∃ f : Fin PF.n, clip L c.2.2 ⊆ PF.cell f) :
    QPRLV2.BoxOK bs (boxZ PF RC ρ) (boxZ PF RC ρ) (boxZ PF RC ρ) where
  kw := subset_rfl
  wv := subset_rfl
  inW := fun c hc hn => by
    obtain ⟨f, hf⟩ := hg c hc
    exact sub_boxZ_of_cell hf hn
  inV := fun c hc hn => by
    obtain ⟨f, hf⟩ := hg c hc
    exact sub_boxZ_of_cell hf hn

/-- **The window clause** at a zone box: every atom meeting the window lies in it, as soon as the
window is at least `ρ + w` cells from every cell of `RC` and the atoms span fewer than `w` cells. -/
theorem winClos_zone {Y : GState L} {ρ w : ℕ} {Iw : Finset (Fin L)} (h : AtomSpan PF Y w)
    (hasup : ∀ j, MFI.SupportedOn (I1RLDefs.aSupp Y j) (Y.st.atom j).op)
    (hfar : ∀ y ∈ Iw, ∀ c ∈ RC, ρ + w ≤ Nat.dist (PF.cellOf y : ℕ) (c : ℕ)) :
    QPRLV2Row.WinClos (boxZ PF RC ρ) Iw Y where
  asup := hasup
  clos := fun j hj => by
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.1 hj
    exact sub_boxZ_of_span (h j) hy1 (hfar y hy2)

end States

/-! ## 3. A cell within `12 a_k` cells of the principal's booking lies in `ctxG` -/

section Ctx
variable {L : ℕ}

/-- **Every site of a cell fewer than `12 a_k` cells from the principal's booking lies in `ctxG`**
(`QUTreeConn.sites_in_ctx` with the booking of the cells between the two). -/
theorem cell_in_ctx (P : Params) {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book) {a c : Fin X.part.n}
    (ha : a ∈ (X.ord.entry i).book) (hlt : Nat.dist (a : ℕ) (c : ℕ) < 12 * P.a X.k) {z : Fin L}
    (hz : z ∈ X.part.cell c) :
    (ctxG P R X i).lo ≤ ((z : ℕ) : ℤ) ∧ ((z : ℕ) : ℤ) ≤ (ctxG P R X i).hi := by
  have hzc : X.part.cellOf z = c := X.part.cellOf_eq hz
  have hival : ∀ u v : Fin X.part.n, u ≤ v → X.part.IsBooking (Finset.Icc u v) := fun u v huv =>
    ⟨⟨u, Finset.mem_Icc.2 ⟨le_rfl, huv⟩⟩, fun a' b' i' ha' hb' h1 h2 =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 ha').1.trans h1, h2.trans (Finset.mem_Icc.1 hb').2⟩⟩
  rcases le_total a c with hac | hca
  · have hcard : (Finset.Icc a c).card ≤ 12 * P.a X.k := by
      rw [Fin.card_Icc]
      have : (a : ℕ) ≤ c := hac
      unfold Nat.dist at hlt
      omega
    have hzA : ((z : ℕ)) ∈ QUBxTree.sitesN X (Finset.Icc a c) :=
      Finset.mem_image.2 ⟨z, (Partition.mem_phys _).2 (by
        rw [hzc]; exact Finset.mem_Icc.2 ⟨hac, le_rfl⟩), rfl⟩
    exact QUTreeConn.sites_in_ctx P hP hd i hB (hival a c hac)
      ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hac⟩, ha⟩ hcard hzA
  · have hcard : (Finset.Icc c a).card ≤ 12 * P.a X.k := by
      rw [Fin.card_Icc]
      have : (c : ℕ) ≤ a := hca
      unfold Nat.dist at hlt
      omega
    have hzA : ((z : ℕ)) ∈ QUBxTree.sitesN X (Finset.Icc c a) :=
      Finset.mem_image.2 ⟨z, (Partition.mem_phys _).2 (by
        rw [hzc]; exact Finset.mem_Icc.2 ⟨le_rfl, hca⟩), rfl⟩
    exact QUTreeConn.sites_in_ctx P hP hd i hB (hival c a hca)
      ⟨a, Finset.mem_Icc.2 ⟨hca, le_rfl⟩, ha⟩ hcard hzA

end Ctx

/-! ## 4. The ring cells of a row; ring births are far; the count -/

section Row

variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)

/-- The final partition of a row: the partition of the local run's state at the row's clock. -/
abbrev partF (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ) : Partition L :=
  (QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.part

/-- **The ring cells**: the cells of the final partition that meet the guard of a ring birth. -/
def ringCells (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ) :
    Finset (Fin (partF F par' γ L e r x).n) :=
  Finset.univ.filter fun c => ∃ j q, QUGCbStmt.Ring F γ L e r x j q ∧
    ((partF F par' γ L e r x).cell c ∩ clip L q.2.2).Nonempty

/-- The schedule of the row's parameters. -/
abbrev aR (x : QPT1Price.coords e → ℝ) (k : ℕ) : ℕ := (F.Pr γ (QPRLT1.ofBox e x)).a k

/-- **The zone radius** (route A, `QRS5R_workorder.md` A1): the decrement at pass `j` is
`3 max(a_{j+1}, a_{j+2})`: at least the span `< 3 a_{j+1}` of the pass atoms, and at least the span of a record of
grade `< a_{j+2}` (`QRS5R`: `RecSpanL` with `3 a_{k+1}` is false, `RecSpanL2` with `3 a_{k+2}` is the true
statement). On a nondecreasing schedule it is `3 a_{j+2}`, so `rho j = 3 Σ_{2 ≤ k ≤ j+1} a_k` (`rho_eq_of_mono`).
(Before route A: `3 Σ_{1 ≤ k ≤ j} a_k`, decrement `3 a_{j+1}`.) -/
def rho (x : QPT1Price.coords e → ℝ) (j : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.range j, max (aR F γ e x (k + 1)) (aR F γ e x (k + 2))

theorem rho_succ (x : QPT1Price.coords e → ℝ) (j : ℕ) :
    rho F γ e x (j + 1) = rho F γ e x j + 3 * max (aR F γ e x (j + 1)) (aR F γ e x (j + 2)) := by
  unfold rho
  rw [Finset.sum_range_succ, mul_add]

/-- The pass atoms' width fits the decrement. -/
theorem span_le_dec (x : QPT1Price.coords e → ℝ) (j : ℕ) :
    3 * aR F γ e x (j + 1) ≤ 3 * max (aR F γ e x (j + 1)) (aR F γ e x (j + 2)) :=
  Nat.mul_le_mul_left 3 (le_max_left _ _)

/-- **The radius on a nondecreasing schedule**: `rho j = 3 Σ_{2 ≤ k ≤ j+1} a_k`. -/
theorem rho_eq_of_mono (x : QPT1Price.coords e → ℝ)
    (hmono : ∀ k, aR F γ e x k ≤ aR F γ e x (k + 1)) (j : ℕ) :
    rho F γ e x j = 3 * ∑ k ∈ Finset.Ico 2 (j + 2), aR F γ e x k := by
  unfold rho
  congr 1
  rw [Finset.sum_Ico_eq_sum_range, show j + 2 - 2 = j by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [max_eq_right (hmono (k + 1)), show 2 + k = k + 2 by omega]

/-- **The comparison boxes of the induction**: `K j = boxZ (ρ j)`, `Km j = K (j + 1)`. -/
def Kz (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ) (j : ℕ) : Finset (Fin L) :=
  boxZ (partF F par' γ L e r x) (ringCells F par' γ L e r x) (rho F γ e x j)

variable {F par' γ L e}

theorem Kz_succ_sub {r : QPT1Price.RowKey} {x : QPT1Price.coords e → ℝ} (j : ℕ) :
    Kz F par' γ L e r x (j + 1) ⊆ Kz F par' γ L e r x j :=
  boxZ_anti (by rw [rho_succ]; omega)

/-- A site of a ring guard lies in a ring cell. -/
theorem ring_mem_ringCells {r : QPT1Price.RowKey} {x : QPT1Price.coords e → ℝ} {j : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hR : QUGCbStmt.Ring F γ L e r x j q) :
    ∀ y ∈ clip L q.2.2, (partF F par' γ L e r x).cellOf y ∈ ringCells F par' γ L e r x := by
  intro y hy
  unfold ringCells
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, j, q, hR, y,
    Finset.mem_inter.2 ⟨(partF F par' γ L e r x).mem_cellOf y, hy⟩⟩

/-- **Ring births are far**: every ring guard misses every comparison box. -/
theorem ringFar_zone (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ) :
    QUGCeRun.RingFar F γ L e r x (fun j => Kz F par' γ L e r x (j + 1)) := by
  intro j q hR
  exact disjoint_boxZ (ring_mem_ringCells hR)

/-- **A ring cell is at least `12 a_K` cells of `PF` from every changed site** (the count's geometric
half): the changed sites lie in the principal's booking; the ring guard lies in one cell of `PF` (`hcut`)
and has a site outside `ctxG` (`QUGCbStmt.chainSite_of_ring`); a cell fewer than `12 a_K` cells from the
booking lies in `ctxG` (`cell_in_ctx`). -/
theorem ringCell_far (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : QPRLK.RowKey''}
    (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) {x : QPT1Price.coords e → ℝ}
    (hx : x ∈ QPRLK.Dr'' F par' γ L e n r)
    (hP : PCoh (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st
      (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).F)
    (hd : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c'))
    (hB : ∀ i, (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.part.IsBooking
      ((QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.ord.entry i).book)
    (hcut : ∀ j q, QUGCbStmt.Ring F γ L e r.1 x j q →
      ∃ f, clip L q.2.2 ⊆ (partF F par' γ L e r.1 x).cell f)
    (y : Fin L) (hy : y ∈ QUGCbStmt.chg (L := L) r.1) (c : Fin (partF F par' γ L e r.1 x).n)
    (hcR : c ∈ ringCells F par' γ L e r.1 x) :
    12 * (F.Pr γ (QPRLT1.ofBox e x)).a (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.k ≤
      Nat.dist ((partF F par' γ L e r.1 x).cellOf y : ℕ) (c : ℕ) := by
  obtain ⟨-, i, hi⟩ := hx
  -- the changed site lies in the principal's booking
  have hyB : y ∈ (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.part.phys
      ((QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.ord.entry i).book := by
    have hyZ : ((y : ℕ) : ℤ) ∈ r.2 := QUT1Ref.labDiff_sub_book hne y (Finset.mem_filter.1 hy).2
    rw [← hi.2] at hyZ
    obtain ⟨y', hy', heq⟩ := Finset.mem_image.1 hyZ
    rwa [QPRLK.cast_inj L heq] at hy'
  -- the ring birth whose guard meets `c`, its guard inside `c`
  obtain ⟨-, j, q, hR, z, hz⟩ := Finset.mem_filter.1 hcR
  rw [Finset.mem_inter] at hz
  obtain ⟨f, hf⟩ := hcut j q hR
  have hfc : f = c := by
    have e1 := (partF F par' γ L e r.1 x).cellOf_eq (hf hz.2)
    rw [(partF F par' γ L e r.1 x).cellOf_eq hz.1] at e1
    exact e1.symm
  subst hfc
  have hzS := mem_clip.1 hz.2
  have hzL := z.isLt
  have hL : 0 < L := by omega
  have hS1 : q.2.2.lo ≤ (L : ℤ) - 1 := by omega
  have hS2 : 0 ≤ q.2.2.hi := by omega
  obtain ⟨y₀, h01, h02, hout⟩ := QUGCbStmt.chainSite_of_ring hc hR hi.1 hL hS1 hS2
  have hy0L : y₀.toNat < L := by omega
  set z₀ : Fin L := ⟨y₀.toNat, hy0L⟩ with hz₀
  have hz₀v : ((z₀ : ℕ) : ℤ) = y₀ := by simp only [hz₀]; omega
  have hz₀f : z₀ ∈ (partF F par' γ L e r.1 x).cell f := by
    refine hf (mem_clip.2 ⟨?_, ?_⟩)
    · rw [hz₀v]; exact le_of_max_le_left h01
    · rw [hz₀v]; exact (le_min_iff.1 h02).1
  by_contra hlt
  have hin := cell_in_ctx (F.Pr γ (QPRLT1.ofBox e x)) hP hd i (hB i)
    ((Partition.mem_phys _).1 hyB) (not_le.1 hlt) hz₀f
  rw [hz₀v] at hin
  omega

end Row

/-! ## 5. The analytic clock facts, and the assembly -/

section Assembly
open PX.FC QUGCeRun

variable {L : ℕ}

/-- **The analytic clock facts of the two runs at clock `j`** (everything of `QUGCeRun.ClockRI0` except
the reach clauses and the boxes of the step, which the zone gives): local Lemma G of both runs, the
one-state hypotheses of the pass (`SelFin`, `Book`, pending bookings inside the bases), the supports of
the records and atoms, the window clause `rq`, `InterOK` of both intermediate states, the record supports
of the first intermediate state, `GuardSepR` at `Km j` on both intermediate states. -/
structure ClockA (par : I1FRun.Params) (W : I1WRun.WPar) (D D' : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  lg : QLRun.LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D ω o Y0 F0 H j).Y)
  lg' : QLRun.LocEq (Km j) (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D' ω o Y0 F0 H j).Y)
  selFin : I1RPAcc.SelFin W.P (wRunC par W D ω o Y0 F0 H j).Y
  selFin' : I1RPAcc.SelFin W.P (wRunC par W D' ω o Y0 F0 H j).Y
  book : I1RPShell.Book (wRunC par W D ω o Y0 F0 H j).Y
  book' : I1RPShell.Book (wRunC par W D' ω o Y0 F0 H j).Y
  bb : ∀ q, ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).base
  bb' : ∀ q, ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).base
  osup : ∀ i, MFI.SupportedOn ((wRunC par W D ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).book)
    ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).op
  asup : ∀ a, MFI.SupportedOn ((wRunC par W D ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D ω o Y0 F0 H j).Y.st.atom a).book) ((wRunC par W D ω o Y0 F0 H j).Y.st.atom a).op
  asup' : ∀ a, MFI.SupportedOn ((wRunC par W D' ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D' ω o Y0 F0 H j).Y.st.atom a).book) ((wRunC par W D' ω o Y0 F0 H j).Y.st.atom a).op
  rq : ∀ (e : I1RLDefs.LocIso (K j) (wRunC par W D ω o Y0 F0 H j).Y (wRunC par W D' ω o Y0 F0 H j).Y)
    (g : I1RLDefs.OSub (K j) (wRunC par W D ω o Y0 F0 H j).Y),
    (wRunC par W D ω o Y0 F0 H j).Y.st.part.phys
      ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry g.1).book ⊆ Km j →
    W.P.rq L (wRunC par W D' ω o Y0 F0 H j).Y.st.part
      ((wRunC par W D' ω o Y0 F0 H j).Y.st.ord.entry (e.eo g).1).book
      (wRunC par W D' ω o Y0 F0 H j).Y.st.k =
    W.P.rq L (wRunC par W D ω o Y0 F0 H j).Y.st.part
      ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry g.1).book (wRunC par W D ω o Y0 F0 H j).Y.st.k
  inter : I1RLRun.InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  inter' : I1RLRun.InterOK (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
  sosup : ∀ i, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).book)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).op
  spsup : ∀ q, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op
  gs : QULb.GuardSepR W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)
  gs' : QULb.GuardSepR W.P (wPassC par W (wRunC par W D' ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)

/-- **`ClockRI0` from the analytic facts and the geometric clauses** (reach of the pass on both
states, the boxes of the step). -/
theorem ClockA.toRI0 {par : I1FRun.Params} {W : I1WRun.WPar} {D D' : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {j : ℕ}
    (h : ClockA par W D D' ω o Y0 F0 H K Km j)
    (pc : I1RPShell.PosClos (Km j) (K j) (wRunC par W D ω o Y0 F0 H j).Y)
    (pc' : I1RPShell.PosClos (Km j) (K j) (wRunC par W D' ω o Y0 F0 H j).Y)
    (ac : QLShell.AllClos (Km j) (K j) (wRunC par W D ω o Y0 F0 H j).Y)
    (ac' : QLShell.AllClos (Km j) (K j) (wRunC par W D' ω o Y0 F0 H j).Y)
    (hbox : ∃ W', QPRLV2.BoxOK (H.trips j) (K (j + 1)) W' (Km j)) :
    ClockRI0 par W D D' ω o Y0 F0 H K Km j where
  pass :=
    { lg := h.lg
      nearC := ⟨h.selFin, h.book, pc, h.bb⟩
      nearF := ⟨h.selFin', h.book', pc', h.bb'⟩
      val := ⟨QLShell.SameVal.refl W.P, h.osup, h.asup, h.asup', ac, ac', h.rq⟩ }
  lg' := h.lg'
  inter := h.inter
  inter' := h.inter'
  step := ⟨h.sosup, h.spsup, h.gs, h.gs', hbox⟩

/-- **What is left at a row, a point of `Dr''` and a rule `D'`** with the zone boxes: `ClockA` at every
clock before the row's; the spans (H2) of the atoms of both local runs in cells of the final partition
(`3 a_{j+1}` at clock `j`); every guard of the local history before the row's clock inside one cell of
the final partition (H3); the final state's `PCoh`, disjoint stored cells and bookings of its records;
every atom of both final states supported on its support; (A0) of the local history. -/
structure ZoneIn (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ) (D' : Diag L) : Prop where
  clock : ∀ j < QPT1Price.jOf F.par e, ClockA par' (QPT1Def.WT F par' γ (QPRLT1.ofBox e x))
    (F.D L) D' (QPRLT1.ofBox e x) 0 (startL F par' γ L e r x) I1Geom.reg0 (QPRLT1.decH r.1)
    (Kz F par' γ L e r x) (fun j => Kz F par' γ L e r x (j + 1)) j
  span : ∀ j ≤ QPT1Price.jOf F.par e,
    AtomSpan (partF F par' γ L e r x) (QUGCbStmt.runLD F par' γ L e r (F.D L) x j).Y
      (3 * aR F γ e x (j + 1)) ∧
    AtomSpan (partF F par' γ L e r x) (QUGCbStmt.runLD F par' γ L e r D' x j).Y
      (3 * aR F γ e x (j + 1))
  guards : ∀ j < QPT1Price.jOf F.par e, ∀ c ∈ (QPRLT1.decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f
  pcoh : PCoh (QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st
    (QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).F
  disj : (QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).F.cells.Pairwise
    (fun c c' => ¬ c.Meets c')
  bookF : ∀ i, (QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.part.IsBooking
    ((QPRLT1.runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.ord.entry i).book
  asupF : ∀ a, MFI.SupportedOn
    (I1RLDefs.aSupp (QUGCbStmt.runLD F par' γ L e r (F.D L) x (QPT1Price.jOf F.par e)).Y a)
    ((QUGCbStmt.runLD F par' γ L e r (F.D L) x (QPT1Price.jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn
    (I1RLDefs.aSupp (QUGCbStmt.runLD F par' γ L e r D' x (QPT1Price.jOf F.par e)).Y a)
    ((QUGCbStmt.runLD F par' γ L e r D' x (QPT1Price.jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ QPRLT1.decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **The count condition of a row**: `3 Σ_{1 ≤ k ≤ K} a_k ≤ 12 a_K` at `K = jOf + 1`. -/
def CountOK (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (x : QPT1Price.coords e → ℝ) : Prop :=
  rho F γ e x (QPT1Price.jOf F.par e) + 3 * aR F γ e x (QPT1Price.jOf F.par e + 1) ≤
    12 * aR F γ e x (QPT1Price.jOf F.par e + 1)

/-- **The geometric clauses hold for the zone boxes** (reach, boxes of the step, ring births far, the
window with the count): `RingClockHyp` from `ZoneIn` at every row, the count condition and
`QPDRO1.ClockStmt`. -/
theorem ringClockHyp_zone {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hc : QPDRO1.ClockStmt F γ)
    (hcount : ∀ (e : CD.Key) (x : QPT1Price.coords e → ℝ), CountOK F γ e x)
    (hz : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, ∀ D' : Diag L,
        QUGCbStmt.TestedAgree F γ L e r.1 x (F.D L) D' → ZoneIn F par' γ L e r.1 x D') :
    RingClockHyp F par' γ := by
  intro L e n r hne x hx D' hag
  have Z := hz L e n r hne x hx D' hag
  refine ⟨Kz F par' γ L e r.1 x, fun j => Kz F par' γ L e r.1 x (j + 1), fun j => Kz_succ_sub j,
    fun j => subset_rfl, fun j hj => ?_, ringFar_zone r.1 x, ?_, ?_, Z.hA⟩
  · -- the clock facts
    have hsp := Z.span j hj.le
    have e1 := rho_succ F γ e x j
    have hd := span_le_dec F γ e x j
    have pc : I1RPShell.PosClos (Kz F par' γ L e r.1 x (j + 1)) (Kz F par' γ L e r.1 x j)
        (QUGCbStmt.runLD F par' γ L e r.1 (F.D L) x j).Y := by
      unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.1 hd)
    have pc' : I1RPShell.PosClos (Kz F par' γ L e r.1 x (j + 1)) (Kz F par' γ L e r.1 x j)
        (QUGCbStmt.runLD F par' γ L e r.1 D' x j).Y := by
      unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.2 hd)
    have ac : QLShell.AllClos (Kz F par' γ L e r.1 x (j + 1)) (Kz F par' γ L e r.1 x j)
        (QUGCbStmt.runLD F par' γ L e r.1 (F.D L) x j).Y := by
      unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.1 hd)
    have ac' : QLShell.AllClos (Kz F par' γ L e r.1 x (j + 1)) (Kz F par' γ L e r.1 x j)
        (QUGCbStmt.runLD F par' γ L e r.1 D' x j).Y := by
      unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.2 hd)
    exact (Z.clock j hj).toRI0 pc pc' ac ac'
      ⟨Kz F par' γ L e r.1 x (j + 1), boxOK_zone (Z.guards j hj)⟩
  · -- the window of the `F.D L` run
    refine winClos_zone (Z.span _ le_rfl).1 Z.asupF fun y hy c hcR => ?_
    have hfar := ringCell_far hc hne hx Z.pcoh Z.disj Z.bookF
      (fun j q hR => Z.guards j hR.2.1 q hR.1) y hy c hcR
    have hk : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.k =
        QPT1Price.jOf F.par e + 1 :=
      QPRLBox.clock_runT F par' γ L (QPRLT1.ofBox e x) (QPRLT1.maskL e r.1) (QPRLT1.decH r.1.1)
        (QPT1Price.jOf F.par e)
    rw [hk] at hfar
    have hC := hcount e x
    unfold CountOK at hC
    unfold aR at hC ⊢
    omega
  · -- the window of the `D'` run
    refine winClos_zone (Z.span _ le_rfl).2 Z.asupF' fun y hy c hcR => ?_
    have hfar := ringCell_far hc hne hx Z.pcoh Z.disj Z.bookF
      (fun j q hR => Z.guards j hR.2.1 q hR.1) y hy c hcR
    have hk : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.k =
        QPT1Price.jOf F.par e + 1 :=
      QPRLBox.clock_runT F par' γ L (QPRLT1.ofBox e x) (QPRLT1.maskL e r.1) (QPRLT1.decH r.1.1)
        (QPT1Price.jOf F.par e)
    rw [hk] at hfar
    have hC := hcount e x
    unfold CountOK at hC
    unfold aR at hC ⊢
    omega

/-- **`RingInertStmt` from the zone inputs** (any family with `ClockStmt` and the count condition). -/
theorem ringInertStmt_zone {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hc : QPDRO1.ClockStmt F γ)
    (hcount : ∀ (e : CD.Key) (x : QPT1Price.coords e → ℝ), CountOK F γ e x)
    (hz : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, ∀ D' : Diag L,
        QUGCbStmt.TestedAgree F γ L e r.1 x (F.D L) D' → ZoneIn F par' γ L e r.1 x D') :
    QUGCbStmt.RingInertStmt F par' γ :=
  ringInertStmt_of (ringClockHyp_zone hc hcount hz)

/-- The schedule at `F3` is nondecreasing (`QPConstEx.aT_ratio_nat`). -/
theorem mono_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key)
    (x : QPT1Price.coords e → ℝ) (k : ℕ) :
    aR (QXFinal3.F3 P q) γ e x k ≤ aR (QXFinal3.F3 P q) γ e x (k + 1) := by
  show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
  have h := (QPConstEx.aT_ratio_nat k).1
  omega

/-- **The count at `F3`** (`QUGCbBudget.chain_le_aT` with `m = 2`): with `K = jOf + 1`,
`3 Σ_{2 ≤ k ≤ K} a_k + 3 a_K ≤ (51/7 + 3) a_K ≤ 12 a_K`. -/
theorem count_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key)
    (x : QPT1Price.coords e → ℝ) : CountOK (QXFinal3.F3 P q) γ e x := by
  have h : 7 * (3 * ∑ k ∈ Finset.Ico 2 (QPT1Price.jOf (QXFinal3.F3 P q).par e + 2),
      QPConstEx.aT k) ≤ 51 * QPConstEx.aT (QPT1Price.jOf (QXFinal3.F3 P q).par e + 1) :=
    QUGCbBudget.chain_le_aT 2 (QPT1Price.jOf (QXFinal3.F3 P q).par e + 1)
  unfold CountOK
  rw [rho_eq_of_mono _ _ _ x (mono_F3 P q γ e x)]
  unfold aR
  show 3 * ∑ k ∈ Finset.Ico 2 (QPT1Price.jOf (QXFinal3.F3 P q).par e + 2), QPConstEx.aT k +
      3 * QPConstEx.aT (QPT1Price.jOf (QXFinal3.F3 P q).par e + 1) ≤
    12 * QPConstEx.aT (QPT1Price.jOf (QXFinal3.F3 P q).par e + 1)
  omega

/-- **`RingInertStmt` at `F3` from the zone inputs** (the induction over passes, the zone and the count
in Lean; `ClockStmt` and the count proved at `F3`). -/
theorem ringInertStmt_F3 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hz : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ QPRLK.Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        QUGCbStmt.TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    QUGCbStmt.RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_zone (QPDRO1.clockStmt_F3 P q γ) (count_F3 P q γ) hz

end Assembly

end QUGCeZone
