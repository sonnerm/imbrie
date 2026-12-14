import imbrie.QUGCeLeak
import imbrie.QPExtHull
import imbrie.QRS5SAsm

/-! # QRS5R · truth check of S5's `RecSpanL` (W3 of `QRS5V_workorder.md`): FALSE as typed; the repair

Round of 2026-12-09, item S5 (`RecSpanL`), prefix `QRS5R`. Log: `imbrie/QR_S5R_log.md`.

**Verdict (paper, `QR_S5R_log.md` §2).** `QRS5V.RecSpanL` (selected records at local clock `k < jOf` span
fewer than `3 a_{k+1}` cells of the final partition) is FALSE at every row with `jOf ≥ 3` whose local run has
a hard, birth-free stretch of `≥ 494` sites (e.g. outside `Q`, where the local mask is hard and the local
history has no birth). Mechanism: crowding (`kc = 1`, `β = 39/40` at `F3`) resets the grade of a shell to
`⌊β a_k⌋` while its booking stays the whole principal's booking, so the cell-to-grade ratio of ordinary
records grows to `3` (the (J3) cap); at PX clock `3` a selected record of grade `229 < a_4 = 232` is booked
on `494` singleton cells, `≥ 3 a_3 + 1 = 388`. `QRS5V.PassL` itself fails at ring rows with such a
stretch next to the outermost ring cell. The failure is combinatorial (bookings and grades only; the
refusal of the run, `I1JPass.IsLongF`, reads no value), so it holds at every point of such a row.

**Repair (this file).** The per-pass zone decrement becomes the (J3) width of a selected record,
`3 a_{k+2}`, i.e. the zone of `QUGCeLeak.KzO` with the overhang `ovRec j = 3 (a_{j+2} − a_{j+1})`:

* `RecSpanL2` (the leaf with `3 a_{k+2}`): **proved** from `QRS5P.RowReg` (`recSpanL2_of_rowReg`) and at
  every point of a witnessed row from `LegalRunHyp` (`recSpanL2_row`, `recSpanL2_F3`, `recSpanL2_F3g`);
  nothing is assumed beyond the register facts already proved for every witnessed row;
* `ovRec`, `rhoO_ovRec` (the new radius is `3 Σ_{2 ≤ k ≤ j+1} a_k`), `sum_ovRec`, **`countOv_ovRec_F3`**
  (QUGCeLeak's count with this overhang holds at `F3`: total `3 (a_K − a_1) ≤ 4 a_K`);
* `PassLR` (the repaired `PassL`, boxes `KzO ovRec`) and `PassLRStmt` (the repaired W3), frozen and
  **proved**: `passLR_of` (generic: coarsening + atom span `3 a_{k+1}` + `RecSpanL2` + monotone schedule),
  `refines_rowReg`, **`passLR_F3`**, **`passLRStmt`**, `passLR_F3g` (from `PairIn.span0` and the row only).

What is NOT done here: the consumers of `PassL`/`Kz` (`QRS5V.hres_D8_root`, `QRS5Z`, `QRS5Zone`, W4/W5)
still read QUGCe's `Kz`; moving them to `KzO ovRec` (or redefining `QUGCeZone.rho`) is work order
`QRS5R_workorder.md`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

open ImbrieModel PX PX.RS

namespace QRS5R

open QPRun QPT1Def QPT1Price QPRLT1 QPRLK
open QUGCbStmt QUGCeRun QUGCeZone QUZ

variable {L : ℕ}

/-! ## 1. The repaired leaf: the (J3) width `3 a_{k+2}` -/

/-- **The repaired leaf (`RecSpanL` with `3 a_{k+2}`).** The selected records of the local run at a clock
`k < jOf` span fewer than `3 a_{k+2}` cells of the final partition. -/
def RecSpanL2 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, ∀ i ∈ Weak.sel (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r (F.D L) y k).Y.st,
    SpanLt (partF F par' γ L e r y)
      ((runLD F par' γ L e r (F.D L) y k).Y.st.part.phys
        ((runLD F par' γ L e r (F.D L) y k).Y.st.ord.entry i).book) (3 * aR F γ e y (k + 2))

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **`RecSpanL2` from the register data of the row** (`QRS5P.RowReg`) and `s ≤ 3`: GF's metadata
invariant along the local run (`QUGCeRoster.runM_of_reg`) gives (J2) (the booking is a booking) and (J3)
(`|Σ| ≤ s p`); selection gives `p < b_k = a_{k+2}` (PX clock `k + 1`); coarsening (`refines_final`) and
`QUGCeSpan.spanLt_of_booking` turn `|Σ| ≤ 3 a_{k+2} − 3` into the span in final cells. -/
theorem recSpanL2_of_rowReg {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y)
    (hs : (F.Pr γ (ofBox e y)).s ≤ 3) : RecSpanL2 F par' γ L e r y := by
  intro k hk i hi
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) RR.valid RR.start (decH_sorted r.1) RR.hA (jOf F.par e) RR.hfd RR.hck
  have hF : (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [runLD_eq, (hM (jOf F.par e) le_rfl).F]
    exact RR.hfd _ le_rfl
  have hpc : ∀ j ≤ jOf F.par e,
      PCoh (runLD F par' γ L e r (F.D L) y j).Y.st (runLD F par' γ L e r (F.D L) y j).F := fun j hj => by
    rw [runLD_eq]; exact (hM j hj).pcoh
  have href : (runLD F par' γ L e r (F.D L) y k).Y.st.part.Refines (partF F par' γ L e r y) :=
    QUGCeRoster.refines_final (hpc k hk.le) (hpc _ le_rfl) hF (by
      rw [runLD_eq, runLD_eq]
      exact QUGCeRoster.cells_sub_later k (jOf F.par e) hk.le)
  have hR : PX.GF.RosterSt (WT F par' γ (ofBox e y)).P (runLD F par' γ L e r (F.D L) y k).Y.st :=
    (hM k hk.le).roster.st
  have hkk : (runLD F par' γ L e r (F.D L) y k).Y.st.k = k + 1 := by
    rw [runLD_eq]; exact (hM k hk.le).k
  have hsel := (PX.WeakA.mem_selSet_of_mem_sel _ hi).2
  have hb : (WT F par' γ (ofBox e y)).P.b (runLD F par' γ L e r (F.D L) y k).Y.st.k = aR F γ e y (k + 2) := by
    show (F.Pr γ (ofBox e y)).a ((runLD F par' γ L e r (F.D L) y k).Y.st.k + 1) = _
    rw [hkk]
  rw [hb] at hsel
  have hJ3 := hR.ordJ3 i
  have hs' : (WT F par' γ (ofBox e y)).P.s ≤ 3 := hs
  have hcard : ((runLD F par' γ L e r (F.D L) y k).Y.st.ord.entry i).book.card ≤
      3 * aR F γ e y (k + 2) := by
    have h1 : (WT F par' γ (ofBox e y)).P.s *
        ((runLD F par' γ L e r (F.D L) y k).Y.st.ord.entry i).grade ≤
        3 * aR F γ e y (k + 2) := Nat.mul_le_mul hs' hsel.le
    omega
  exact QUGCeSpan.spanLt_of_booking href (hR.ordBk i) hcard

/-- **`RecSpanL2` at every point of a witnessed row** (any family with `LegalRunHyp` and `s ≤ 3`). -/
theorem recSpanL2_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hs : ∀ ω, (F.Pr γ ω).s ≤ 3)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) : RecSpanL2 F par' γ L e r.1 y :=
  recSpanL2_of_rowReg (QRS5P.rowReg hL hne hy) (hs _)

end Row

/-- **`RecSpanL2` at `F3`** (every witnessed row, every point). -/
theorem recSpanL2_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((QXFinal3.F3 P q).P γ) (QXFinal3.F3 P q).par ((QXFinal3.F3 P q).n γ) Cc θ0 β' Kc)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r) :
    RecSpanL2 (QXFinal3.F3 P q) par' γ L e r.1 y :=
  recSpanL2_row hL (fun ω => le_of_eq (rfl : ((QXFinal3.F3 P q).Pr γ ω).s = 3)) hne hy

/-- **`RecSpanL2` at the generic family `F3g Crec`** (every witnessed row, every point; `LegalRunHyp` from
`QUDRFin.legal_F3g`). -/
theorem recSpanL2_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) :
    RecSpanL2 (QXFinal3.F3g Crec P q) par' γ L e r.1 y :=
  recSpanL2_row (QUDRFin.legal_F3g P q hγ)
    (fun ω => le_of_eq (rfl : ((QXFinal3.F3g Crec P q).Pr γ ω).s = 3)) hne hy

/-! ## 2. The zone with the record overhang, and the count at `F3` -/

section Zone
variable (F : RuleFam) (γ : ℝ) (e : CD.Key)

/-- **The record overhang** of the pass at history clock `j`: `3 (a_{j+2} − a_{j+1})`, so that the zone
decrement of that pass is `3 a_{j+2}` (the (J3) width of its selected records) instead of `3 a_{j+1}`. -/
def ovRec (x : coords e → ℝ) (j : ℕ) : ℕ := 3 * (aR F γ e x (j + 2) - aR F γ e x (j + 1))

/-- With a nondecreasing schedule the overhangs telescope: `Σ_{j<N} ovRec j = 3 (a_{N+1} − a_1)`. -/
theorem sum_ovRec (x : coords e → ℝ) (hmono : ∀ k, aR F γ e x k ≤ aR F γ e x (k + 1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, ovRec F γ e x j = 3 * (aR F γ e x (N + 1) - aR F γ e x 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ovRec
    have h1 : ∀ m, aR F γ e x 1 ≤ aR F γ e x (m + 1) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ihm => exact ihm.trans (hmono _)
    have h2 := h1 N
    have h3 : aR F γ e x (N + 1) ≤ aR F γ e x (N + 2) := hmono (N + 1)
    show 3 * (aR F γ e x (N + 1) - aR F γ e x 1) + 3 * (aR F γ e x (N + 2) - aR F γ e x (N + 1)) =
      3 * (aR F γ e x (N + 2) - aR F γ e x 1)
    omega

/-- **The new zone radius**: `rhoO ovRec j = 3 Σ_{2 ≤ k ≤ j+1} a_k` (one width `3 a_{k+1}` per pass of local
clock `k < j`), with a nondecreasing schedule. -/
theorem rhoO_ovRec (x : coords e → ℝ) (hmono : ∀ k, aR F γ e x k ≤ aR F γ e x (k + 1)) (j : ℕ) :
    QUGCeLeak.rhoO F γ e (ovRec F γ e x) x j = 3 * ∑ k ∈ Finset.Ico 2 (j + 2), aR F γ e x k := by
  induction j with
  | zero => simp [QUGCeLeak.rhoO]
  | succ j ih =>
    rw [QUGCeLeak.rhoO_succ, ih, Finset.sum_Ico_succ_top (by omega : 2 ≤ j + 2)]
    unfold ovRec
    have : aR F γ e x (j + 1) ≤ aR F γ e x (j + 2) := hmono (j + 1)
    show 3 * ∑ k ∈ Finset.Ico 2 (j + 2), aR F γ e x k + 3 * aR F γ e x (j + 1) +
        3 * (aR F γ e x (j + 2) - aR F γ e x (j + 1)) =
      3 * (∑ k ∈ Finset.Ico 2 (j + 2), aR F γ e x k + aR F γ e x (j + 2))
    omega

/-- **Route A bridge**: on a nondecreasing schedule the repaired zone radius `rho` (decrement
`3 max(a_{j+1}, a_{j+2})`) is the overhang radius `rhoO ovRec`, so the zone boxes coincide:
`Kz = KzO ovRec`. -/
theorem rho_eq_rhoO_ovRec (x : coords e → ℝ) (hmono : ∀ k, aR F γ e x k ≤ aR F γ e x (k + 1)) (j : ℕ) :
    rho F γ e x j = QUGCeLeak.rhoO F γ e (ovRec F γ e x) x j := by
  rw [rho_eq_of_mono F γ e x hmono, rhoO_ovRec F γ e x hmono]

theorem Kz_eq_KzO_ovRec (par' : I1FRun.Params) (L : ℕ) (r : RowKey) (x : coords e → ℝ)
    (hmono : ∀ k, aR F γ e x k ≤ aR F γ e x (k + 1)) (j : ℕ) :
    Kz F par' γ L e r x j = QUGCeLeak.KzO F par' γ L e (ovRec F γ e x) r x j := by
  unfold Kz QUGCeLeak.KzO
  rw [rho_eq_rhoO_ovRec F γ e x hmono]

end Zone

/-- **The count with the record overhang holds at `F3`**: `3 Σ_{1≤k≤K} a_k + 3 (a_K − a_1) ≤ 12 a_K`
(QUGCeLeak's `countOv_F3`: every overhang of total `≤ 4 a_K` fits). -/
theorem countOv_ovRec_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key) (x : coords e → ℝ) :
    QUGCeLeak.CountOv (QXFinal3.F3 P q) γ e x (ovRec (QXFinal3.F3 P q) γ e x) := by
  apply QUGCeLeak.countOv_F3
  have hmono : ∀ k, aR (QXFinal3.F3 P q) γ e x k ≤ aR (QXFinal3.F3 P q) γ e x (k + 1) := by
    intro k
    show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
    have h := (QPConstEx.aT_ratio_nat k).1
    omega
  rw [sum_ovRec _ _ _ x hmono]
  show 3 * (QPConstEx.aT (jOf (QXFinal3.F3 P q).par e + 1) - QPConstEx.aT 1) ≤
    4 * QPConstEx.aT (jOf (QXFinal3.F3 P q).par e + 1)
  omega

/-! ## 3. The repaired `PassL` and the repaired W3 (frozen) -/

/-- **FROZEN (W3R). The repaired `PassL`**: as `QRS5V.PassL`, with the zone boxes `KzO ovRec` (per-pass
decrement `3 a_{k+2}`). -/
def PassLR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, QUGCeLeak.KzO F par' γ L e (ovRec F γ e y) r y (k + 1) ⊆
    QUZ.zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (QUGCeLeak.KzO F par' γ L e (ovRec F γ e y) r y k) (runLD F par' γ L e r (F.D L) y k).Y.st)
      (runLD F par' γ L e r (F.D L) y k).Y

/-! ### Proof of `PassLR` from coarsening, `span0` and `RecSpanL2` -/

section Geo
variable {PF : Partition L}

/-- A zone box of `PF` is a union of cells of any partition that refines `PF`. -/
theorem cell_sub_boxZ {X : State L} (h : X.part.Refines PF) {RC : Finset (Fin PF.n)} {ρ : ℕ} {y : Fin L}
    (hy : y ∈ QUGCeZone.boxZ PF RC ρ) : X.part.cell (X.part.cellOf y) ⊆ QUGCeZone.boxZ PF RC ρ := by
  obtain ⟨c', hc'⟩ := h (X.part.cellOf y)
  exact QUGCeZone.sub_boxZ_of_cell hc' ⟨y, Finset.mem_inter.2 ⟨X.part.mem_cellOf y, hy⟩⟩

/-- Hence a subset of the zone box lies in its cellular interior. -/
theorem sub_cellInt {X : State L} (h : X.part.Refines PF) {RC : Finset (Fin PF.n)} {ρ : ℕ}
    {S : Finset (Fin L)} (hS : S ⊆ QUGCeZone.boxZ PF RC ρ) : S ⊆ cellInt (QUGCeZone.boxZ PF RC ρ) X :=
  fun _ hy => QUZ.F.mem_cellInt.2 (cell_sub_boxZ h (hS hy))

/-- Two sites at distance at most one lie in cells of index distance at most one. -/
theorem dist_cellOf_le_one {z s : Fin L} (h : Nat.dist z.val s.val ≤ 1) :
    Nat.dist (PF.cellOf z : ℕ) (PF.cellOf s : ℕ) ≤ 1 := by
  rcases le_total z s with hzs | hsz
  · have hd : s.val = z.val + (s.val - z.val) := by
      have : z.val ≤ s.val := hzs
      omega
    have h1 := QPExt.cellOf_le_add PF (s.val - z.val) z s hd
    have h2 : (PF.cellOf z : ℕ) ≤ PF.cellOf s := I1RPCell.cellOf_mono PF hzs
    have h3 : s.val - z.val ≤ 1 := by
      have : z.val ≤ s.val := hzs
      unfold Nat.dist at h; omega
    unfold Nat.dist; omega
  · have hd : z.val = s.val + (z.val - s.val) := by
      have : s.val ≤ z.val := hsz
      omega
    have h1 := QPExt.cellOf_le_add PF (z.val - s.val) s z hd
    have h2 : (PF.cellOf s : ℕ) ≤ PF.cellOf z := I1RPCell.cellOf_mono PF hsz
    have h3 : z.val - s.val ≤ 1 := by
      have : s.val ≤ z.val := hsz
      unfold Nat.dist at h; omega
    unfold Nat.dist; omega

end Geo

section Pass
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **`PassLR` from the coarsening, the atom span `3 a_{k+1}` and `RecSpanL2`** (any family with a
nondecreasing schedule). The record clause: a selected record booked within one site of a site of
`KzO (k+1)` spans fewer than `3 a_{k+2}` final cells, so it stays more than `ρ'_k` cells from every ring
cell, where `ρ'_{k+1} = ρ'_k + 3 a_{k+2}` (`rhoO_succ`, `ovRec`). -/
theorem passLR_of {r : RowKey} {y : coords e → ℝ}
    (hmono : ∀ k, aR F γ e y k ≤ aR F γ e y (k + 1))
    (href : ∀ k < jOf F.par e,
      (runLD F par' γ L e r (F.D L) y k).Y.st.part.Refines (partF F par' γ L e r y))
    (hspan : ∀ k < jOf F.par e,
      AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y k).Y (3 * aR F γ e y (k + 1)))
    (hrec : RecSpanL2 F par' γ L e r y) : PassLR F par' γ L e r y := by
  intro k hk s hs
  have hov : ovRec F γ e y k = 3 * (aR F γ e y (k + 2) - aR F γ e y (k + 1)) := rfl
  have ha : aR F γ e y (k + 1) ≤ aR F γ e y (k + 2) := hmono (k + 1)
  have hsucc : QUGCeLeak.rhoO F γ e (ovRec F γ e y) y (k + 1) =
      QUGCeLeak.rhoO F γ e (ovRec F γ e y) y k + 3 * aR F γ e y (k + 2) := by
    rw [QUGCeLeak.rhoO_succ, hov]
    omega
  have hsB : ∀ c ∈ ringCells F par' γ L e r y,
      QUGCeLeak.rhoO F γ e (ovRec F γ e y) y k + 3 * aR F γ e y (k + 2) <
        Nat.dist ((partF F par' γ L e r y).cellOf s : ℕ) (c : ℕ) := by
    have h := QUGCeZone.mem_boxZ.1 hs
    rw [hsucc] at h
    exact h
  have hR := href k hk
  have hsK : s ∈ QUGCeLeak.KzO F par' γ L e (ovRec F γ e y) r y k := QUGCeZone.mem_boxZ.2 fun c hc => by
    have := hsB c hc; omega
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨sub_cellInt hR (Finset.singleton_subset_iff.2 hsK)
    (Finset.mem_singleton_self s), fun j hj => ?_⟩, ?_⟩
  · -- atoms meeting `s`
    refine sub_cellInt hR (QUGCeZone.sub_boxZ_of_span (hspan k hk j) hj fun c hc => ?_)
    have := hsB c hc; omega
  · -- selected records within one site of `s`
    intro i hi hnot z hz
    by_contra hlt
    have hle : Nat.dist z.val s.val ≤ 1 := not_lt.1 hlt
    apply hnot
    refine sub_cellInt hR fun b hb => QUGCeZone.mem_boxZ.2 fun c hc => ?_
    have h1 : Nat.dist ((partF F par' γ L e r y).cellOf b : ℕ) ((partF F par' γ L e r y).cellOf z : ℕ) <
        3 * aR F γ e y (k + 2) := hrec k hk i hi b hb z hz
    have h2 : Nat.dist ((partF F par' γ L e r y).cellOf z : ℕ) ((partF F par' γ L e r y).cellOf s : ℕ) ≤ 1 :=
      dist_cellOf_le_one hle
    have h3 := hsB c hc
    have t1 := Nat.dist.triangle_inequality ((partF F par' γ L e r y).cellOf s : ℕ)
      ((partF F par' γ L e r y).cellOf z : ℕ) (c : ℕ)
    have t2 := Nat.dist.triangle_inequality ((partF F par' γ L e r y).cellOf z : ℕ)
      ((partF F par' γ L e r y).cellOf b : ℕ) (c : ℕ)
    rw [Nat.dist_comm ((partF F par' γ L e r y).cellOf b : ℕ)] at h1
    rw [Nat.dist_comm ((partF F par' γ L e r y).cellOf z : ℕ)] at h2
    show QUGCeLeak.rhoO F γ e (ovRec F γ e y) y k <
      Nat.dist ((partF F par' γ L e r y).cellOf b : ℕ) (c : ℕ)
    omega

/-- **The coarsening of the local run from `RowReg`** (`QUGCeRoster.runM_of_reg`, `refines_final`). -/
theorem refines_rowReg {r : RowKey} {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y) :
    ∀ k ≤ jOf F.par e,
      (runLD F par' γ L e r (F.D L) y k).Y.st.part.Refines (partF F par' γ L e r y) := by
  intro k hk
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) RR.valid RR.start (decH_sorted r.1) RR.hA (jOf F.par e) RR.hfd RR.hck
  have hF : (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [runLD_eq, (hM (jOf F.par e) le_rfl).F]
    exact RR.hfd _ le_rfl
  have hpc : ∀ j ≤ jOf F.par e,
      PCoh (runLD F par' γ L e r (F.D L) y j).Y.st (runLD F par' γ L e r (F.D L) y j).F := fun j hj => by
    rw [runLD_eq]; exact (hM j hj).pcoh
  exact QUGCeRoster.refines_final (hpc k hk) (hpc _ le_rfl) hF (by
    rw [runLD_eq, runLD_eq]
    exact QUGCeRoster.cells_sub_later k (jOf F.par e) hk)

end Pass

/-- **The repaired W3 at `F3`, proved** (`PairIn.span0`, `RecSpanL2` from the row, the coarsening from
`RowReg`; the `RecSpanL2` hypothesis of `PassLRStmt` is not even needed: `recSpanL2_F3`). -/
theorem passLR_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3 P q).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : QRS5S.PairIn (QXFinal3.F3 P q) par' γ L e r.1 y) :
    PassLR (QXFinal3.F3 P q) par' γ L e r.1 y := by
  have RR := QRS5P.rowReg (QUDRFin.legal_F3 P q hγ) hne hy
  refine passLR_of (fun k => ?_) (fun k hk => refines_rowReg RR k hk.le) (fun k hk => S.span0 k hk.le)
    (recSpanL2_F3 P q (QUDRFin.legal_F3 P q hγ) hne hy)
  show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
  have h := (QPConstEx.aT_ratio_nat k).1
  omega

/-- **FROZEN (W3R).** `PassLR` at `F3` from `PairIn` (its `span0`) and the PROVED `RecSpanL2`. -/
def PassLRStmt : Prop :=
  ∀ (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key),
    (QXFinal3.F3 P q).InRange γ → ∀ (n : ℕ) (r : RowKey''),
    (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty → ∀ y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r,
    QRS5S.PairIn (QXFinal3.F3 P q) par' γ L e r.1 y → RecSpanL2 (QXFinal3.F3 P q) par' γ L e r.1 y →
    PassLR (QXFinal3.F3 P q) par' γ L e r.1 y

/-- **W3R holds** (`passLR_F3`). -/
theorem passLRStmt : PassLRStmt := fun P q _ _ _ _ hγ _ _ hne _ hy S _ => passLR_F3 P q hγ hne hy S

/-- **The repaired W3 at the generic family `F3g Crec`.** -/
theorem passLR_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (S : QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y) :
    PassLR (QXFinal3.F3g Crec P q) par' γ L e r.1 y := by
  have RR := QRS5P.rowReg (QUDRFin.legal_F3g P q hγ) hne hy
  refine passLR_of (fun k => ?_) (fun k hk => refines_rowReg RR k hk.le) (fun k hk => S.span0 k hk.le)
    (recSpanL2_F3g P q hγ hne hy)
  show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
  have h := (QPConstEx.aT_ratio_nat k).1
  omega

end QRS5R
