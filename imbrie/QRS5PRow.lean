import imbrie.QRS5PReg
import imbrie.QPD7Loc
import imbrie.QUZcClock
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QRS5Bridge
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5PRow · the register data of a witnessed row, and the provider-run clauses that are names only

Round of 2026-12-09, item S5P, prefix `QRS5P`. Log: `imbrie/QR_S5P_log.md`.

* `RowReg`: for a point `y ∈ Dr''` of a witnessed row (`LegalRunHyp`): `0 < L`, GF's start, `Valid`, (A0),
  the register facts `hfd`, `hck` of the local history, and `inj` (the new cells of every clock are
  injective); `rowReg` proves it.
* the local-run clauses of `ZoneRestR` (`guards`, `pcoh`, `disj`, `bookF`, `hA`) from `RowReg`
  (`QUGCfRun.zoneInT_of_6`'s proof);
* for ANY provider run: `RunMR`, `selFin`, `book`, `bb`, `inter`, and `CellsR`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5P

open PX.FC I1OpStep I1OpRun I1WRun QUO2aRun QRS5

variable {L : ℕ}

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The register data of the local run of a witnessed row at a point `y`** (everything
`QUGCeGuard.ZoneIn6` asks of the local run, and `inj`). -/
structure RowReg (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop where
  hL : 0 < L
  start : GF.StartM (F.Pr γ (ofBox e y)) (startL F par' γ L e r y) I1Geom.reg0
  valid : (F.Pr γ (ofBox e y)).Valid
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)
  inj : ∀ j < jOf F.par e, Function.Injective
    (PX.FH.oCell (L := L) ((decH r.1).trips j)
      (FH.fRegFrom (FH.FPar.ofReg F.par).a (FH.Reg.cc I1Geom.reg0) (decH r.1) (j + 1)))

/-- **`RowReg` at a point of a witnessed row** (`LegalRunHyp`): `0 < L` from the principal's anchor,
GF's start from `QUSur.zone_start`, `Valid` from `LegalRunHyp`, `hfd`/`hck` from `QUGCdReg.hfd_hck`,
(A0) from the witness's admissibility, `inj` from `QUZ.C.cellInj_of_hist`. -/
theorem rowReg {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) : RowReg F par' γ L e r.1 y := by
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  obtain ⟨hfd, hck⟩ := QUGCdReg.hfd_hck hW (by omega)
  obtain ⟨-, i, -⟩ := hy
  have hL0 : 0 < L := ((runL F par' γ L e r.1 y (jOf F.par e)).Y.st.ord.entry i).anchor.pos
  refine ⟨hL0, QUSur.zone_start hL y, PX.SH.withRq_valid F.bp hL.valid, ?_, hfd, hck, ?_⟩
  · exact QUGSep.hAL_wit hW
  · intro k hk
    have hA := QUGSep.admG_wit hW
    have hl := QUGSep.sep_loc hW
    have hs := decH_sorted r.1.1
    exact QUZ.C.cellInj_of_hist hl (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS)
      (QUGSep.cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA
        (QUGSep.sepList_of_adm hA) hs hl (fun β => QUGSep.mem_loc hW))
      (fun β hβ hβk => QUGSep.guard_mem_cells _ hs hl hβ (by omega))

/-! ## The local-run clauses -/

/-- **The local-run clauses of `ZoneRestR`** (guards in final cells, `PCoh`, disjoint stored cells,
bookings of the records of the final state) from `RowReg` (`QUGCfRun.zoneInT_of_6`'s proof). -/
theorem local_clauses {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) :
    (∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j, ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f) ∧
    PCoh (runL F par' γ L e r y (jOf F.par e)).Y.st (runL F par' γ L e r y (jOf F.par e)).F ∧
    (runL F par' γ L e r y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c') ∧
    (∀ i, (runL F par' γ L e r y (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r y (jOf F.par e)).Y.st.ord.entry i).book) := by
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) RR.valid RR.start (decH_sorted r.1) RR.hA (jOf F.par e) RR.hfd RR.hck
  have hF : (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [runLD_eq, (hM (jOf F.par e) le_rfl).F]
    exact RR.hfd _ le_rfl
  have hpc : PCoh (runLD F par' γ L e r (F.D L) y (jOf F.par e)).Y.st
      (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F := by
    rw [runLD_eq]; exact (hM _ le_rfl).pcoh
  exact ⟨QUGCeGuard.guard_in_cell RR.hL RR.start RR.valid RR.hA RR.hfd RR.hck, hpc, hF,
    (hM _ le_rfl).roster.st.ordBk⟩

/-! ## Provider runs: the clauses that are names only -/

section Prov
variable {r : RowKey} {y : coords e → ℝ}

/-- **`RunMR` along ANY provider run of the row** (any provider, any table modes), up to the row's clock. -/
theorem provMR (RR : RowReg F par' γ L e r y) (R : Prov L) (cn : TabMode) :
    ∀ j ≤ jOf F.par e, QRS5P.RunMR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0
      (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) j :=
  runMR_of_reg (F.D L) RR.valid RR.start (decH_sorted r.1) RR.hA (jOf F.par e) RR.hfd RR.hck

/-- `SelFin` of every provider run state up to the row's clock. -/
theorem prov_selFin (RR : RowReg F par' γ L e r y) (R : Prov L) (cn : TabMode) (j : ℕ)
    (hj : j ≤ jOf F.par e) : I1RPAcc.SelFin (WT F par' γ (ofBox e y)).P (runR F par' γ L e r R cn y j).Y :=
  I1RPRun.selFin_of_gf
    (gf_runR RR.valid (jOf F.par e) (fun j hj => provMR RR R cn j hj.le) (QULj.gf_startStYm _ _ _ _ _ _ _) j hj)

/-- `Book` of every provider run state up to the row's clock. -/
theorem prov_book (RR : RowReg F par' γ L e r y) (R : Prov L) (cn : TabMode) (j : ℕ)
    (hj : j ≤ jOf F.par e) : I1RPShell.Book (runR F par' γ L e r R cn y j).Y :=
  book_of_roster (provMR RR R cn j hj).roster

/-- Pending bookings inside the bases, every provider run state. -/
theorem prov_bb (R : Prov L) (cn : TabMode) (j : ℕ) :
    ∀ q, ((runR F par' γ L e r R cn y j).Y.st.pend.entry q).book ⊆
      ((runR F par' γ L e r R cn y j).Y.st.pend.entry q).base :=
  pendBB_runR (QULe.pendBB_fstartY _ _ _ _ _ _ _) j

/-- `InterOK` of the intermediate state of every provider run clock before the row's. -/
theorem prov_inter (RR : RowReg F par' γ L e r y) (R : Prov L) (cn : TabMode) (j : ℕ)
    (hj : j ≤ jOf F.par e) :
    I1RLRun.InterOK (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y j)) :=
  QULfVal.interC_of par' (WT F par' γ (ofBox e y)) (prov_book RR R cn j hj)
    (provMR RR R cn j hj).roster.p2 (prov_bb R cn j)

/-- **`CellsR`: the new cells of every provider run are the guards**, from the register facts. -/
theorem prov_cells (RR : RowReg F par' γ L e r y) (R : Prov L) (cn : TabMode) :
    CellsR F par' γ L e r y R cn := by
  refine cellsR_of (fun k hk => ?_) (fun k hk => ?_)
  · have hF : (runR F par' γ L e r R cn y k).F = I1Geom.fReg F.par (decH r.1) k :=
      (provMR RR R cn k hk.le).F
    rw [hF]; exact RR.hck k hk
  · have hF : (runR F par' γ L e r R cn y (k + 1)).F = I1Geom.fReg F.par (decH r.1) (k + 1) :=
      (provMR RR R cn (k + 1) hk).F
    have e1 : (commitBs (cfg (WT F par' γ (ofBox e y)).par (runR F par' γ L e r R cn y k).Y.st.k)
        (runR F par' γ L e r R cn y k).F (birthsAt (decH r.1) k)).cells =
        (runR F par' γ L e r R cn y (k + 1)).F.cells := rfl
    rw [e1, hF]
    exact RR.hfd _ hk

end Prov

end Row

end QRS5P
